"""Choose integer thresholds for a loop from the values reaching it and their uses."""
from collections import defaultdict
from dataclasses import fields, is_dataclass

from frontend import lab_ast as a

from . import refined_ir as ir
from .contracts import demand


def _walk(expr):
    yield expr
    if isinstance(expr, a.Field):
        yield from _walk(expr.place)  # .0 and .1 are selectors, not integer thresholds.
    elif isinstance(expr, tuple):
        for item in expr:
            yield from _walk(item)
    elif is_dataclass(expr):
        for field in fields(expr):
            yield from _walk(getattr(expr, field.name))


def _names(expr):
    return {v.name for v in _walk(expr) if isinstance(v, a.Var)}


def _literals(expr):
    return {v for v in _walk(expr) if type(v) is int}


def _reachable(start, edges):
    seen = {start}
    pending = [start]
    while pending:
        extra = edges.get(pending.pop(), set()) - seen
        seen.update(extra)
        pending.extend(extra)
    return seen


def _contract_tests(views, conditions, external=()):
    """Attach bounds on snapshots to the corresponding actual slots or result."""
    captured = dict(external)
    tests = list(conditions)
    for need, slots in views:
        for node in _walk(need):
            if isinstance(node, a.Ready) and node.name is not None:
                captured[node.name] = slots
            elif isinstance(node, a.Arr) and isinstance(node.length, str):
                captured[node.length] = slots
            elif isinstance(node, a.When):
                tests.append(node.test)
            elif isinstance(node, a.At):
                tests.append(node.index)
    for test in tests:
        slots = {slot for name in _names(test) for slot in captured.get(name, ())}
        yield slots, _literals(test)


def value_hints(cfg, head, main, header_slots):
    """A conservative, binding-level dependency slice. Used only to propose predicates."""
    previous, following = defaultdict(set), defaultdict(set)
    for p, q in cfg.edges:
        previous[q].add(p)
        following[p].add(q)
    before, after = _reachable(head, previous), _reachable(head, following)
    relevant = before | after
    definitions, uses = defaultdict(set), defaultdict(set)
    assigned, checked = defaultdict(set), defaultdict(set)

    def condition(point, slots, bounds):
        for slot in slots:
            if point in before:
                assigned[slot].update(bounds)
            if point in after:
                checked[slot].update(bounds)

    def define(point, target, sources, bounds=()):
        if point in before:
            definitions[target].update(sources)
            assigned[target].update(bounds)
        if point in after:
            for source in sources:
                uses[source].add(target)

    entry = cfg.points["P0"].bindings
    params = [(demand(param.mode), (entry[param.name].key,)) for param in main.params]
    for slots, bounds in _contract_tests(params, main.requires):
        condition("P0", slots, bounds)
    for p, ops in cfg.operations.items():
        if p not in relevant:
            continue
        for op in ops:
            if isinstance(op, ir.Write):
                place = op.place
                while not isinstance(place, a.Var):
                    place = place.place
                define(p, place.name, _names(op.value), _literals(op.value))
            elif isinstance(op, ir.Take):
                define(p, op.target, (op.source,))
            elif isinstance(op, ir.Read):
                define(p, op.target, _names(op.place))
            elif isinstance(op, ir.Lend):
                source = _names(op.place)
                define(p, op.target, source)
                external = {name: _names(expr) for name, expr in op.names.items()}
                for slots, bounds in _contract_tests(((op.need, source),), (), external):
                    condition(p, slots, bounds)
            elif isinstance(op, (ir.Apply, ir.Finish)):
                if isinstance(op, ir.Apply):
                    views = [(demand(param.mode), (arg,)) for param, arg in zip(op.sig.params, op.args)]
                    result = (op.target,) if op.target else ()
                    if op.target:
                        define(p, op.target, op.args)
                    tests = (*op.sig.requires, *op.sig.ensures)
                else:
                    views = params.copy()
                    result = _names(op.value)
                    tests = op.sig.ensures
                if op.sig.result is not None:
                    views.append((demand(op.sig.result), result))
                for slots, bounds in _contract_tests(views, tests):
                    condition(p, slots, bounds)

    for p, spec in cfg.loop_headers.items():
        if spec is None:
            continue
        bindings = cfg.points[p].bindings
        views = [(need, (bindings[name].key,)) for name, need in spec.slots]
        for slots, bounds in _contract_tests(views, spec.conditions):
            condition(p, slots, bounds)

    guards = []
    visible = cfg.points[head].bindings
    for (p, _), (test, taken) in cfg.guards.items():
        if not taken or p not in relevant:
            continue
        bindings = cfg.points[p].bindings
        names = _names(test)
        condition(p, (bindings[n].key for n in names), _literals(test))
        if all(visible.get(n) == bindings[n] for n in names):
            guards.append(test)

    thresholds = {}
    for key in header_slots:
        bounds = {0}
        for source in _reachable(key, definitions):
            bounds.update(assigned[source])
        for use in _reachable(key, uses):
            bounds.update(checked[use])
        thresholds[key] = sorted(bounds)
    return thresholds, guards
