"""Concrete executions directly on the source AST, with fresh borrow tags and linked extern bodies."""
from dataclasses import dataclass
from itertools import count

from frontend import lab_ast as a
from experiments.concrete_views import (Cell, Data, ViewError, allocate, cells, compare_values, demand, evaluate,
                                        free_names, matches_shape, select, supplies_subobject)


class Violation(Exception):
    def __init__(self, kind, site, detail):
        super().__init__(f"{site}: {kind}: {detail}")
        self.kind = kind
        self.site = site


class BoundsExit(Exception):
    """An out-of-bounds program access terminates the execution at this site."""


class OutsideDomain(Exception):
    """The input does not satisfy main's declared parameter views or preconditions."""


class BadExtern(Exception):
    """A concrete implementation broke the contract assumed by the caller."""


class StepLimit(Exception):
    """The bounded experiment did not finish this execution."""


@dataclass(frozen=True)
class Body:
    statements: a.Block = ()
    returns: a.Value | None = None


@dataclass(frozen=True)
class Place:
    data: Data
    tag: int | None = None  # Direct access by the owner uses the bottom of each stack.


@dataclass
class Binding:
    value: Data | Place | None


class Execution:
    def __init__(self, limit, externs=(), bodies=None):
        self.remaining = limit
        self.tags = count(1)
        self.site = "entry"
        self.signatures = {fn.name: fn.signature for fn in externs}
        self.bodies = {} if bodies is None else bodies

    def tick(self, site):
        self.site = site
        if self.remaining == 0:
            raise StepLimit(site)
        self.remaining -= 1

    def access(self, place, *, moving=False):
        if place.data is None:
            raise Violation("permission", self.site, "access to an absent subtree")
        for cell in cells(place.data):
            if place.tag is None:
                cell.tags.clear()
            elif place.tag in cell.tags:
                del cell.tags[cell.tags.index(place.tag) + 1:]
            elif not moving or isinstance(place.data, Cell):
                raise Violation("borrow", self.site, f"reference tag {place.tag} lost access")
            # Aggregates can move as partial values, keeping their unavailable leaves.

    def narrow(self, place, need, names):
        def live(cell):
            if place.tag is not None and place.tag not in cell.tags:
                raise Violation("borrow", self.site, f"reference tag {place.tag} lost access")
        try:
            data, captures = select(place.data, need, names, live)
        except ViewError as error:
            raise Violation("permission", self.site, str(error)) from error
        return Place(data, place.tag), captures

    def borrow(self, place, need, names):
        selected, _ = self.narrow(place, need, names)
        if selected.data is not None:
            self.access(selected)
        tag = next(self.tags)
        for cell in cells(selected.data):
            cell.tags.append(tag)
        return Place(selected.data, tag)

    def binding_value(self, name, env):
        value = env[name].value
        if value is None:
            raise Violation("move", self.site, f"{name} has been moved")
        return value

    def place(self, expr, env):
        if isinstance(expr, a.Var):
            data = self.binding_value(expr.name, env)
            if isinstance(data, Place):
                raise ValueError("a reference must be dereferenced")
            return Place(data)
        if isinstance(expr, a.Deref) and isinstance(expr.place, a.Var):
            pointer = self.binding_value(expr.place.name, env)
            if isinstance(pointer, Place):
                return pointer
        if isinstance(expr, (a.Field, a.Index)):
            items, index, tag = self.projection(expr, env)
            return Place(items[index], tag)
        raise NotImplementedError(f"concrete place {expr!r}")

    def projection(self, expr, env):
        parent = self.place(expr.place, env)
        if parent.data is None:
            raise Violation("permission", self.site, "projection through an absent container")
        if isinstance(expr, a.Field):
            return parent.data, expr.index, parent.tag
        index = self.value(expr.index, env, observe=True).value
        items = parent.data.items
        if not 0 <= index < len(items):
            raise BoundsExit(f"{self.site}: index {index} outside array of length {len(items)}")
        return items, index, parent.tag

    def value(self, expr, env, *, observe=False):
        if type(expr) is int:
            return Cell(expr)
        if isinstance(expr, a.Len):
            place = self.place(expr.place, env)
            if place.data is None:
                raise Violation("permission", self.site, "length of absent array")
            if place.data.header is not None or place.tag is not None:
                self.access(Place(place.data.header, place.tag))
            return Cell(len(place.data.items))
        if isinstance(expr, (a.Add, a.Sub)):
            left = self.value(expr.left, env, observe=observe).value
            right = self.value(expr.right, env, observe=observe).value
            return Cell(left + right if isinstance(expr, a.Add) else left - right)
        if observe:
            place = self.place(expr, env)
            self.access(place)
            return Cell(place.data.value)
        if isinstance(expr, (a.Borrow, a.Reborrow)):
            place = self.place(expr.place, env)
            need = expr.need if isinstance(expr, a.Reborrow) else a.Full()
            names = {n: self.value(a.Var(n), env, observe=True).value for n in sorted(free_names(need))}
            return self.borrow(place, need, names)
        if isinstance(expr, a.Call):
            return self.call(expr, env)
        if isinstance(expr, a.Var):
            value = self.binding_value(expr.name, env)
            self.access(value if isinstance(value, Place) else Place(value), moving=True)
            env[expr.name].value = None
            return value
        raise NotImplementedError(f"concrete value {expr!r}")

    def condition(self, test, env):
        left = self.value(test.left, env, observe=True).value
        right = self.value(test.right, env, observe=True).value
        return compare_values(test.op, left, right)

    def drop(self, binding):
        value = binding.value
        if value is not None and not isinstance(value, Place):
            self.access(Place(value))
        binding.value = None  # Dropping just a handle leaves its descendants usable.

    def write(self, expr, value, env):
        if isinstance(expr, a.Var):
            binding = env[expr.name]
            self.drop(binding)
            binding.value = value
            return
        if isinstance(expr, (a.Field, a.Index)):
            items, i, tag = self.projection(expr, env)
            if tag is None:  # The owner can replace even an entirely missing subtree.
                if items[i] is not None:
                    self.access(Place(items[i]))
                items[i] = value
                return
            target = Place(items[i], tag)
        else:
            target = self.place(expr, env)
        self.narrow(target, a.Full(), {})
        self.narrow(Place(value), a.Full(), {})
        self.access(target)
        for dest, source in zip(cells(target.data), cells(value), strict=True):
            dest.value = source.value

    def block(self, stmts, env, prefix):
        locals_ = []
        for i, stmt in enumerate(stmts):
            site = f"{prefix}[{i}]"
            self.tick(site)
            if isinstance(stmt, a.Let):
                binding = Binding(self.value(stmt.value, env))
                env[stmt.name] = binding
                locals_.append(binding)
            elif isinstance(stmt, a.Assign):
                self.write(stmt.target, self.value(stmt.value, env), env)
            elif isinstance(stmt, a.Call):
                self.call(stmt, env)
            elif isinstance(stmt, a.If):
                taken = self.condition(stmt.condition, env)
                self.scoped(stmt.then_body if taken else stmt.else_body, env, site + (".then" if taken else ".else"))
            elif isinstance(stmt, a.While):
                while self.condition(stmt.condition, env):
                    self.scoped(stmt.body, env, site + ".while")
                    self.tick(site)
            else:
                raise NotImplementedError(f"concrete statement {stmt!r}")
        return locals_

    def scoped(self, stmts, env, site):
        for binding in self.block(stmts, env.copy(), site):
            self.drop(binding)

    def predicates(self, tests, names, phase):
        for test in tests:
            try:
                holds = evaluate(test, names)
            except ViewError as error:
                raise Violation("contract", self.site, f"{phase}: {error}") from error
            if not holds:
                raise Violation("contract", self.site, f"failed {phase}: {test!r}")

    def deliver(self, mode, value, names):
        if isinstance(value, Place) != isinstance(mode, a.MutRef):
            raise Violation("type", self.site, "value does not match the declared ownership mode")
        place = value if isinstance(value, Place) else Place(value)
        if not matches_shape(place.data, mode.data):
            raise Violation("type", self.site, "value does not have the declared data shape")
        return self.narrow(place, demand(mode), names)

    def arguments(self, sig, actuals):
        names, env, sources = {}, {}, []
        for param, value in zip(sig.params, actuals, strict=True):
            pointer = isinstance(param.mode, a.MutRef)
            view, caps = self.deliver(param.mode, value, names)
            env[param.name] = Binding(view if pointer else view.data)
            names.update(caps)
            if pointer and isinstance(sig.result, a.MutRef) and param.mode.lifetime == sig.result.lifetime:
                sources.append(view)
        self.predicates(sig.requires, names, "precondition")
        return env, names, sources

    def function(self, sig, body, frame, prefix):
        env, names, sources = frame
        params = list(env.values())
        locals_ = self.block(body.statements, env, prefix)
        self.tick("return" if prefix == "body" else prefix + ".return")
        result = None
        if (sig.result is None) != (body.returns is None):
            raise Violation("type", self.site, "return does not match the declared result")
        if sig.result is not None:
            value = self.value(body.returns, env)
            pointer = isinstance(sig.result, a.MutRef)
            view, caps = self.deliver(sig.result, value, names)
            names.update(caps)
            if pointer:
                footprint = set(cells(view.data))
                if not footprint:
                    raise NotImplementedError("zero-permission reference returns have unsettled semantics")
                if not any(supplies_subobject(source.data, view.data) and
                           all(source.tag in cell.tags[:cell.tags.index(view.tag) + 1] for cell in footprint)
                           for source in sources):
                    raise Violation("lifetime", self.site, "returned storage is outside the permitted input views")
            result = view if pointer else view.data
        self.predicates(sig.ensures, names, "postcondition")
        for binding in (*params, *locals_):
            self.drop(binding)
        return result

    def call(self, expr, env):
        sig = self.signatures[expr.function]
        body = self.bodies[expr.function]
        actuals = [self.value(arg, env) for arg in expr.args]
        # A later move can revoke an earlier argument. Check the whole frame before entering the body.
        frame = self.arguments(sig, actuals)
        caller = self.site
        try:
            return self.function(sig, body, frame, "extern." + expr.function)
        except Violation as error:
            raise BadExtern(f"{caller} called {expr.function}: {error}") from error
        finally:
            self.site = caller


def check_execution(tree, inputs, *, max_steps=128, bodies=None):
    """Run one main input with these extern implementations. Only caller faults raise Violation."""
    if max_steps < 1:
        raise ValueError("max_steps must be positive")
    run = Execution(max_steps, tree.externs, bodies)
    actuals = []
    for param, value in zip(tree.main.params, inputs, strict=True):
        mode = param.mode
        data = allocate(mode.data, value)
        if isinstance(mode, a.MutRef):
            data = run.borrow(Place(data), a.Full(), {})
        actuals.append(data)
    try:
        frame = run.arguments(tree.main, actuals)
    except Violation as error:
        raise OutsideDomain(str(error)) from error
    run.function(tree.main, Body(tree.body, tree.return_value), frame, "body")
