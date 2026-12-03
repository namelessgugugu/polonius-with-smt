"""Static scoping and type checking of Node demands and their integer snapshots."""
from __future__ import annotations

from functools import cache

from frontend import lab_ast as a
from frontend.control_flow import ProgramError


@cache
def canonical(data):
    if isinstance(data, a.Pair):
        return a.Pair(canonical(data.first), canonical(data.second))
    if isinstance(data, (a.Array, a.IntArray)):
        return a.Array(canonical(data.element), data.length)
    if not isinstance(data, a.IntType):
        raise ProgramError(f"not a data type: {data!r}")
    return data


def same_data(left, right):
    return canonical(left) == canonical(right)


@cache
def subobjects(source, target):
    """Static paths to compatible subobjects. None stands for a symbolic in-bounds index."""
    if same_data(source, target):
        return ((),)
    if isinstance(source, a.Pair):
        return tuple((i, *path) for i, t in enumerate((source.first, source.second)) for path in subobjects(t, target))
    if isinstance(source, (a.Array, a.IntArray)) and source.length:
        return tuple((None, *path) for path in subobjects(source.element, target))
    return ()


def demand(mode):
    if mode.need is not None:
        return mode.need
    if mode.fields is None:
        return a.Full()

    def mask(data, paths):
        if not paths:
            return a.Empty()
        if paths == a.leaf_paths(data):
            return a.Full()
        return a.PairNode(*(mask(child, {p[1:] for p in paths if p[0] == i})
                            for i, child in enumerate((data.first, data.second))))
    return mask(mode.data, mode.mask)


def possible_sources(source, result):
    """Rule out statically impossible projections. Dependent demands are checked on logical terms."""
    if not isinstance(source, a.MutRef) or source.lifetime != result.lifetime:
        return ()

    def child(p, step):
        if isinstance(p, a.PairNode) and step is not None:
            return (p.first, p.second)[step]
        if isinstance(p, (a.Arr, a.At)) and step is None:
            return p.element
        return p

    def supplies(have, need, data):
        if isinstance(need, a.Empty) or isinstance(have, a.Full):
            return True
        if isinstance(have, a.When):
            return supplies(have.yes, need, data) or supplies(have.no, need, data)
        if isinstance(need, a.When):
            return supplies(have, need.yes, data) or supplies(have, need.no, data)
        if isinstance(have, a.Empty):
            return False
        if isinstance(data, a.Pair):
            return all(supplies(child(have, i), child(need, i), t) for i, t in enumerate((data.first, data.second)))
        if isinstance(data, a.Array):
            if not have.header and (isinstance(need, a.Full) or need.header):
                return False
            if not data.length:
                return not isinstance(need, a.At)
            if isinstance(need, a.Full):
                return (not isinstance(have, a.At) or data.length == 1) and supplies(have.element, need, data.element)
            if isinstance(need, a.At):
                if isinstance(have, a.At) and type(have.index) is int and type(need.index) is int and have.index != need.index:
                    return supplies(a.Empty(), need.element, data.element)
                return supplies(have.element, need.element, data.element)
            return True
        return True

    valid = []
    for path in subobjects(source.data, result.data):
        view = demand(source)
        for step in path:
            if isinstance(view, a.When):
                # The runtime candidate obligation checks the entire conditional tree.
                view = a.Full()
                break
            view = child(view, step)
        if supplies(view, demand(result), canonical(result.data)):
            valid.append(path)
    return tuple(valid)


def _terms(expr):
    if isinstance(expr, (a.Add, a.Sub, a.Compare)):
        yield from _terms(expr.left)
        yield from _terms(expr.right)
    elif isinstance(expr, a.Index):
        yield from _terms(expr.place)
        yield from _terms(expr.index)
    elif isinstance(expr, a.Var):
        yield expr.name
    elif type(expr) is not int:
        raise ProgramError(f"invalid pure contract expression {expr!r}")


def external_names(node):
    def visit(pat, scope):
        free, defined = set(), set()
        if isinstance(pat, a.Ready) and pat.name is not None:
            defined.add(pat.name)
        elif isinstance(pat, a.PairNode):
            free, defined = visit(pat.first, scope)
            later, extra = visit(pat.second, scope | defined)
            return free | later, defined | extra
        elif isinstance(pat, a.Arr):
            if isinstance(pat.length, str):
                defined.add(pat.length)
            free, extra = visit(pat.element, scope | defined | {pat.index})
            defined |= extra
        elif isinstance(pat, a.At):
            free, defined = visit(pat.element, scope)
            free |= set(_terms(pat.index)) - scope
        elif isinstance(pat, a.When):
            free = set(_terms(pat.test)) - scope
            for arm in (pat.yes, pat.no):
                more, extra = visit(arm, scope)
                free |= more
                defined |= extra
        return free, defined
    return visit(node, set())[0]


def check_expr(expr, scope):
    def rank(expr):
        if isinstance(expr, a.Var):
            if expr.name not in scope:
                raise ProgramError(f"undeclared contract snapshot {expr.name}")
            return scope[expr.name]
        if isinstance(expr, a.Index):
            if rank(expr.index) != 0 or rank(expr.place) < 1:
                raise ProgramError("invalid indexed snapshot")
            return rank(expr.place) - 1
        if isinstance(expr, (a.Add, a.Sub)):
            if rank(expr.left) or rank(expr.right):
                raise ProgramError("index an array snapshot before using its integer value")
        elif type(expr) is not int:
            raise ProgramError(f"invalid pure contract expression {expr!r}")
        return 0
    if rank(expr):
        raise ProgramError("expected an integer snapshot")


def check_condition(expr, scope):
    if isinstance(expr, a.ForAllIndex):
        check_expr(expr.lower, scope)
        check_expr(expr.upper, scope)
        if not isinstance(expr.index, str) or expr.index in scope:
            raise ProgramError(f"invalid quantified index {expr.index!r}")
        check_condition(expr.body, scope | {expr.index: 0})
        return
    if not isinstance(expr, a.Compare):
        raise ProgramError("a pure predicate requires an integer comparison")
    check_expr(expr.left, scope)
    check_expr(expr.right, scope)


def validate_node(node, data, scope, captures, depth=0):
    data = canonical(data)

    def bind(name):
        if name is not None:
            if not isinstance(name, str) or name in scope or name in captures:
                raise ProgramError(f"duplicate or invalid snapshot binder {name!r}")
            captures[name] = depth

    if isinstance(node, (a.Full, a.Empty)):
        return
    if isinstance(node, a.When):
        if not isinstance(node.test, a.Compare):
            raise ProgramError("a conditional Node requires a comparison")
        check_condition(node.test, scope)
        for arm in (node.yes, node.no):
            validate_node(arm, data, scope, captures, depth)
    elif isinstance(node, a.Ready) and isinstance(data, a.IntType):
        bind(node.name)
    elif isinstance(node, a.PairNode) and isinstance(data, a.Pair):
        validate_node(node.first, data.first, scope, captures, depth)
        validate_node(node.second, data.second, scope | captures, captures, depth)
    elif isinstance(node, (a.At, a.Arr)) and isinstance(data, a.Array):
        if type(node.header) is not bool:
            raise ProgramError("array header demand must be a Boolean")
        if isinstance(node, a.At):
            check_expr(node.index, scope)
            validate_node(node.element, data.element, scope, captures, depth)
        else:
            if isinstance(node.length, str):
                bind(node.length)
            elif node.length is not None and (type(node.length) is not int or node.length != data.length):
                raise ProgramError("array demand has incompatible length")
            if not isinstance(node.index, str) or node.index in scope or node.index in captures:
                raise ProgramError(f"shadowed contract index {node.index!r}")
            validate_node(node.element, data.element, scope | captures | {node.index: 0}, captures, depth + 1)
    else:
        raise ProgramError(f"demand {node!r} does not match {data!r}")


def validate(sig, name):
    if len({p.name for p in sig.params}) != len(sig.params):
        raise ProgramError(f"{name}: duplicate parameter")
    scope = {}
    for param in sig.params:
        captures = {}
        validate_node(demand(param.mode), param.mode.data, scope, captures)
        scope.update(captures)
    for condition in sig.requires:
        check_condition(condition, scope)
    if sig.result is not None:
        captures = {}
        validate_node(demand(sig.result), sig.result.data, scope, captures)
        scope.update(captures)
    for condition in sig.ensures:
        check_condition(condition, scope)
