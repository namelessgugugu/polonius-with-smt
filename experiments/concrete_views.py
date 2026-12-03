"""Finite concrete storage, permission views and integer snapshots for the execution oracle."""
from __future__ import annotations

from dataclasses import dataclass, field
from operator import eq, le, lt, ne

from frontend import lab_ast as a


@dataclass(eq=False)
class Cell:
    value: int
    tags: list[int] = field(default_factory=list)


@dataclass
class ArrayData:
    items: list[Data]
    header: Cell | None


type Data = Cell | list[Data] | ArrayData | None  # Lists are pairs. None is an absent subtree.
type Snapshot = int | dict[int, Snapshot]


def allocate(typ, value):
    if isinstance(typ, a.IntType) and type(value) is int:
        return Cell(value)
    if isinstance(value, (list, tuple)):
        if isinstance(typ, a.Pair) and len(value) == 2:
            return [allocate(typ.first, value[0]), allocate(typ.second, value[1])]
        if isinstance(typ, (a.IntArray, a.Array)) and len(value) == typ.length:
            return ArrayData([allocate(typ.element, item) for item in value], Cell(typ.length))
    raise ValueError(f"input {value!r} does not have type {typ}")


def cells(data):
    if isinstance(data, Cell):
        yield data
    elif data is not None:
        if isinstance(data, ArrayData):
            if data.header is not None:
                yield data.header
            data = data.items
        for child in data:
            yield from cells(child)


def matches_shape(data, typ):
    if data is None:
        return True  # The demand determines whether this missing subtree can be delivered.
    if isinstance(typ, a.IntType):
        return isinstance(data, Cell)
    if isinstance(typ, a.Pair):
        return (isinstance(data, list) and len(data) == 2 and
                matches_shape(data[0], typ.first) and matches_shape(data[1], typ.second))
    return (isinstance(data, ArrayData) and len(data.items) == typ.length and
            all(matches_shape(child, typ.element) for child in data.items))


def views_same_storage(view, source):
    """Match visible cells by identity at the same relative positions."""
    if view is None:
        return True
    if type(source) is not type(view):
        return False
    if isinstance(view, Cell):
        return view is source
    if isinstance(view, ArrayData):
        if not views_same_storage(view.header, source.header):
            return False
        view, source = view.items, source.items
    return len(view) == len(source) and all(views_same_storage(v, s) for v, s in zip(view, source))


def supplies_subobject(source, view):
    if views_same_storage(view, source):
        return True
    if isinstance(source, ArrayData):
        source = source.items  # The header is not a source-language integer subobject.
    return isinstance(source, list) and any(supplies_subobject(child, view) for child in source)


class ViewError(Exception):
    """A requested subtree or snapshot is unavailable in this particular execution."""


def compare_values(op, left, right):
    return {"==": eq, "!=": ne, "<": lt, "<=": le}[op](left, right)


def evaluate(expr, names):
    if type(expr) is int:
        return expr
    if isinstance(expr, a.Var):
        if expr.name not in names:
            raise ViewError(f"undefined snapshot {expr.name}")
        return names[expr.name]
    if isinstance(expr, a.Index):
        values, i = evaluate(expr.place, names), evaluate(expr.index, names)
        if i not in values:
            raise ViewError(f"undefined snapshot index {i}")
        return values[i]
    if isinstance(expr, a.ForAllIndex):
        lo, hi = evaluate(expr.lower, names), evaluate(expr.upper, names)
        return all(evaluate(expr.body, names | {expr.index: i}) for i in range(lo, hi))
    left, right = evaluate(expr.left, names), evaluate(expr.right, names)
    if isinstance(expr, a.Compare):
        return compare_values(expr.op, left, right)
    return left + right if isinstance(expr, a.Add) else left - right


def demand(mode):
    if mode.fields is None:
        return mode.need if mode.need is not None else a.Full()

    def fields(typ, paths):
        if not paths:
            return a.Empty()
        if isinstance(typ, a.Pair):
            return a.PairNode(*(fields(child, [path[1:] for path in paths if path[0] == i])
                                for i, child in enumerate((typ.first, typ.second))))
        return a.Full()
    return fields(mode.data, mode.fields)


def free_names(node):
    """Which source bindings must be observed before a partial reborrow issues its tag?"""
    def terms(expr):
        if type(expr) is int:
            return set()
        if isinstance(expr, a.Var):
            return {expr.name}
        if isinstance(expr, a.Index):
            return terms(expr.place) | terms(expr.index)
        return terms(expr.left) | terms(expr.right)

    def visit(pat, bound):
        if isinstance(pat, a.Ready) and pat.name is not None:
            return set(), {pat.name}
        if isinstance(pat, a.PairNode):
            left, lc = visit(pat.first, bound)
            right, rc = visit(pat.second, bound | lc)
            return left | right, lc | rc
        if isinstance(pat, a.Arr):
            length = {pat.length} if isinstance(pat.length, str) else set()
            used, added = visit(pat.element, bound | length | {pat.index})
            return used, added | length
        if isinstance(pat, a.At):
            used, added = visit(pat.element, bound)
            return used | (terms(pat.index) - bound), added
        if isinstance(pat, a.When):
            yes, yc = visit(pat.yes, bound)
            no, nc = visit(pat.no, bound)
            return (terms(pat.test) - bound) | yes | no, yc | nc
        return set(), set()
    return visit(node, set())[0]


def select(data, need, names, live):
    """Select the actually delivered cells, copying snapshot integers before the callee runs."""
    captures: dict[str, Snapshot] = {}

    def capture(name, indices, value):
        if name is None:
            return
        if not indices:
            captures[name] = value
            return
        table = captures.setdefault(name, {})
        for i in indices[:-1]:
            table = table.setdefault(i, {})
        table[indices[-1]] = value

    def visit(node, pat, indices, binders):
        if isinstance(pat, a.Empty):
            return None
        if isinstance(pat, a.When):
            chosen = pat.yes if evaluate(pat.test, names | captures | binders) else pat.no
            return visit(node, chosen, indices, binders)
        if node is None:
            raise ViewError("missing requested subtree")
        if isinstance(node, Cell):
            live(node)
            if isinstance(pat, a.Ready):
                capture(pat.name, indices, node.value)
            return node
        if isinstance(node, list):
            pats = (pat, pat) if isinstance(pat, a.Full) else (pat.first, pat.second)
            return [visit(child, view, indices, binders) for child, view in zip(node, pats, strict=True)]
        size = len(node.items)
        if isinstance(pat, a.Arr) and type(pat.length) is int and pat.length != size:
            raise ViewError(f"requested length {pat.length} differs from the array length {size}")
        header = None
        if isinstance(pat, a.Full) or pat.header:
            if node.header is None:
                raise ViewError("missing array header permission")
            live(node.header)
            header = node.header
        if isinstance(pat, a.At):
            i = evaluate(pat.index, names | captures | binders)
            if not 0 <= i < size:
                raise ViewError(f"requested index {i} outside array of length {size}")
            items = [None] * size
            items[i] = visit(node.items[i], pat.element, indices, binders)
            return ArrayData(items, header)
        if isinstance(pat, a.Arr) and isinstance(pat.length, str):
            capture(pat.length, indices, size)
        items = []
        for i, child in enumerate(node.items):
            view, scope = (pat, binders) if isinstance(pat, a.Full) else (pat.element, binders | {pat.index: i})
            items.append(visit(child, view, (*indices, i), scope))
        return ArrayData(items, header)

    return visit(data, need, (), {}), captures
