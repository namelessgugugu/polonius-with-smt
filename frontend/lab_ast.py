"""软件分析 lab 的抽象语法。测试程序直接用这些节点构造。

>>> a, i, n, p = (Var(name) for name in ("a", "i", "n", "p"))
>>> loop = While(Compare("<", i, n), (
...     Let("p", Borrow(Index(a, i))),
...     Call("touch", (p,)),
...     Assign(i, Add(i, 1)),
... ))
>>> loop.body[1].args == (p,)
True
>>> Call("touch", (Borrow(Index(a, i)),))
Traceback (most recent call last):
...
TypeError: Call arguments must be a tuple of Var nodes
>>> While((Compare("<", i, n), Compare("!=", n, 0)), ())
Traceback (most recent call last):
...
TypeError: While requires a single Compare node
"""

from __future__ import annotations

from collections.abc import Collection
from dataclasses import dataclass
from functools import cache
from typing import Literal


@dataclass(frozen=True)
class IntType:
    """数学整数。"""


@dataclass(frozen=True)
class IntArray:
    length: int

    def __post_init__(self) -> None:
        if type(self.length) is not int or self.length < 0:
            raise ValueError("An array length must be a nonnegative integer")

    @property
    def element(self) -> IntType:
        return IntType()


@dataclass(frozen=True)
class Array:
    element: DataType
    length: int

    def __post_init__(self) -> None:
        if type(self.length) is not int or self.length < 0:
            raise ValueError("An array length must be a nonnegative integer")


@dataclass(frozen=True)
class Pair:
    first: DataType
    second: DataType


type DataType = IntType | IntArray | Array | Pair
type FieldPath = tuple[int, ...]
type FieldMask = frozenset[FieldPath]


@cache
def leaf_paths(data: DataType) -> FieldMask:
    """Pair leaves. An integer or an entire array occupies one leaf."""
    if isinstance(data, Pair):
        return frozenset((i, *tail) for i, child in enumerate((data.first, data.second))
                         for tail in leaf_paths(child))
    return frozenset({()})


def _normalize_fields(data: DataType, fields: Collection[FieldPath]) -> FieldMask | None:
    leaves = leaf_paths(data)
    selected = set()
    if not isinstance(fields, Collection) or not fields or not isinstance(data, Pair):
        raise ValueError("A field view requires a pair and at least one field path")
    for path in fields:
        if not isinstance(path, tuple) or not path or any(type(i) is not int or i not in (0, 1) for i in path):
            raise ValueError(f"Invalid pair field path {path!r}")
        matches = {p for p in leaves if p[:len(path)] == path}
        if not matches:
            raise ValueError(f"Field path {path!r} does not exist in {data!r}")
        selected.update(matches)
    return None if selected == leaves else frozenset(selected)


class _FieldView:
    """None denotes the full shape. Public masks contain canonical leaf paths."""

    data: DataType
    fields: Collection[FieldPath] | None
    need: Node | None

    def __post_init__(self) -> None:
        if self.fields is not None:
            if self.need is not None:
                raise ValueError("Choose a Node demand or a field view")
            object.__setattr__(self, "fields", _normalize_fields(self.data, self.fields))

    @property
    def mask(self) -> FieldMask:
        return leaf_paths(self.data) if self.fields is None else frozenset(self.fields)


@dataclass(frozen=True)
class Own(_FieldView):
    data: DataType
    fields: Collection[FieldPath] | None = None
    need: Node | None = None


@dataclass(frozen=True)
class MutRef(_FieldView):
    lifetime: str
    data: DataType
    fields: Collection[FieldPath] | None = None
    need: Node | None = None


type ValueType = Own | MutRef


@dataclass(frozen=True)
class Param:
    name: str
    mode: ValueType


@dataclass(frozen=True)
class Signature:
    lifetimes: tuple[str, ...]
    params: tuple[Param, ...]
    result: ValueType | None
    requires: tuple[Predicate, ...] = ()
    ensures: tuple[Predicate, ...] = ()

    def __post_init__(self) -> None:
        bound = set(self.lifetimes)
        if len(bound) != len(self.lifetimes):
            raise ValueError("Duplicate lifetime binder")
        modes = [param.mode for param in self.params]
        if self.result is not None:
            modes.append(self.result)
        for mode in modes:
            if not isinstance(mode, (Own, MutRef)):
                raise TypeError("A signature type must be Own or MutRef")
            if isinstance(mode, MutRef) and mode.lifetime not in bound:
                raise ValueError(f"Unbound lifetime {mode.lifetime!r}")


@dataclass(frozen=True)
class Extern:
    name: str
    signature: Signature


@dataclass(frozen=True)
class Var:
    name: str


@dataclass(frozen=True)
class Deref:
    place: Place


@dataclass(frozen=True)
class Field:
    place: Place
    index: Literal[0, 1]

    def __post_init__(self) -> None:
        if type(self.index) is not int or self.index not in (0, 1):
            raise ValueError("A pair field must be 0 or 1")


@dataclass(frozen=True)
class Index:
    place: Place
    index: Term

    def __post_init__(self) -> None:
        _require_terms(self.index)


type Place = Var | Deref | Field | Index


def project_fields(place: Place, path: FieldPath) -> Place:
    for index in path:
        place = Field(place, index)
    return place


@dataclass(frozen=True)
class Len:
    place: Place


@dataclass(frozen=True)
class Add:
    left: Term
    right: Term

    def __post_init__(self) -> None:
        _require_terms(self.left, self.right)


@dataclass(frozen=True)
class Sub:
    left: Term
    right: Term

    def __post_init__(self) -> None:
        _require_terms(self.left, self.right)


type Term = int | Place | Len | Add | Sub


def _require_terms(*terms: Term) -> None:
    nodes = (Var, Deref, Field, Index, Len, Add, Sub)
    for term in terms:
        if type(term) is not int and not isinstance(term, nodes):
            raise TypeError("Expected an integer literal, a place, Len, Add or Sub")


@dataclass(frozen=True)
class Borrow:
    place: Place


@dataclass(frozen=True)
class Full:
    """Demand every leaf and every array header."""


@dataclass(frozen=True)
class Empty:
    """Zero demand. The delivered subtree is empty."""


@dataclass(frozen=True)
class Ready:
    name: str | None = None


@dataclass(frozen=True)
class PairNode:
    first: Node
    second: Node


@dataclass(frozen=True)
class Arr:
    index: str
    element: Node
    header: bool = False
    length: str | int | None = None


@dataclass(frozen=True)
class At:
    """One in-bounds element, with scalar captures at that index."""
    index: Term
    element: Node
    header: bool = False


@dataclass(frozen=True)
class When:
    test: Compare
    yes: Node
    no: Node = Empty()


type Node = Full | Empty | Ready | PairNode | Arr | At | When


@dataclass(frozen=True)
class Reborrow:
    place: Place
    need: Node


type Value = Term | Borrow | Reborrow


@dataclass(frozen=True)
class Call:
    function: str
    args: tuple[Var, ...]

    def __post_init__(self) -> None:
        if not isinstance(self.args, tuple) or not all(isinstance(arg, Var) for arg in self.args):
            raise TypeError("Call arguments must be a tuple of Var nodes")


type Rhs = Value | Call
type Relation = Literal["==", "!=", "<", "<="]


@dataclass(frozen=True)
class Compare:
    op: Relation
    left: Term
    right: Term

    def __post_init__(self) -> None:
        if self.op not in ("==", "!=", "<", "<="):
            raise ValueError("Unknown comparison operator")
        _require_terms(self.left, self.right)


@dataclass(frozen=True)
class ForAllIndex:
    """A pure contract predicate over lower <= index < upper."""
    index: str
    lower: Term
    upper: Term
    body: Predicate


type Predicate = Compare | ForAllIndex


@dataclass(frozen=True)
class Let:
    name: str
    value: Rhs
    mutable: bool = False


@dataclass(frozen=True)
class Assign:
    target: Place
    value: Rhs


@dataclass(frozen=True)
class If:
    condition: Compare
    then_body: Block
    else_body: Block = ()

    def __post_init__(self) -> None:
        if not isinstance(self.condition, Compare):
            raise TypeError("If requires a single Compare node")


@dataclass(frozen=True)
class LoopInvariant:
    slots: tuple[tuple[str, Node], ...]
    conditions: tuple[Predicate, ...] = ()


@dataclass(frozen=True)
class While:
    condition: Compare
    body: Block
    invariant: LoopInvariant | None = None

    def __post_init__(self) -> None:
        if not isinstance(self.condition, Compare):
            raise TypeError("While requires a single Compare node")


type Stmt = Let | Assign | Call | If | While
type Block = tuple[Stmt, ...]


@dataclass(frozen=True)
class Program:
    externs: tuple[Extern, ...]
    main: Signature
    body: Block
    return_value: Value | None = None
