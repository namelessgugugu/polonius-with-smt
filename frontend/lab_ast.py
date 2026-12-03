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

from dataclasses import dataclass, field
from functools import cache
from typing import Literal


class ProgramError(ValueError):
    """The source program is ill-formed or outside the selected checker's language."""


@dataclass(frozen=True)
class IntType:
    """数学整数。"""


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


type DataType = IntType | Array | Pair
type FieldPath = tuple[int, ...]


@cache
def subobjects(source: DataType, target: DataType) -> tuple[tuple[int | None, ...], ...]:
    """Type-compatible subobject paths. None denotes an in-bounds array index."""
    if source == target:
        return ((),)
    if isinstance(source, Pair):
        return tuple((i, *tail) for i, child in enumerate((source.first, source.second))
                     for tail in subobjects(child, target))
    if isinstance(source, Array) and source.length:
        return tuple((None, *tail) for tail in subobjects(source.element, target))
    return ()


@dataclass(frozen=True)
class Full:
    """Demand every leaf and every array header."""


@dataclass(frozen=True)
class Own:
    data: DataType
    need: Node = field(default=Full(), kw_only=True)


@dataclass(frozen=True)
class MutRef:
    lifetime: str
    data: DataType
    need: Node = field(default=Full(), kw_only=True)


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
