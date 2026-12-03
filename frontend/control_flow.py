"""Program points, bindings and structured control flow shared by the two lowerings."""
from __future__ import annotations

from abc import ABC, abstractmethod
from dataclasses import dataclass, field

from . import lab_ast as ast


class ProgramError(ValueError):
    """The source program is ill-formed or outside the selected checker's language."""


@dataclass(frozen=True)
class Binding:
    key: str
    name: str
    mode: ast.ValueType
    mutable: bool

    @property
    def origin(self) -> str:
        return f"o_{self.key}"


type Environment = dict[str, Binding]
INT = ast.Own(ast.IntType())


@dataclass(frozen=True)
class PlacePath:
    root: str
    parts: tuple[str, ...] = ()

    def project(self, part: str) -> PlacePath:
        return PlacePath(self.root, (*self.parts, part))

    def fields(self, suffix: ast.FieldPath) -> PlacePath:
        return PlacePath(self.root, self.parts + tuple(f".{i}" for i in suffix))

    def overlaps(self, other: PlacePath) -> bool:
        if self.root != other.root:
            return False
        for a, b in zip(self.parts, other.parts):
            if a != b and not (a.startswith("[") and b.startswith("[")):
                return False
        return True

    def covers(self, other: PlacePath) -> bool:
        # A definite overwrite cannot rely on two dynamic indices being equal.
        return (self.root == other.root and "[*]" not in self.parts
                and self.parts == other.parts[:len(self.parts)])


@dataclass(frozen=True)
class PlaceInfo:
    path: PlacePath
    mode: ast.ValueType
    writable: bool
    expr: ast.Place


@dataclass(frozen=True)
class RValue:
    mode: ast.ValueType | None
    expr: ast.Term | None

    @property
    def ref_temp(self) -> str | None:
        if isinstance(self.mode, ast.MutRef):
            assert isinstance(self.expr, ast.Var)
            return self.expr.name
        return None


@dataclass
class Point:
    site: str
    phase: str
    bindings: Environment


@dataclass
class Loan:
    site: str
    place: ast.Place
    path: PlacePath


@dataclass
class ControlFlowGraph:
    points: dict[str, Point] = field(default_factory=dict)
    edges: set[tuple[str, str]] = field(default_factory=set)
    bindings: dict[str, Binding] = field(default_factory=dict)
    loans: dict[str, Loan] = field(default_factory=dict)
    guards: dict[tuple[str, str], tuple[ast.Compare, bool]] = field(default_factory=dict)
    loop_headers: dict[str, ast.LoopInvariant | None] = field(default_factory=dict)
    # Resolved operands use IDs, so shadowed source names never alias.
    conditions: dict[str, ast.Compare] = field(default_factory=dict)

    def describe_place(self, path: PlacePath) -> str:
        text = self.bindings[path.root].name
        for part in path.parts:
            text = f"(*{text})" if part == "*" else text + part
        return text


@dataclass(frozen=True)
class Diagnostic:
    kind: str
    point: str
    site: str
    phase: str
    detail: str
    loan: str | None = None


class CheckResult:
    lowered: ControlFlowGraph
    diagnostics: tuple[Diagnostic, ...]

    @property
    def accepted(self) -> bool:
        return not self.diagnostics

    def point_at(self, site: str, phase: str) -> str:
        for key, point in self.lowered.points.items():
            if (point.site, point.phase) == (site, phase):
                return key
        raise KeyError((site, phase))


class StructuredLowering[Graph: ControlFlowGraph](ABC):
    def __init__(self, program: ast.Program, graph: Graph):
        self.ir = graph
        self.frontier: set[str] = set()
        self.externs: dict[str, ast.Signature] = {}
        self.temp_count = 0
        for decl in program.externs:
            if decl.name in self.externs or decl.name == "main":
                raise ProgramError(f"duplicate function {decl.name}")
            self.check_signature(decl.signature, decl.name)
            self.externs[decl.name] = decl.signature
        self.check_signature(program.main, "main")

    @abstractmethod
    def check_signature(self, sig: ast.Signature, name: str) -> None: ...

    @abstractmethod
    def observe(self, expr: ast.Term, env: Environment, point: str) -> ast.Term: ...

    @abstractmethod
    def take(self, expr: ast.Place, env: Environment, point: str, *, expected: ast.ValueType | None = None) -> RValue: ...

    @abstractmethod
    def call(self, expr: ast.Call, env: Environment, site: str) -> RValue: ...

    @abstractmethod
    def assignment(self, stmt: ast.Let | ast.Assign, env: Environment, site: str) -> Binding | None: ...

    @abstractmethod
    def end_scope(self, locals_: list[Binding], env: Environment, site: str) -> None: ...

    def point(self, site: str, phase: str, env: Environment) -> str:
        key = f"P{len(self.ir.points)}"
        self.ir.points[key] = Point(site, phase, env.copy())
        self.ir.edges.update((pred, key) for pred in self.frontier)
        self.frontier = {key}
        return key

    def bind(self, name: str, mode: ast.ValueType, mutable: bool, env: Environment) -> Binding:
        key = f"V{len(self.ir.bindings)}"
        binding = Binding(key, name, mode, mutable)
        self.ir.bindings[key] = env[name] = binding
        return binding

    def new_temp(self) -> str:
        key = f"T{self.temp_count}"
        self.temp_count += 1
        return key

    def record_loan(self, site: str, place: ast.Place, path: PlacePath) -> str:
        key = f"L{len(self.ir.loans)}"
        self.ir.loans[key] = Loan(site, place, path)
        return key

    def variable(self, expr: ast.Var, env: Environment, point: str) -> PlaceInfo:
        if expr.name not in env:
            raise ProgramError(f"{self.ir.points[point].site}: unknown variable {expr.name}")
        binding = env[expr.name]
        return PlaceInfo(PlacePath(binding.key), binding.mode, binding.mutable, ast.Var(binding.key))

    def call_signature(self, expr: ast.Call, site: str) -> ast.Signature:
        sig = self.externs.get(expr.function)
        if sig is None or len(sig.params) != len(expr.args):
            raise ProgramError(f"{site}: unknown function or incorrect arity for {expr.function}")
        return sig

    def owned_integer(self, expr: ast.Term, env: Environment, point: str, phase: str) -> ast.Term:
        if isinstance(expr, (ast.Add, ast.Sub)):
            left = self.owned_integer(expr.left, env, point, phase + ".left")
            right_point = self.point(self.ir.points[point].site, phase + ".right", env)
            right = self.owned_integer(expr.right, env, right_point, phase + ".right")
            return type(expr)(left, right)
        if type(expr) is int or isinstance(expr, ast.Len):
            return self.observe(expr, env, point)
        item = self.take(expr, env, point)
        if not isinstance(item.mode, ast.Own) or item.mode.data != INT.data or item.expr is None:
            raise ProgramError(f"{self.ir.points[point].site}: expected an owned integer")
        return item.expr

    def arm(self, head: str, condition: ast.Compare, taken: bool, env: Environment, site: str) -> None:
        self.frontier = {head}
        dest = self.point(site, "true" if taken else "false", env)
        self.ir.guards[head, dest] = (condition, taken)

    def control(self, stmt: ast.If | ast.While, env: Environment, site: str) -> None:
        head = self.point(site, "condition", env)
        self.ir.conditions[head] = ast.Compare(stmt.condition.op, self.observe(stmt.condition.left, env, head),
                                               self.observe(stmt.condition.right, env, head))
        self.arm(head, stmt.condition, True, env, site)
        if isinstance(stmt, ast.While):
            self.ir.loop_headers[head] = stmt.invariant
            self.scoped_block(stmt.body, env, site + ".while")
            self.ir.edges.update((tail, head) for tail in self.frontier)
            self.arm(head, stmt.condition, False, env, site)
        else:
            self.scoped_block(stmt.then_body, env, site + ".then")
            then_exit = self.frontier
            self.arm(head, stmt.condition, False, env, site)
            self.scoped_block(stmt.else_body, env, site + ".else")
            self.frontier |= then_exit
            self.point(site, "join", env)

    def scoped_block(self, stmts: ast.Block, outer: Environment, site: str) -> None:
        env = outer.copy()
        locals_ = self.block(stmts, env, site)
        self.end_scope(locals_, env, site)

    def call_statement(self, stmt: ast.Call, env: Environment, site: str) -> None:
        self.call(stmt, env, site)

    def block(self, stmts: ast.Block, env: Environment, prefix: str) -> list[Binding]:
        locals_ = []
        for index, stmt in enumerate(stmts):
            site = f"{prefix}[{index}]"
            if isinstance(stmt, (ast.Let, ast.Assign)):
                binding = self.assignment(stmt, env, site)
                if binding is not None:
                    locals_.append(binding)
            elif isinstance(stmt, (ast.If, ast.While)):
                self.control(stmt, env, site)
            elif isinstance(stmt, ast.Call):
                self.call_statement(stmt, env, site)
            else:
                raise ProgramError(f"{site}: unsupported statement {stmt!r}")
        return locals_
