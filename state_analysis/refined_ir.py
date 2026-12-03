"""Ordered operations for the forward checker, using the shared structured CFG builder."""
from __future__ import annotations

from dataclasses import dataclass, field

from frontend import control_flow as cfg
from frontend import lab_ast as a

from .contracts import check_condition, external_names, possible_sources, same_data, validate, validate_node


@dataclass(frozen=True)
class Read:
    place: a.Place
    target: str
    length: bool


@dataclass(frozen=True)
class Take:
    source: str
    target: str


@dataclass(frozen=True)
class Lend:
    place: a.Place
    loan: str
    target: str
    need: a.Node
    names: dict[str, a.Term]


@dataclass(frozen=True)
class Write:
    place: a.Place
    value: a.Term
    define: bool


@dataclass(frozen=True)
class Apply:
    name: str
    sig: a.Signature
    args: tuple[str, ...]
    target: str | None


@dataclass(frozen=True)
class Finish:
    sig: a.Signature
    value: a.Term | None


@dataclass(frozen=True)
class DropSlots:
    slots: tuple[str, ...]


type Operation = Read | Take | Lend | Write | Apply | Finish | DropSlots


@dataclass
class RefinedCFG(cfg.ControlFlowGraph):
    operations: dict[str, list[Operation]] = field(default_factory=dict)
    modes: dict[str, a.ValueType] = field(default_factory=dict)


def compatible(left, right):
    if left is None or right is None:
        return left is right
    return type(left) is type(right) and same_data(left.data, right.data)


class Lowering(cfg.StructuredLowering[RefinedCFG]):
    def __init__(self, program):
        super().__init__(program, RefinedCFG())

    def check_signature(self, sig, name):
        validate(sig, name)
        result = sig.result
        if isinstance(result, a.MutRef) and not any(
                possible_sources(p.mode, result) for p in sig.params):
            raise cfg.ProgramError(f"{name}: returned borrow has no compatible input")

    def bind(self, name, mode, mutable, env):
        binding = super().bind(name, mode, mutable, env)
        self.ir.modes[binding.key] = mode
        return binding

    def temporary(self, mode):
        key = self.new_temp()
        self.ir.modes[key] = mode
        return key

    def emit(self, point: str, op: Operation) -> None:
        self.ir.operations.setdefault(point, []).append(op)

    def place(self, expr, env, point):
        if isinstance(expr, a.Var):
            return self.variable(expr, env, point)
        if not isinstance(expr, (a.Deref, a.Index, a.Field)):
            raise cfg.ProgramError(f"{self.ir.points[point].site}: expected a place")
        base = self.place(expr.place, env, point)
        if isinstance(expr, a.Deref) and isinstance(base.mode, a.MutRef):
            return cfg.PlaceInfo(base.path.project("*"), a.Own(base.mode.data), True, a.Deref(base.expr))
        if isinstance(base.mode, a.Own):
            data = base.mode.data
            if isinstance(expr, a.Field) and isinstance(data, a.Pair):
                mode = a.Own((data.first, data.second)[expr.index])
                return cfg.PlaceInfo(base.path.project(f".{expr.index}"), mode, base.writable, a.Field(base.expr, expr.index))
            if isinstance(expr, a.Index) and isinstance(data, (a.IntArray, a.Array)):
                idx = self.observe(expr.index, env, point)
                tag = str(expr.index) if type(expr.index) is int else "*"
                return cfg.PlaceInfo(base.path.project(f"[{tag}]"), a.Own(data.element), base.writable, a.Index(base.expr, idx))
        raise cfg.ProgramError(f"{self.ir.points[point].site}: invalid projection on {base.mode}")

    def observe(self, term, env, point):
        if type(term) is int:
            return term
        if isinstance(term, (a.Add, a.Sub)):
            return type(term)(self.observe(term.left, env, point), self.observe(term.right, env, point))
        length = isinstance(term, a.Len)
        part = self.place(term.place if length else term, env, point)
        if not isinstance(part.mode, a.Own) or not isinstance(part.mode.data, (a.Array, a.IntArray) if length else a.IntType):
            raise cfg.ProgramError(f"{self.ir.points[point].site}: invalid observation")
        target = self.temporary(cfg.INT)
        self.emit(point, Read(part.expr, target, length))
        return a.Var(target)

    def take(self, expr, env, point, *, expected=None):
        if not isinstance(expr, a.Var):
            raise cfg.ProgramError("a move requires a whole binding; cannot move out of a borrowed or projected place")
        part = self.place(expr, env, point)
        if expected is not None and not compatible(part.mode, expected):
            raise cfg.ProgramError("incompatible argument or return type")
        target = self.temporary(part.mode)
        self.emit(point, Take(part.path.root, target))
        return cfg.RValue(part.mode, a.Var(target))

    def value(self, expr, env, site, expected=None):
        point = self.point(site, "eval", env)
        if isinstance(expr, (a.Borrow, a.Reborrow)):
            part = self.place(expr.place, env, point)
            if not part.writable or not isinstance(part.mode, a.Own):
                raise cfg.ProgramError(f"{site}: mutable borrow requires writable data")
            need = expr.need if isinstance(expr, a.Reborrow) else a.Full()
            names = {n: self.observe(a.Var(n), env, point) for n in sorted(external_names(need))}
            validate_node(need, part.mode.data, {n: 0 for n in names}, {})
            issued = self.point(site, "issue", env)
            loan = self.record_loan(site, expr.place, part.path)
            mode = a.MutRef(loan, part.mode.data)
            target = self.temporary(mode)
            self.emit(issued, Lend(part.expr, loan, target, need, names))
            return cfg.RValue(mode, a.Var(target))
        if isinstance(expr, (a.Var, a.Field, a.Index, a.Deref)):
            return self.take(expr, env, point, expected=expected)
        return cfg.RValue(cfg.INT, self.owned_integer(expr, env, point, "eval"))

    def call(self, expr, env, site):
        sig = self.call_signature(expr, site)
        args = []
        for i, (arg, formal) in enumerate(zip(expr.args, sig.params)):
            point = self.point(site, f"arg[{i}]", env)
            args.append(self.take(arg, env, point, expected=formal.mode).expr.name)
        point = self.point(site, "call", env)
        target = self.temporary(sig.result) if sig.result is not None else None
        self.emit(point, Apply(expr.function, sig, tuple(args), target))
        return cfg.RValue(sig.result, a.Var(target) if target else None)

    def call_statement(self, stmt, env, site):
        result = self.call(stmt, env, site)
        if isinstance(result.expr, a.Var):
            self.emit(next(iter(self.frontier)), DropSlots((result.expr.name,)))

    def assignment(self, stmt, env, site):
        item = self.call(stmt.value, env, site) if isinstance(stmt.value, a.Call) else self.value(stmt.value, env, site)
        if item.expr is None:
            raise cfg.ProgramError(f"{site}: a void call has no value to assign")
        if isinstance(stmt, a.Let):
            binding = self.bind(stmt.name, item.mode, stmt.mutable, env)
            point = self.point(site, "define", env)
            target = a.Var(binding.key)
        else:
            binding = None
            point = self.point(site, "write", env)
            part = self.place(stmt.target, env, point)
            if not part.writable or not compatible(item.mode, part.mode):
                raise cfg.ProgramError(f"{site}: assignment to immutable or incompatible destination")
            target = part.expr
        if item.ref_temp is not None:
            # Keep the RHS loans live in their temporary while dropping the old handle.
            self.emit(point, DropSlots((target.name,)))
            point = self.point(site, "install", env)
        self.emit(point, Write(target, item.expr, binding is not None))
        return binding

    def end_scope(self, locals_, env, site):
        if locals_:
            self.emit(self.point(site, "storage_dead", env), DropSlots(tuple(b.key for b in locals_)))

    def control(self, stmt, env, site):
        if isinstance(stmt, a.While) and stmt.invariant is not None:
            scope = {}
            for name, need in stmt.invariant.slots:
                if name not in env:
                    raise cfg.ProgramError(f"{site}: unknown invariant slot {name}")
                captures = {}
                validate_node(need, env[name].mode.data, scope, captures)
                scope.update(captures)
            for test in stmt.invariant.conditions:
                check_condition(test, scope)
        super().control(stmt, env, site)

    def build(self, program):
        env = {}
        params = [self.bind(p.name, p.mode, False, env) for p in program.main.params]
        self.point("main", "entry", env)
        locals_ = self.block(program.body, env, "body")
        expected = program.main.result
        item = self.value(program.return_value, env, "return", expected) if program.return_value is not None else cfg.RValue(None, None)
        if not compatible(item.mode, expected):
            raise cfg.ProgramError("return: value does not match main's signature")
        self.emit(self.point("return", "exit_value", env), Finish(program.main, item.expr))
        self.end_scope(params + locals_, env, "main")
        self.point("main", "exit", {})
        return self.ir


def lower(program):
    return Lowering(program).build(program)
