"""Lower a source program to Polonius facts and map solver results to source sites."""

from __future__ import annotations

from collections import defaultdict
from dataclasses import dataclass, field, replace

from frontend import lab_ast as ast
from frontend.control_flow import (
    INT, Binding, CheckResult, ControlFlowGraph, Diagnostic, Environment,
    PlaceInfo, PlacePath, ProgramError, RValue, StructuredLowering,
)

from .loan_analysis import Facts, Output


@dataclass
class Lowered(ControlFlowGraph):
    facts: Facts = field(init=False)
    partial_signatures: bool = False

    def __post_init__(self) -> None:
        self.facts = Facts(cfg_edge=self.edges)

    def require_naive_language(self) -> None:
        if self.partial_signatures or any(spec is not None for spec in self.loop_headers.values()):
            raise ProgramError("Polonius Naive models whole signatures. Use refined for field views, Node contracts and invariants.")


@dataclass
class Analysis(CheckResult):
    lowered: Lowered
    output: Output
    diagnostics: tuple[Diagnostic, ...]

    def loans_at(self, point: str, variable: str) -> set[str]:
        origin = self.lowered.points[point].bindings[variable].origin
        return {loan for p, o, loan in self.output.origin_contains_loan_at if (p, o) == (point, origin)}


def _compatible(actual: ast.ValueType | None, expected: ast.ValueType | None) -> bool:
    if actual is None or expected is None:
        return actual is expected
    return type(actual) is type(expected) and actual.data == expected.data


def _return_prefixes(source: ast.MutRef, result: ast.MutRef) -> tuple[ast.FieldPath, ...]:
    """Every single subobject an opaque function could return under its contract."""
    if source.lifetime != result.lifetime:
        return ()

    def visit(data: ast.DataType, prefix: ast.FieldPath):
        if data == result.data or (isinstance(data, ast.Array) and data.element == result.data):
            if all(prefix + p in source.mask for p in result.mask):
                yield prefix
        elif isinstance(data, ast.Pair):
            yield from visit(data.first, (*prefix, 0))
            yield from visit(data.second, (*prefix, 1))

    return tuple(visit(source.data, ()))


def _is_data(data: ast.DataType) -> bool:
    if isinstance(data, ast.Pair):
        return _is_data(data.first) and _is_data(data.second)
    if isinstance(data, ast.Array):
        return isinstance(data.element, ast.IntType)
    return isinstance(data, ast.IntType)


class NaiveLowering(StructuredLowering[Lowered]):
    def __init__(self, program: ast.Program):
        super().__init__(program, Lowered())
        self.facts = self.ir.facts
        # Resolve accesses after every static loan site is known, including on back edges.
        self.accesses: dict[PlacePath, set[str]] = defaultdict(set)
        self.overwrites: dict[PlacePath, set[str]] = defaultdict(set)

    def check_signature(self, sig: ast.Signature, name: str) -> None:
        if len({p.name for p in sig.params}) != len(sig.params):
            raise ProgramError(f"{name}: duplicate parameter")
        result = sig.result
        modes = [p.mode for p in sig.params]
        if result is not None:
            modes.append(result)
        if sig.requires or sig.ensures or any(mode.need is not None for mode in modes):
            raise ProgramError(f"{name}: Node contracts require the refined engine")
        if any(not _is_data(mode.data) for mode in modes):
            raise ProgramError(f"{name}: expected int, an int array or a pair of data")
        self.ir.partial_signatures |= any(mode.fields is not None for mode in modes)
        if isinstance(result, ast.MutRef):
            if not any(isinstance(p.mode, ast.MutRef) and _return_prefixes(p.mode, result) for p in sig.params):
                raise ProgramError(f"{name}: returned borrow has no compatible input")

    def bind(self, name: str, mode: ast.ValueType, mutable: bool, env: Environment) -> Binding:
        binding = super().bind(name, mode, mutable, env)
        self.facts.path_is_var.add((binding.key, binding.key))
        if isinstance(mode, ast.MutRef):
            self.facts.use_of_var_derefs_origin.add((binding.key, binding.origin))
        return binding

    def ref_temp(self, point: str) -> str:
        name = self.new_temp()
        self.facts.use_of_var_derefs_origin.add((name, name))
        self.facts.var_defined_at.add((name, point))
        return name

    def use(self, part: PlaceInfo, point: str) -> None:
        self.facts.var_used_at.add((part.path.root, point))
        self.facts.path_accessed_at_base.add((part.path.root, point))

    def access_view(self, point: str, path: PlacePath, mode: ast.ValueType, *, cover: bool = False) -> None:
        paths = (path,) if mode.fields is None else tuple(path.fields(p) for p in sorted(mode.mask))
        for selected in paths:
            self.accesses[selected].add(point)
            if cover:
                self.overwrites[selected].add(point)

    def place(self, expr: ast.Place, env: Environment, point: str) -> PlaceInfo:
        site = self.ir.points[point].site
        if isinstance(expr, ast.Var):
            return self.variable(expr, env, point)
        if not isinstance(expr, (ast.Deref, ast.Field, ast.Index)):
            raise ProgramError(f"{site}: expected a place")
        base = self.place(expr.place, env, point)
        if isinstance(expr, ast.Deref) and isinstance(base.mode, ast.MutRef):
            return PlaceInfo(base.path.project("*"), ast.Own(base.mode.data, base.mode.fields), True, ast.Deref(base.expr))
        if isinstance(base.mode, ast.Own):
            data = base.mode.data
            if isinstance(expr, ast.Field) and isinstance(data, ast.Pair):
                part = (data.first, data.second)[expr.index]
                selected = frozenset(p[1:] for p in base.mode.mask if p[0] == expr.index)
                fields = selected if selected and selected != ast.leaf_paths(part) else None
                return PlaceInfo(base.path.project(f".{expr.index}"), ast.Own(part, fields), base.writable,
                                 ast.Field(base.expr, expr.index))
            if isinstance(expr, ast.Index) and isinstance(data, ast.Array):
                term = self.observe(expr.index, env, point)
                index = str(expr.index) if type(expr.index) is int else "*"
                return PlaceInfo(base.path.project(f"[{index}]"), INT, base.writable, ast.Index(base.expr, term))
        raise ProgramError(f"{site}: invalid projection {type(expr).__name__} on {base.mode}")

    def observe(self, expr: ast.Term, env: Environment, point: str) -> ast.Term:
        """Read a guard, subscript or length without taking ownership."""
        if type(expr) is int:
            return expr
        if isinstance(expr, (ast.Add, ast.Sub)):
            return type(expr)(self.observe(expr.left, env, point), self.observe(expr.right, env, point))
        if isinstance(expr, ast.Len):
            array = self.place(expr.place, env, point)
            if not isinstance(array.mode, ast.Own) or not isinstance(array.mode.data, ast.Array):
                raise ProgramError(f"{self.ir.points[point].site}: len requires an array")
            self.use(array, point)
            return array.mode.data.length
        part = self.place(expr, env, point)
        if part.mode != INT:
            raise ProgramError(f"{self.ir.points[point].site}: expected an integer")
        self.use(part, point)
        self.accesses[part.path].add(point)
        return part.expr

    def take(self, expr: ast.Place, env: Environment, point: str, *,
             expected: ast.ValueType | None = None) -> RValue:
        if not isinstance(expr, ast.Var):
            raise ProgramError(f"{self.ir.points[point].site}: a move requires a whole binding; "
                               "cannot move out of a borrowed or projected place")
        part = self.place(expr, env, point)
        key = part.path.root
        if expected is not None and not _compatible(part.mode, expected):
            raise ProgramError(f"{self.ir.points[point].site}: incompatible argument or return type")
        mode = part.mode if expected is None else replace(part.mode, fields=expected.fields)
        self.use(part, point)
        self.facts.path_moved_at_base.add((key, point))
        if isinstance(part.mode, ast.MutRef):
            self.access_view(point, part.path.project("*"), mode)
            temp = self.ref_temp(point)
            self.facts.subset_base.add((self.ir.bindings[key].origin, temp, point))
            return RValue(mode, ast.Var(temp))
        self.access_view(point, part.path, mode)
        return RValue(mode, part.expr)

    def call(self, expr: ast.Call, env: Environment, site: str) -> RValue:
        sig = self.call_signature(expr, site)
        # All reference arguments must remain live together at the call point.
        arguments: list[tuple[str, str]] = []
        for i, (arg, formal) in enumerate(zip(expr.args, sig.params)):
            point = self.point(site, f"arg[{i}]", env)
            item = self.take(arg, env, point, expected=formal.mode)
            if isinstance(formal.mode, ast.MutRef):
                assert item.ref_temp is not None
                arguments.append((item.ref_temp, formal.mode.lifetime))
        call = self.point(site, "call", env)
        self.facts.var_used_at.update((temp, call) for temp, _ in arguments)
        if isinstance(sig.result, ast.MutRef):
            result = self.ref_temp(call)
            self.facts.subset_base.update((temp, result, call) for temp, lifetime in arguments
                                          if lifetime == sig.result.lifetime)
            return RValue(sig.result, ast.Var(result))
        return RValue(sig.result, None)

    def value(self, expr: ast.Value, env: Environment, site: str, expected: ast.ValueType | None = None) -> RValue:
        point = self.point(site, "eval", env)
        if isinstance(expr, ast.Reborrow):
            raise ProgramError(f"{site}: partial reborrow requires the refined engine")
        if isinstance(expr, ast.Borrow):
            part = self.place(expr.place, env, point)
            if not part.writable or not isinstance(part.mode, ast.Own):
                raise ProgramError(f"{site}: mutable borrow requires writable data")
            view = part.mode
            if isinstance(expected, ast.MutRef) and expected.data == part.mode.data:
                view = ast.Own(part.mode.data, expected.fields)
            self.use(part, point)
            self.access_view(point, part.path, view)
            temp = self.ref_temp(point)
            if part.path.parts[:1] == ("*",):
                parent = self.ir.bindings[part.path.root].origin
                self.facts.subset_base.add((parent, temp, point))
            issued = self.point(site, "issue", env)
            loan = self.record_loan(site, expr.place, part.path)
            self.facts.loan_issued_at.add((temp, loan, issued))
            return RValue(ast.MutRef(temp, part.mode.data, view.fields), ast.Var(temp))
        if isinstance(expr, (ast.Var, ast.Field, ast.Index, ast.Deref)):
            return self.take(expr, env, point, expected=expected)
        return RValue(INT, self.owned_integer(expr, env, point, "eval"))

    def assignment(self, stmt: ast.Let | ast.Assign, env: Environment, site: str) -> Binding | None:
        if isinstance(stmt.value, ast.Call):
            item = self.call(stmt.value, env, site)
        else:
            item = self.value(stmt.value, env, site)
        if item.mode is None:
            raise ProgramError(f"{site}: a void call has no value to assign")
        new_binding = None
        if isinstance(stmt, ast.Let):
            new_binding = self.bind(stmt.name, item.mode, stmt.mutable, env)
            point = self.point(site, "define", env)
            target = PlaceInfo(PlacePath(new_binding.key), item.mode, True, ast.Var(new_binding.key))
        else:
            point = self.point(site, "write", env)
            target = self.place(stmt.target, env, point)
            if not target.writable or not _compatible(item.mode, target.mode):
                raise ProgramError(f"{site}: assignment to immutable or incompatible destination")
            if target.path.parts:
                # Writing a place overwrites the entire named subobject.
                target = replace(target, mode=ast.Own(target.mode.data))
            if not target.mode.mask <= item.mode.mask:
                raise ProgramError(f"{site}: assigned value does not provide all destination fields")
        root = target.path.root
        if target.path.parts:
            self.use(target, point)
        if isinstance(stmt, ast.Assign):
            if isinstance(target.mode, ast.Own):
                self.access_view(point, target.path, target.mode, cover=True)
            else:
                self.overwrites[target.path].add(point)
        if not target.path.parts:
            self.facts.var_defined_at.add((root, point))
            self.facts.path_assigned_at_base.add((root, point))
        if item.ref_temp is not None:
            # Leave a liveness boundary for the old destination before installing the RHS.
            install = self.point(site, "install", env)
            self.facts.var_used_at.add((item.ref_temp, install))
            self.facts.subset_base.add((item.ref_temp, self.ir.bindings[root].origin, install))
        return new_binding

    def end_scope(self, locals_: list[Binding], env: Environment, site: str) -> None:
        if not locals_:
            return
        end = self.point(site, "storage_dead", env)
        for binding in locals_:
            path = PlacePath(binding.key)
            if isinstance(binding.mode, ast.Own):
                self.accesses[path].add(end)
            self.overwrites[path].add(end)
            self.facts.var_defined_at.add((binding.key, end))

    def build(self, program: ast.Program) -> Lowered:
        env: Environment = {}
        universals = {name: f"U{i}" for i, name in enumerate(program.main.lifetimes)}
        for origin in universals.values():
            self.facts.universal_region.add(origin)
            self.facts.placeholder.add((origin, f"placeholder_{origin}"))
        params = [self.bind(p.name, p.mode, False, env) for p in program.main.params]
        entry = self.point("main", "entry", env)
        for p in params:
            self.facts.path_assigned_at_base.add((p.key, entry))
            if isinstance(p.mode, ast.MutRef):
                self.facts.subset_base.add((universals[p.mode.lifetime], p.origin, entry))
        locals_ = self.block(program.body, env, "body")
        item = RValue(None, None)
        expected = program.main.result
        if program.return_value is not None:
            item = self.value(program.return_value, env, "return", expected)
        if not _compatible(item.mode, expected):
            raise ProgramError("return: value does not match main's signature")
        ret = self.point("return", "exit_value", env)
        if item.ref_temp is not None and isinstance(expected, ast.MutRef):
            self.facts.var_used_at.add((item.ref_temp, ret))
            self.facts.subset_base.add((item.ref_temp, universals[expected.lifetime], ret))
        self.end_scope(params + locals_, env, "main")
        self.point("main", "exit", {})
        for loan, info in self.ir.loans.items():
            for path, points in self.accesses.items():
                if path.overlaps(info.path):
                    self.facts.loan_invalidated_at.update((p, loan) for p in points)
            for path, points in self.overwrites.items():
                if path.covers(info.path):
                    self.facts.loan_killed_at.update((loan, p) for p in points)
        return self.ir


def lower(program: ast.Program) -> Lowered:
    return NaiveLowering(program).build(program)


def diagnostics_for(program: ast.Program, ir: Lowered, output: Output) -> tuple[Diagnostic, ...]:
    diagnostics = []
    for key, loan in output.errors:
        p = ir.points[key]
        issued = ir.loans[loan]
        detail = f"access conflicts with {loan} (&mut {ir.describe_place(issued.path)} at {issued.site})"
        diagnostics.append(Diagnostic("borrow", key, p.site, p.phase, detail, loan))
    for key, path in output.move_errors:
        p = ir.points[key]
        detail = f"{ir.bindings[path].name} may be empty after a move"
        diagnostics.append(Diagnostic("move", key, p.site, p.phase, detail))
    names = {f"U{i}": name for i, name in enumerate(program.main.lifetimes)}
    for key, left, right in output.subset_errors:
        p = ir.points[key]
        detail = f"undeclared lifetime flow '{names[left]} -> '{names[right]}"
        diagnostics.append(Diagnostic("lifetime", key, p.site, p.phase, detail))
    diagnostics.sort(key=lambda d: (int(d.point[1:]), d.kind, d.detail))
    return tuple(diagnostics)
