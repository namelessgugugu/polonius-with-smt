"""Symbolic state Γ, loan registry, Z3 proof cache, diagnostics, and pure inspection."""
from __future__ import annotations

from collections import defaultdict
from dataclasses import dataclass
from functools import cache
from types import MappingProxyType

import z3 as z

from frontend import lab_ast as a
from frontend.control_flow import Diagnostic, Environment

from . import logical_tree as lt
from . import refined_ir as ir
from .logical_tree import INT, S, Capture, both, ite, simp, sort


@dataclass
class Gamma:
    """Symbolic program state at a CFG point: binding/temp slots plus shared path formula φ."""
    slots: dict[str, z.ExprRef]
    phi: z.BoolRef

    def copy(self) -> Gamma:
        return Gamma(self.slots.copy(), self.phi)


@dataclass(frozen=True)
class Root:
    """Underlying storage origin of a loan: either a function input lifetime or a local binding."""
    kind: str
    name: str


@dataclass(frozen=True)
class LoanInfo:
    """Static classification used to check the lifetime of a returned loan."""
    name: str
    source: Root | None


class _ProofCache:
    def __init__(self):
        self.answers: dict[z.BoolRef, bool] = {}
        self.unknown: set[tuple[z.BoolRef, bool]] = set()

    def proves(self, solver: z.Solver, phi: z.BoolRef, assertion: z.BoolRef, *, candidate: bool = False) -> bool:
        bad = both(phi, z.Not(assertion))
        if z.is_false(bad) or z.is_true(bad):
            return z.is_false(bad)
        if bad not in self.answers:
            if (bad, candidate) in self.unknown:
                return False
            solver.push()
            try:
                solver.add(bad)
                answer = solver.check()
                if answer == z.unknown:
                    # A cheap optional template query must not decide a later proof obligation.
                    self.unknown.add((bad, candidate))
                    return False
                self.answers[bad] = answer == z.unsat
            finally:
                solver.pop()
        return self.answers[bad]


class StateQueries:
    """Read-only observations of solved states using the main proof budget."""

    def __init__(self, graph: ir.RefinedCFG, loans: dict[int, LoanInfo],
                 solver: z.Solver, proofs: _ProofCache):
        self.ir = graph
        self.loans = MappingProxyType(loans)
        self.loan_ids = MappingProxyType({info.name: k for k, info in loans.items()})
        self.issued = tuple(self.loan_ids[name] for name in graph.loans)
        self._solver = solver
        self._proofs = proofs

    def data(self, key: str) -> a.DataType:
        return self.ir.modes[key].data

    def get(self, gamma: Gamma, key: str) -> z.ExprRef:
        return gamma.slots[key] if key in gamma.slots else lt.empty(self.data(key))

    def proves(self, phi: z.BoolRef, assertion: z.BoolRef) -> bool:
        """Return True when Z3 proves the assertion under the given path constraint."""
        return self._proofs.proves(self._solver, phi, assertion)

    def no_blame(self, data: a.DataType, term: z.ExprRef, loan_id: int) -> z.BoolRef:
        """Assert that no empty node in ``term`` carries diagnostic blame for ``loan_id``."""
        s = sort(data)
        if isinstance(data, a.IntType):
            return z.Not(both(s.is_empty(term), s.cause(term) == loan_id))
        if isinstance(data, a.Pair):
            inner = both(*(self.no_blame(child_type, child_term, loan_id)
                           for child_type, child_term in lt.children(data, term)))
        else:
            h = lt.index()
            inner = both(
                self.no_blame(INT, s.header(term), loan_id),
                lt.forall(
                    h,
                    z.Implies(
                        lt.domain(h, s.length(term)),
                        self.no_blame(data.element, z.Select(s.elems(term), h), loan_id),
                    ),
                ),
            )
        return ite(s.is_empty(term), s.cause(term) != loan_id, inner)

    def inspect(self, gamma: Gamma, expr: a.Term | a.Compare, bindings: Environment):
        """Pure observation for predicates and queries; selector results require constructor guards."""
        if type(expr) is int:
            return INT, lt.owned(expr), z.BoolVal(True)
        if isinstance(expr, (a.Var, a.Deref)):
            var = expr.place if isinstance(expr, a.Deref) else expr
            if not isinstance(var, a.Var) or var.name not in bindings:
                raise a.ProgramError(f"invalid binding in observation: {expr!r}")
            binding = bindings[var.name]
            if isinstance(binding.mode, a.MutRef) != isinstance(expr, a.Deref):
                raise a.ProgramError(f"invalid dereference or bare reference in observation: {expr!r}")
            return binding.mode.data, self.get(gamma, binding.key), z.BoolVal(True)
        if isinstance(expr, (a.Field, a.Index, a.Len)):
            data, term, ok = self.inspect(gamma, expr.place, bindings)
            expected = a.Pair if isinstance(expr, a.Field) else a.Array
            if not isinstance(data, expected):
                raise a.ProgramError(f"{type(expr).__name__} requires {expected.__name__} data")
            s = sort(data)
            ok = both(ok, z.Not(s.is_empty(term)))
            if isinstance(expr, a.Len):
                base = expr.place
                while not isinstance(base, a.Var):
                    base = base.place
                if isinstance(bindings[base.name].mode, a.MutRef):
                    ok = both(ok, z.Not(S.is_empty(s.header(term))))
                return INT, lt.owned(s.length(term)), ok
            if isinstance(expr, a.Field):
                child_type, child_term = lt.children(data, term)[expr.index]
                return child_type, child_term, ok
            idx_type, idx_term, valid = self.inspect(gamma, expr.index, bindings)
            if idx_type != INT:
                raise a.ProgramError("an array index requires an integer")
            idx_val = S.value(idx_term)
            return (
                data.element,
                z.Select(s.elems(term), idx_val),
                both(ok, valid, S.is_ready(idx_term), lt.domain(idx_val, s.length(term))),
            )
        left_type, left, left_ok = self.inspect(gamma, expr.left, bindings)
        right_type, right, right_ok = self.inspect(gamma, expr.right, bindings)
        if left_type != INT or right_type != INT:
            raise a.ProgramError("arithmetic and comparisons require integers")
        names = {
            "l": Capture(S.value(left), both(left_ok, S.is_ready(left))),
            "r": Capture(S.value(right), both(right_ok, S.is_ready(right))),
        }
        op = (a.Compare(expr.op, a.Var("l"), a.Var("r")) if isinstance(expr, a.Compare)
              else type(expr)(a.Var("l"), a.Var("r")))
        val = lt.pure(op, names)
        if isinstance(expr, a.Compare):
            return val.value, val.defined
        return INT, lt.owned(val.value), val.defined


class SmtContext:
    """Mutable analysis context for checking and recording transfer obligations."""

    def __init__(self, tree: a.Program, timeout: int):
        self.ir = ir.lower(tree)
        self.program = tree
        self.solver = z.Solver()
        self.solver.set(timeout=timeout)
        self.inference_solver = z.Solver()
        self.inference_solver.set(timeout=min(timeout, 100) if timeout > 0 else 100)
        self._proofs = _ProofCache()

        loans: dict[int, LoanInfo] = {}
        self.contains_loan = cache(lt.contains_loan)
        self.seeds: dict[str, z.ExprRef] = {}
        self.entry_names: dict[str, Capture] = {}
        self.entry_phi: z.BoolRef = z.BoolVal(True)
        self.errors: dict[tuple[str, str], Diagnostic] = {}
        self.p: str = "P0"
        self.direct_loans: dict[str, list[int]] = defaultdict(list)

        # Assign numeric IDs to persistent input loans (I_<param>) and local borrow sites (L0, L1, ...).
        for binding in self.ir.points["P0"].bindings.values():
            if isinstance(binding.mode, a.MutRef):
                loans[len(loans) + 1] = LoanInfo(
                    f"I_{binding.name}",
                    Root("input", binding.mode.lifetime),
                )
        for name, loan in self.ir.loans.items():
            root = loan.path.root
            source = Root("local", root) if isinstance(self.ir.modes[root], a.Own) else None
            loan_id = len(loans) + 1
            loans[loan_id] = LoanInfo(name, source)
            self.direct_loans[root].append(loan_id)

        self.queries = StateQueries(self.ir, loans, self.solver, self._proofs)
        self.loans = self.queries.loans
        self.loan_ids = self.queries.loan_ids
        self.issued = self.queries.issued

    def data(self, key: str) -> a.DataType:
        return self.queries.data(key)

    def get(self, gamma: Gamma, key: str) -> z.ExprRef:
        return self.queries.get(gamma, key)

    def proves(self, phi: z.BoolRef, assertion: z.BoolRef, *, candidate: bool = False) -> bool:
        solver = self.inference_solver if candidate else self.solver
        return self._proofs.proves(solver, phi, assertion, candidate=candidate)

    def no_blame(self, data: a.DataType, term: z.ExprRef, loan_id: int) -> z.BoolRef:
        return self.queries.no_blame(data, term, loan_id)

    def inspect(self, gamma: Gamma, expr: a.Term | a.Compare, bindings: Environment):
        return self.queries.inspect(gamma, expr, bindings)

    def place_name(self, expr: a.Place) -> str:
        """Render a lowered place expression back to user-facing binding names for diagnostics."""
        if isinstance(expr, a.Var):
            binding = self.ir.bindings.get(expr.name)
            return binding.name if binding else expr.name
        if isinstance(expr, a.Deref):
            return f"(*{self.place_name(expr.place)})"
        if isinstance(expr, a.Field):
            return f"{self.place_name(expr.place)}.{expr.index}"
        idx = expr.index if type(expr.index) is int else "…"
        return f"{self.place_name(expr.place)}[{idx}]"

    def require(
        self,
        gamma: Gamma,
        assertion: z.BoolRef,
        detail: str,
        *,
        kind: str = "move",
        cause: z.ArithRef | None = None,
    ) -> bool:
        """Verify an obligation under Γ; record a diagnostic and refine φ on failure."""
        if self.proves(gamma.phi, assertion):
            return True
        loan = None
        if cause is not None:
            for loan_id in self.issued:
                if not self.proves(both(gamma.phi, z.Not(assertion)), cause != loan_id):
                    loan, kind = self.loans[loan_id].name, "borrow"
                    break
        point = self.ir.points[self.p]
        msg = Diagnostic(kind, self.p, point.site, point.phase, detail, loan)
        self.errors[(self.p, detail)] = msg
        # Continue checking the executions on which this operation succeeded.
        gamma.phi = both(gamma.phi, assertion)
        return False

    def grant(
        self,
        gamma: Gamma,
        data: a.DataType,
        term: z.ExprRef,
        need: a.Node,
        names: dict[str, Capture],
        detail: str,
    ) -> tuple[z.ExprRef, dict[str, Capture]]:
        """Weaken ``term`` to satisfy permission ``need``, recording blame if any leaf is missing."""
        tree, ok, caps = lt.weaken(data, term, need, names)
        self.check_grant(gamma, data, tree, ok, detail)
        return tree, caps

    def check_grant(
        self,
        gamma: Gamma,
        data: a.DataType,
        tree: z.ExprRef,
        ok: z.BoolRef,
        detail: str,
    ) -> None:
        """Discharge the availability obligation for a previously selected view."""
        if self.proves(gamma.phi, ok):
            return
        # Only a missing part of the requested view can explain this failure.
        cause = ite(sort(data).is_empty(tree), sort(data).cause(tree), z.IntVal(0))
        if data != INT:
            failure = both(gamma.phi, z.Not(ok))
            for loan_id in self.issued:
                if not self.proves(failure, self.no_blame(data, tree, loan_id)):
                    cause = z.IntVal(loan_id)
                    break
        self.require(gamma, ok, detail, cause=cause)

    def contract(
        self,
        gamma: Gamma,
        conditions: tuple[a.Predicate, ...],
        names: dict[str, Capture],
        *,
        assume: bool = False,
        boundary: str = "precondition",
    ) -> None:
        """Either assume or prove a list of pure contract predicates against captured snapshots."""
        for test in conditions:
            val = lt.pure(test, names)
            prop = both(val.defined, val.value)
            if assume:
                gamma.phi = both(gamma.phi, prop)
            else:
                self.require(gamma, prop, f"cannot prove {boundary}: {test}", kind="contract")

    def condition(self, gamma: Gamma, test: a.Compare) -> z.BoolRef:
        """Evaluate a lowered CFG branch condition over ready integer slots in Γ."""
        captures = {
            name: Capture(S.value(term), S.is_ready(term))
            for name, term in gamma.slots.items()
            if self.data(name) == INT
        }
        return lt.pure(test, captures).value

    def scalar(self, gamma: Gamma, expr: a.Term) -> z.ArithRef:
        """Evaluate an integer expression whose variable leaves are lowered binding/temp keys."""
        if type(expr) is int:
            return z.IntVal(expr)
        if isinstance(expr, a.Var):
            term = self.get(gamma, expr.name)
            self.require(gamma, S.is_ready(term), "integer operand is unavailable", cause=S.cause(term))
            return simp(S.value(term))
        left, right = self.scalar(gamma, expr.left), self.scalar(gamma, expr.right)
        return simp(left + right if isinstance(expr, a.Add) else left - right)
