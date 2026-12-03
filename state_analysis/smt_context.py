"""Symbolic state Γ, loan registry, Z3 proof cache, diagnostics, and pure inspection."""
from __future__ import annotations

from collections import defaultdict
from dataclasses import dataclass
from functools import cache

import z3 as z

from frontend import lab_ast as a
from frontend.control_flow import Diagnostic, Environment

from . import logical_tree as lt
from . import refined_ir as ir
from .contracts import canonical
from .logical_tree import INT, NO_LOANS, S, Capture, both, ite, simp, sort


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


class SmtContext:
    """Shared IR, loan ID table, Z3 solvers, diagnostic recorder, and pure expression evaluator."""

    def __init__(self, tree: a.Program, timeout: int):
        self.ir = ir.lower(tree)
        self.program = tree

        # Main solver checks safety/contract proof obligations; inference_solver uses a
        # tighter budget for optional loop-predicate filtering and loan cleanup queries.
        self.solver = z.Solver()
        self.solver.set(timeout=timeout)
        self.inference_solver = z.Solver()
        self.inference_solver.set(timeout=min(timeout, 100) if timeout > 0 else 100)

        self.cache: dict[z.BoolRef, bool] = {}
        # Immutable slot terms recur across CFG edges; reuse their quantified membership queries.
        self.contains_loan = cache(lt.contains_loan)
        self.unknown: set[tuple[z.BoolRef, bool]] = set()

        self.loans: dict[int, LoanInfo] = {}
        self.seeds: dict[str, z.ExprRef] = {}
        self.entry_names: dict[str, Capture] = {}
        self.entry_phi: z.BoolRef = z.BoolVal(True)
        self.errors: dict[tuple[str, str], Diagnostic] = {}
        self.p: str = "P0"
        self.direct_loans: dict[str, list[int]] = defaultdict(list)

        # Assign numeric IDs to persistent input loans (I_<param>) and local borrow sites (L0, L1, ...).
        for binding in self.ir.points["P0"].bindings.values():
            if isinstance(binding.mode, a.MutRef):
                self.loans[len(self.loans) + 1] = LoanInfo(
                    f"I_{binding.name}",
                    Root("input", binding.mode.lifetime),
                )
        for name, loan in self.ir.loans.items():
            root = loan.path.root
            source = Root("local", root) if isinstance(self.ir.modes[root], a.Own) else None
            loan_id = len(self.loans) + 1
            self.loans[loan_id] = LoanInfo(name, source)
            self.direct_loans[root].append(loan_id)

        self.loan_ids: dict[str, int] = {info.name: k for k, info in self.loans.items()}
        self.issued: tuple[int, ...] = tuple(self.loan_ids[name] for name in self.ir.loans)

    def data(self, key: str) -> a.DataType:
        """Return the canonical DataType of a binding or temporary slot key."""
        return canonical(self.ir.modes[key].data)

    def get(self, gamma: Gamma, key: str) -> z.ExprRef:
        """Read a slot term from Γ, defaulting absent bindings to an Empty slot."""
        return gamma.slots[key] if key in gamma.slots else lt.empty(self.data(key))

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

    def proves(self, phi: z.BoolRef, assertion: z.BoolRef, *, candidate: bool = False) -> bool:
        """Return True iff Z3 proves ``phi => assertion`` (i.e. ``phi ∧ ¬assertion`` is UNSAT)."""
        bad = both(phi, z.Not(assertion))
        if z.is_false(bad) or z.is_true(bad):
            return z.is_false(bad)
        if bad not in self.cache:
            if (bad, candidate) in self.unknown:
                return False
            solver = self.inference_solver if candidate else self.solver
            solver.push()
            try:
                solver.add(bad)
                answer = solver.check()
                if answer == z.unknown:
                    # A cheap optional template query must not decide a later proof obligation.
                    self.unknown.add((bad, candidate))
                    return False
                self.cache[bad] = answer == z.unsat
            finally:
                solver.pop()
        return self.cache[bad]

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
        if self.proves(gamma.phi, ok):
            return tree, caps
        # A lost reference leaf retains its invalidating loan as diagnostic evidence.
        cause = ite(sort(data).is_empty(term), sort(data).cause(term), z.IntVal(0))
        if data != INT:
            for loan_id in self.issued:
                if not self.proves(gamma.phi, self.no_blame(data, term, loan_id)):
                    cause = z.IntVal(loan_id)
                    break
            else:
                cause = z.IntVal(0)
        self.require(gamma, ok, detail, cause=cause)
        return tree, caps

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

    def inspect(self, gamma: Gamma, expr: a.Term | a.Compare, bindings: Environment):
        """Pure observation for predicates and queries; selector results require constructor guards."""
        if type(expr) is int:
            return INT, S.ready(expr, NO_LOANS), z.BoolVal(True)
        if isinstance(expr, a.Var):
            key = bindings[expr.name].key
            return self.data(key), self.get(gamma, key), z.BoolVal(True)
        if isinstance(expr, a.Deref):
            return self.inspect(gamma, expr.place, bindings)
        if isinstance(expr, (a.Field, a.Index, a.Len)):
            data, term, ok = self.inspect(gamma, expr.place, bindings)
            s = sort(data)
            ok = both(ok, z.Not(s.is_empty(term)))
            if isinstance(expr, a.Len):
                base = expr.place
                while not isinstance(base, a.Var):
                    base = base.place
                if isinstance(bindings[base.name].mode, a.MutRef):
                    ok = both(ok, z.Not(S.is_empty(s.header(term))))
                return INT, S.ready(s.length(term), NO_LOANS), ok
            if isinstance(expr, a.Field):
                child_type, child_term = lt.children(data, term)[expr.index]
                return child_type, child_term, ok
            _, idx_term, valid = self.inspect(gamma, expr.index, bindings)
            idx_val = S.value(idx_term)
            return (
                data.element,
                z.Select(s.elems(term), idx_val),
                both(ok, valid, S.is_ready(idx_term), lt.domain(idx_val, s.length(term))),
            )
        _, left, left_ok = self.inspect(gamma, expr.left, bindings)
        _, right, right_ok = self.inspect(gamma, expr.right, bindings)
        names = {
            "l": Capture(S.value(left), both(left_ok, S.is_ready(left))),
            "r": Capture(S.value(right), both(right_ok, S.is_ready(right))),
        }
        op = (a.Compare(expr.op, a.Var("l"), a.Var("r")) if isinstance(expr, a.Compare)
              else type(expr)(a.Var("l"), a.Var("r")))
        val = lt.pure(op, names)
        if isinstance(expr, a.Compare):
            return val.value, val.defined
        return INT, S.ready(val.value, NO_LOANS), val.defined
