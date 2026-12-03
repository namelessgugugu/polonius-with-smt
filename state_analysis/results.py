"""Read-only queries over solved CFG program points and their symbolic Γ states."""
from __future__ import annotations

from dataclasses import dataclass

import z3 as z

from frontend import lab_ast as a
from frontend.control_flow import CheckResult, Diagnostic

from . import logical_tree as lt
from .logical_tree import INT, S, both, carries, empty, ite, lent_by, sort
from .refined_ir import RefinedCFG
from .smt_context import Gamma, StateQueries


@dataclass
class SlotView:
    """Read-only query view over a Γ SMT term.

    Terminology alignment with the permission tree:
    - ``loans``: loan names that may appear in ``W`` (dependencies watched by this reference).
    - ``blocked_by``: loan names that may appear in ``J`` (direct borrowers blocking this owner/parent).
    - ``status``: ``"empty"``, ``"ready"``, ``"partial"``, or ``"dagger"`` (meaning SMT ``Lent``, written ``†int``).
    """

    queries: StateQueries
    gamma: Gamma
    key: str
    data: a.DataType
    term: z.ExprRef

    def field_at(self, path: a.FieldPath) -> SlotView:
        """Project into a nested pair field path such as ``(0, 1)``."""
        view = self
        for idx in path:
            if not isinstance(view.data, a.Pair):
                raise TypeError("only pairs have fields")
            if type(idx) is not int or idx not in (0, 1):
                raise IndexError(idx)
            typ, child = lt.children(view.data, view.term)[idx]
            child = ite(sort(view.data).is_empty(view.term), empty(typ, sort(view.data).cause(view.term)), child)
            view = SlotView(self.queries, self.gamma, self.key, typ, child)
        return view

    def index_at(self, index: int) -> SlotView:
        """Project into a concrete in-bounds array element."""
        if not isinstance(self.data, a.Array) or type(index) is not int or not 0 <= index < self.data.length:
            raise IndexError(index)
        s, typ = sort(self.data), self.data.element
        elem = ite(s.is_empty(self.term), empty(typ, s.cause(self.term)), z.Select(s.elems(self.term), index))
        return SlotView(self.queries, self.gamma, self.key, typ, elem)

    @property
    def header(self) -> SlotView:
        """Return the independent array-header permission leaf for an array slot."""
        if not isinstance(self.data, a.Array):
            raise TypeError("only arrays have a header")
        s = sort(self.data)
        hdr = ite(s.is_empty(self.term), S.empty(s.cause(self.term)), s.header(self.term))
        return SlotView(self.queries, self.gamma, self.key, INT, hdr)

    def may(self, prop: z.BoolRef) -> bool:
        """Return True when the path constraint does not rule out ``prop``."""
        return not self.queries.proves(self.gamma.phi, z.Not(prop))

    @property
    def active(self) -> set[int]:
        """Numeric loan IDs that may occur in ``W`` anywhere inside this slot."""
        return {k for k in self.queries.loans if self.may(lt.contains_loan(self.data, self.term, k, carries))}

    @property
    def loans(self) -> set[str]:
        """Loan names (e.g. ``L0``, ``I_p``) that may occur in ``W`` inside this slot."""
        return {self.queries.loans[k].name for k in self.active}

    @property
    def roots(self):
        """Underlying storage roots (local bindings or input lifetimes) reachable via ``W``."""
        return {r for k in self.active if (r := self.queries.loans[k].source) is not None}

    @property
    def invalidated_by(self) -> set[str]:
        """Loan names that may have caused an ``Empty`` diagnostic blame in this slot."""
        return {self.queries.loans[k].name for k in self.queries.issued
                if self.may(z.Not(self.queries.no_blame(self.data, self.term, k)))}

    @property
    def blocked_by(self) -> set[str]:
        """Direct borrower loan names that may appear in ``J`` on leaves of this slot."""
        return {self.queries.loans[k].name for k in self.queries.issued
                if self.may(lt.contains_loan(self.data, self.term, k, lent_by))}

    @property
    def status(self) -> str:
        """High-level permission summary: ``empty``, ``partial``, ``dagger`` (Lent), or ``ready``."""
        if self.may(sort(self.data).is_empty(self.term)):
            return "empty"
        if isinstance(self.data, a.Pair):
            statuses = {self.field_at((i,)).status for i in (0, 1)}
            return statuses.pop() if len(statuses) == 1 and "empty" not in statuses else "partial"
        if isinstance(self.data, a.Array):
            if self.queries.proves(self.gamma.phi, lt.weaken(self.data, self.term, a.Full(), {})[1]):
                return "ready"
            return "partial"
        if self.data == INT and self.may(S.is_lent(self.term)):
            return "dagger"
        return "ready"

    @property
    def moved(self) -> bool:
        """Return True iff this slot may be empty due to a move/undelivered value (cause == 0)."""
        s = sort(self.data)
        return self.may(both(s.is_empty(self.term), s.cause(self.term) == 0))

    @property
    def type_text(self) -> str:
        """Human-readable permission type summary (using ``†int`` for lent integers)."""
        def render(view: SlotView) -> str:
            if view.may(sort(view.data).is_empty(view.term)):
                return "empty"
            if isinstance(view.data, a.Pair):
                return f"pair<{render(view.field_at((0,)))}, {render(view.field_at((1,)))}>"
            if isinstance(view.data, a.Array):
                return f"array[{view.data.length}]"
            return "†int" if view.status == "dagger" else "int"

        body = render(self)
        if body != "empty" and isinstance(self.queries.ir.modes[self.key], a.MutRef):
            return "&{" + ", ".join(sorted(self.loans)) + "} mut " + body
        return body


@dataclass
class StateAnalysis(CheckResult):
    """Completed forward-Γ analysis result with read-only point, slot, and proof queries."""
    lowered: RefinedCFG
    nodes: dict[str, Gamma]
    diagnostics: tuple[Diagnostic, ...]
    excluded: dict[tuple[str, str], str]
    logic: StateQueries

    def slot_at(self, point: str, name: str) -> SlotView:
        """Inspect binding ``name`` at CFG ``point``."""
        gamma = self.nodes[point]
        key = self.lowered.points[point].bindings[name].key
        return SlotView(self.logic, gamma, key, self.logic.data(key), self.logic.get(gamma, key))

    def loans_at(self, point: str, variable: str) -> set[str]:
        """Return all loan names that may be watched by ``variable`` at ``point``."""
        return self.slot_at(point, variable).loans

    def proves_at(self, point: str, test: a.Compare) -> bool:
        """Return True iff Γ at ``point`` proves the pure comparison ``test``."""
        if not isinstance(test, a.Compare):
            raise a.ProgramError("a proof query requires an integer comparison")
        gamma = self.nodes[point]
        val, valid = self.logic.inspect(gamma, test, self.lowered.points[point].bindings)
        return self.logic.proves(gamma.phi, both(valid, val))

    def reachable_facts(self):
        """Export Naive facts for points reached by Γ, excluding edges it pruned."""
        from baseline import lower

        ref = lower(self.logic.program)
        ref.require_naive_language()
        by_site = {(p.site, p.phase): k for k, p in ref.points.items()}
        translate = {k: by_site.get((p.site, p.phase)) for k, p in self.lowered.points.items()}
        return ref.facts.on_cfg(
            {translate[k] for k in self.nodes},
            {(translate[p], translate[q]) for p, q in self.excluded},
        )
