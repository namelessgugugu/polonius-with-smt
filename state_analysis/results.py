"""Read-only queries over the solved program points and their symbolic states."""
from __future__ import annotations

from dataclasses import dataclass
from typing import TYPE_CHECKING

import z3 as z

from frontend import lab_ast as a
from frontend.control_flow import CheckResult, Diagnostic

from . import logical_tree as lt
from .logical_tree import INT, S, both, carries, empty, ite, lent_by, sort
from .refined_ir import RefinedCFG
from .transfer import Gamma

if TYPE_CHECKING:
    from .solver import Engine


@dataclass
class SlotView:
    """Read-only queries over a Γ term. W holds dependencies and J holds direct borrowers."""
    engine: Engine
    gamma: Gamma
    key: str
    data: a.DataType
    term: z.ExprRef

    def field_at(self, path):
        view = self
        for i in path:
            typ, t = lt.children(view.data, view.term)[i]
            t = ite(sort(view.data).is_empty(view.term), empty(typ, sort(view.data).cause(view.term)), t)
            view = SlotView(self.engine, self.gamma, self.key, typ, t)
        return view

    def index_at(self, i: int):
        if not isinstance(self.data, a.Array) or type(i) is not int or not 0 <= i < self.data.length:
            raise IndexError(i)
        s, typ = sort(self.data), self.data.element
        t = ite(s.is_empty(self.term), empty(typ, s.cause(self.term)), z.Select(s.elems(self.term), i))
        return SlotView(self.engine, self.gamma, self.key, typ, t)

    @property
    def header(self):
        if not isinstance(self.data, a.Array):
            raise TypeError("only arrays have a header")
        s = sort(self.data)
        t = ite(s.is_empty(self.term), S.empty(s.cause(self.term)), s.header(self.term))
        return SlotView(self.engine, self.gamma, self.key, INT, t)

    def may(self, prop):
        return not self.engine.proves(self.gamma.phi, z.Not(prop))

    @property
    def active(self):
        return {k for k in self.engine.loans if self.may(lt.contains_loan(self.data, self.term, k, carries))}

    @property
    def loans(self):
        return {self.engine.loans[k].name for k in self.active}

    @property
    def roots(self):
        return {r for k in self.active if (r := self.engine.loans[k].source) is not None}

    @property
    def invalidated_by(self):
        return {self.engine.loans[k].name for k in self.engine.issued
                if self.may(z.Not(self.engine.no_blame(self.data, self.term, k)))}

    @property
    def blocked_by(self):
        return {self.engine.loans[k].name for k in self.engine.issued
                if self.may(lt.contains_loan(self.data, self.term, k, lent_by))}

    @property
    def status(self):
        if self.may(sort(self.data).is_empty(self.term)):
            return "empty"
        if isinstance(self.data, a.Pair):
            statuses = {self.field_at((i,)).status for i in (0, 1)}
            return statuses.pop() if len(statuses) == 1 and "empty" not in statuses else "partial"
        if isinstance(self.data, a.Array):
            if self.engine.proves(self.gamma.phi, lt.weaken(self.data, self.term, a.Full(), {})[1]):
                return "ready"
            return "partial"
        if self.data == INT and self.may(S.is_lent(self.term)):
            return "dagger"
        return "ready"

    @property
    def presence(self):
        return {"ready": "full", "dagger": "full"}.get(self.status, self.status)

    @property
    def moved(self):
        s = sort(self.data)
        return self.may(both(s.is_empty(self.term), s.cause(self.term) == 0))

    @property
    def type_text(self):
        def render(v):
            if v.may(sort(v.data).is_empty(v.term)):
                return "empty"
            if isinstance(v.data, a.Pair):
                return f"pair<{render(v.field_at((0,)))}, {render(v.field_at((1,)))}>"
            if isinstance(v.data, a.Array):
                return f"array[{v.data.length}]"
            return "†int" if v.status == "dagger" else "int"
        body = render(self)
        if body != "empty" and isinstance(self.engine.ir.modes[self.key], a.MutRef):
            return "&{" + ", ".join(sorted(self.loans)) + "} mut " + body
        return body


@dataclass
class StateAnalysis(CheckResult):
    lowered: RefinedCFG
    nodes: dict[str, Gamma]
    diagnostics: tuple[Diagnostic, ...]
    excluded: dict
    logic: Engine

    def slot_at(self, point, name):
        g = self.nodes[point]
        key = self.lowered.points[point].bindings[name].key
        return SlotView(self.logic, g, key, self.logic.data(key), self.logic.get(g, key))

    def loans_at(self, point, variable):
        return self.slot_at(point, variable).loans

    def proves_at(self, point, test):
        g = self.nodes[point]
        v, valid = self.logic.inspect(g, test, self.lowered.points[point].bindings)
        return self.logic.proves(g.phi, both(valid, v))

    def reachable_facts(self):
        """Export facts for a separate Naive replay of the reachable common fragment."""
        from baseline import lower

        ref = lower(self.logic.program)
        ref.require_naive_language()
        by_site = {(p.site, p.phase): k for k, p in ref.points.items()}
        translate = {k: by_site.get((p.site, p.phase)) for k, p in self.lowered.points.items()}
        return ref.facts.on_cfg({translate[k] for k in self.nodes}, {(translate[p], translate[q]) for p, q in self.excluded})
