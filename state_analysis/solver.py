"""Forward worklist, guarded CFG joins, and inductive predicate-abstracted loop headers."""
from __future__ import annotations

from collections import defaultdict
from heapq import heappop, heappush

import z3 as z

from frontend import lab_ast as a

from . import logical_tree as lt
from .logical_tree import INT, NO_LOANS, S, both, either, forall, ite, lent_by, simp, sort, watches
from .loop_hints import value_hints
from .results import StateAnalysis
from .smt_context import Gamma
from .transfer import Transfer


class Engine(Transfer):
    """Propagate single-point Γ transfer semantics to a fixed point over the function CFG."""

    def __init__(self, tree: a.Program, timeout: int):
        super().__init__(tree, timeout)
        self.all_loans = lt.loan_set(self.loans)
        self.nodes: dict[str, Gamma] = {}
        self.loops: dict[str, tuple[z.BoolRef, ...]] = {}
        self.failed_invariants: set[str] = set()
        self.candidates: dict[str, tuple[dict[str, z.ExprRef], tuple[z.BoolRef, ...], z.BoolRef]] = {}

    def invariant(self, point: str, gamma: Gamma, spec: a.LoopInvariant) -> z.BoolRef:
        """Encode an optional user-provided ``LoopInvariant`` as a single Z3 obligation."""
        names, obligations = {}, []
        for name, need in spec.slots:
            key = self.ir.points[point].bindings[name].key
            _, ok, caps = lt.weaken(self.data(key), self.get(gamma, key), need, names)
            names.update(caps)
            obligations.append(ok)
        for test in spec.conditions:
            val = lt.pure(test, names)
            obligations.append(both(val.defined, val.value))
        return both(*obligations)

    def templates(
        self,
        point: str,
        symbols: dict[str, z.ExprRef],
        first: Gamma,
    ) -> tuple[z.BoolRef, ...]:
        """Build the finite predicate vocabulary for loop header ``point``."""
        thresholds, guards = value_hints(self.ir, point, self.program.main, symbols)

        def predicates(data: a.DataType, term: z.ExprRef, is_ref: bool, direct: tuple[int, ...] | list[int], constants):
            s = sort(data)
            present = z.Not(s.is_empty(term))
            yield present
            yield s.is_empty(term)
            for loan_id in (0, *self.issued):
                yield z.Implies(s.is_empty(term), s.cause(term) != loan_id)
            if data == INT:
                yield S.is_ready(term)
                yield S.is_lent(term)
                for loan_id in direct:
                    yield z.Not(lent_by(term, loan_id))
                    yield z.Implies(S.is_lent(term), z.IsMember(loan_id, S.borrowers(term)))
                for const in constants:
                    for test in (S.value(term) == const, S.value(term) < const, S.value(term) <= const):
                        yield z.Implies(S.is_ready(term), test)
                        yield z.Implies(S.is_ready(term), z.Not(test))
                if is_ref:
                    w = watches(term)
                    roots = []
                    for loan_id, loan in self.loans.items():
                        member = z.IsMember(loan_id, w)
                        yield z.Not(member)
                        yield z.Implies(present, member)
                        if loan.source is not None:
                            roots.append(member)
                    yield z.Implies(present, either(*roots))
            elif isinstance(data, a.Pair):
                for child_type, child_term in lt.children(data, term):
                    for prop in predicates(child_type, child_term, is_ref, direct, constants):
                        yield z.Implies(present, prop)
            else:
                yield z.Implies(present, s.length(term) == data.length)
                for prop in predicates(INT, s.header(term), is_ref, direct, ()):
                    yield z.Implies(present, prop)
                h = lt.index()
                for prop in predicates(data.element, z.Select(s.elems(term), h), is_ref, direct, ()):
                    yield forall(h, z.Implies(both(present, lt.domain(h, s.length(term))), prop))

        candidates = [first.phi]
        for key, symbol in symbols.items():
            candidates.extend(
                predicates(
                    self.data(key),
                    symbol,
                    isinstance(self.ir.modes[key], a.MutRef),
                    self.direct_loans.get(key, ()),
                    thresholds[key],
                )
            )
            # Only an inductive whole-slot equality can carry a prophecy over
            # the back edge. Reissuing the same loan ID gives a fresh prediction.
            candidates.append(symbol == self.get(first, key))
            if key in self.seeds:
                candidates.append(symbol == self.seeds[key])

        # Include relational guard templates that refer to bindings visible at this header.
        header_gamma = Gamma(symbols, z.BoolVal(True))
        visible = self.ir.points[point].bindings
        for test in guards:
            prop, ok = self.inspect(header_gamma, test, visible)
            candidates.extend((both(ok, prop), both(ok, z.Not(prop))))
        return tuple(dict.fromkeys(simp(c) for c in candidates if not z.is_true(simp(c))))

    def loop_entry(self, point: str, incoming: Gamma) -> Gamma | None:
        """Widen an incoming edge at loop header ``point`` by filtering candidate predicates."""
        if point not in self.candidates:
            syms = {k: z.FreshConst(sort(self.data(k)), f"{point}_{k}")
                    for k in incoming.slots if k in self.ir.bindings}
            # Fresh SMT symbols range over arbitrary integers and sets. Entry and all
            # transfers use only loan IDs from this program, including at a loop header.
            domains = []
            for key, term in syms.items():
                is_ref = isinstance(self.ir.modes[key], a.MutRef)
                # Each lent leaf has one direct loan per execution, issued on this binding.
                direct = [z.SetAdd(NO_LOANS, loan_id) for loan_id in self.direct_loans.get(key, ())]

                def valid_leaf(leaf: z.ExprRef) -> z.BoolRef:
                    w = watches(leaf)
                    valid_w = z.IsSubset(w, self.all_loans) if is_ref else w == NO_LOANS
                    valid_j = either(*(S.borrowers(leaf) == singleton for singleton in direct))
                    return both(valid_w, z.Implies(S.is_lent(leaf), valid_j))

                domains.append(lt.every(self.data(key), term, valid_leaf))
            self.candidates[point] = syms, self.templates(point, syms, incoming), both(*domains)

        syms, templates, domain = self.candidates[point]
        replacements = [(sym, self.get(incoming, key)) for key, sym in syms.items()]
        kept = self.loops.get(point, templates)
        kept = tuple(pred for pred in kept
                     if self.proves(incoming.phi, z.substitute(pred, *replacements), candidate=True))

        lost_invariant = False
        spec = self.ir.loop_headers[point]
        if spec is not None and point not in self.failed_invariants:
            self.p = point
            if not self.require(incoming.copy(), self.invariant(point, incoming, spec),
                                "loop invariant fails on entry or back edge", kind="invariant"):
                self.failed_invariants.add(point)
                lost_invariant = True

        if self.loops.get(point) == kept and not lost_invariant:
            return None

        self.loops[point] = kept
        gamma = Gamma(syms.copy(), both(self.entry_phi, domain, *kept))
        if spec is not None and point not in self.failed_invariants:
            gamma.phi = both(gamma.phi, self.invariant(point, gamma, spec))
        self.kill_unborrowed(gamma)
        return gamma

    def merge(self, inputs: list[Gamma]) -> Gamma:
        """Join predecessor states using one shared fresh boolean selector per merge."""
        gamma = inputs[0]
        for other in inputs[1:]:
            choice = z.FreshBool("predecessor")
            # One shared selector retains correlations between every slot and its path facts.
            slots = {
                key: ite(choice, self.get(gamma, key), self.get(other, key))
                for key in (gamma.slots.keys() | other.slots.keys())
                if key in self.ir.bindings
            }
            gamma = Gamma(slots, ite(choice, gamma.phi, other.phi))
        return gamma

    def run(self) -> StateAnalysis:
        """Run the forward priority-queue worklist until all reachable CFG points stabilize."""
        self.nodes.clear()
        self.loops.clear()
        self.candidates.clear()
        self.failed_invariants.clear()
        self.errors.clear()
        self.entry_names.clear()
        succ: dict[str, list[str]] = defaultdict(list)
        for src, dst in self.ir.edges:
            succ[src].append(dst)

        queue: list[int] = [0]
        queued: set[str] = {"P0"}
        incoming: dict[str, dict[str, Gamma]] = defaultdict(dict)
        incoming["P0"]["entry"] = self.entry()
        excluded: dict[tuple[str, str], str] = {}

        while queue:
            point = f"P{heappop(queue)}"
            queued.remove(point)
            states = list(incoming[point].values())
            if point in self.ir.loop_headers:
                gamma = None
                for state in states:
                    changed = self.loop_entry(point, state)
                    if changed is not None:
                        gamma = changed
                if gamma is None:
                    continue
            else:
                gamma = self.merge(states)

            self.nodes[point] = gamma
            out = self.transfer(point, gamma)
            for dst in sorted(succ[point]):
                nxt = out
                if (guard := self.ir.guards.get((point, dst))) is not None:
                    test = self.condition(out, self.ir.conditions[point])
                    nxt = Gamma(out.slots.copy(), both(out.phi, test if guard[1] else z.Not(test)))
                if self.proves(nxt.phi, z.BoolVal(False), candidate=guard is None):
                    if guard is not None:
                        excluded[point, dst] = "infeasible guard"
                    continue
                if guard is not None:
                    self.kill_unborrowed(nxt)
                excluded.pop((point, dst), None)
                incoming[dst][point] = nxt
                if dst not in queued:
                    heappush(queue, int(dst[1:]))
                    queued.add(dst)

        diagnostics = tuple(sorted(self.errors.values(), key=lambda d: (int(d.point[1:]), d.detail)))
        return StateAnalysis(self.ir, self.nodes.copy(), diagnostics, excluded, self.queries)
