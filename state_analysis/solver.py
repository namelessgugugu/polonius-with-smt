"""Forward worklist, guarded joins and inductive loop headers."""
from __future__ import annotations

from collections import defaultdict
from heapq import heappop, heappush

import z3 as z

from frontend import lab_ast as a

from . import logical_tree as lt
from .logical_tree import INT, S, NO_LOANS, both, either, forall, ite, lent_by, simp, sort, watches
from .loop_hints import value_hints
from .results import StateAnalysis
from .transfer import Gamma, Transfer


class Engine(Transfer):
    """Propagate the transfer semantics to a fixed point over the function CFG."""

    def __init__(self, tree: a.Program, timeout: int):
        super().__init__(tree, timeout)
        self.all_loans = lt.loan_set(self.loans)
        self.nodes = {}
        self.loops = {}
        self.failed_invariants = set()
        self.candidates = {}

    def invariant(self, p, g, spec):
        names, obligations = {}, []
        for name, need in spec.slots:
            key = self.ir.points[p].bindings[name].key
            _, ok, caps = lt.weaken(self.data(key), self.get(g, key), need, names)
            names.update(caps)
            obligations.append(ok)
        for test in spec.conditions:
            v = lt.pure(test, names)
            obligations.append(both(v.defined, v.value))
        return both(*obligations)

    def templates(self, p, symbols, first):
        """A finite predicate vocabulary. Array elements are quantified at arbitrary in-bounds indices."""
        thresholds, guards = value_hints(self.ir, p, self.program.main, symbols)

        def predicates(data, t, ref, direct, constants):
            s = sort(data)
            present = z.Not(s.is_empty(t))
            yield present
            yield s.is_empty(t)
            for k in (0, *self.issued):
                yield z.Implies(s.is_empty(t), s.cause(t) != k)
            if data == INT:
                yield S.is_ready(t)
                yield S.is_lent(t)
                for k in direct:
                    yield z.Not(lent_by(t, k))
                    yield z.Implies(S.is_lent(t), z.IsMember(k, S.borrowers(t)))
                for c in constants:
                    for test in (S.value(t) == c, S.value(t) < c, S.value(t) <= c):
                        yield z.Implies(S.is_ready(t), test)
                        yield z.Implies(S.is_ready(t), z.Not(test))
                if ref:
                    w = watches(t)
                    roots = []
                    for k, loan in self.loans.items():
                        member = z.IsMember(k, w)
                        yield z.Not(member)
                        yield z.Implies(present, member)
                        if loan.source is not None:
                            roots.append(member)
                    yield z.Implies(present, either(*roots))
            elif isinstance(data, a.Pair):
                for ch, v in lt.children(data, t):
                    for prop in predicates(ch, v, ref, direct, constants):
                        yield z.Implies(present, prop)
            else:
                yield z.Implies(present, s.length(t) == data.length)
                for prop in predicates(INT, s.header(t), ref, direct, ()):
                    yield z.Implies(present, prop)
                h = lt.index()
                for prop in predicates(data.element, z.Select(s.elems(t), h), ref, direct, ()):
                    yield forall(h, z.Implies(both(present, lt.domain(h, s.length(t))), prop))
        candidates = [first.phi]
        for key, symbol in symbols.items():
            candidates.extend(predicates(self.data(key), symbol, isinstance(self.ir.modes[key], a.MutRef),
                                         self.direct_loans.get(key, ()), thresholds[key]))
            candidates.append(symbol == self.get(first, key))
            if key in self.seeds:
                candidates.append(symbol == self.seeds[key])
        # Include relational guard templates that refer to bindings visible at this header.
        g = Gamma(symbols, z.BoolVal(True))
        visible = self.ir.points[p].bindings
        for test in guards:
            prop, ok = self.inspect(g, test, visible)
            candidates.extend((both(ok, prop), both(ok, z.Not(prop))))
        return tuple(dict.fromkeys(simp(c) for c in candidates if not z.is_true(simp(c))))

    def loop_entry(self, p, incoming):
        if p not in self.candidates:
            syms = {k: z.FreshConst(sort(self.data(k)), f"{p}_{k}") for k in incoming.slots if k in self.ir.bindings}
            # Fresh SMT symbols range over arbitrary integers and sets. Entry and all
            # transfers use only loan IDs from this program, including at a loop header.
            domains = []
            for key, term in syms.items():
                is_ref = isinstance(self.ir.modes[key], a.MutRef)
                # Each lent leaf has one direct loan per execution, issued on this binding.
                direct = [z.SetAdd(NO_LOANS, k) for k in self.direct_loans.get(key, ())]

                def valid_leaf(t):
                    w = watches(t)
                    valid_w = z.IsSubset(w, self.all_loans) if is_ref else w == NO_LOANS
                    valid_j = either(*(S.borrowers(t) == singleton for singleton in direct))
                    return both(valid_w, z.Implies(S.is_lent(t), valid_j))
                domains.append(lt.every(self.data(key), term, valid_leaf))
            self.candidates[p] = syms, self.templates(p, syms, incoming), both(*domains)
        syms, templates, domain = self.candidates[p]
        replacements = [(v, self.get(incoming, k)) for k, v in syms.items()]
        kept = self.loops.get(p, templates)
        kept = tuple(q for q in kept if self.proves(incoming.phi, z.substitute(q, *replacements), candidate=True))
        lost_invariant = False
        spec = self.ir.loop_headers[p]
        if spec is not None and p not in self.failed_invariants:
            self.p = p
            if not self.require(incoming.copy(), self.invariant(p, incoming, spec),
                                "loop invariant fails on entry or back edge", kind="invariant"):
                self.failed_invariants.add(p)
                lost_invariant = True
        if self.loops.get(p) == kept and not lost_invariant:
            return None
        self.loops[p] = kept
        g = Gamma(syms.copy(), both(self.entry_phi, domain, *kept))
        if spec is not None and p not in self.failed_invariants:
            g.phi = both(g.phi, self.invariant(p, g, spec))
        self.kill_unborrowed(g)
        return g

    def merge(self, inputs):
        g = inputs[0]
        for other in inputs[1:]:
            choice = z.FreshBool("predecessor")
            # One shared selector retains correlations between every slot and its path facts.
            slots = {k: ite(choice, self.get(g, k), self.get(other, k))
                     for k in (g.slots.keys() | other.slots.keys()) if k in self.ir.bindings}
            g = Gamma(slots, ite(choice, g.phi, other.phi))
        return g

    def run(self) -> StateAnalysis:
        succ = defaultdict(list)
        for p, q in self.ir.edges:
            succ[p].append(q)
        queue, queued = [0], {"P0"}
        incoming = defaultdict(dict)
        incoming["P0"]["entry"] = self.entry()
        excluded = {}
        while queue:
            p = f"P{heappop(queue)}"
            queued.remove(p)
            states = list(incoming[p].values())
            if p in self.ir.loop_headers:
                g = None
                for state in states:
                    changed = self.loop_entry(p, state)
                    if changed is not None:
                        g = changed
                if g is None:
                    continue
            else:
                g = self.merge(states)
            self.nodes[p] = g
            out = self.transfer(p, g)
            for q in sorted(succ[p]):
                nxt = out
                if (guard := self.ir.guards.get((p, q))) is not None:
                    test = self.condition(out, self.ir.conditions[p])
                    nxt = Gamma(out.slots.copy(), both(out.phi, test if guard[1] else z.Not(test)))
                if self.proves(nxt.phi, z.BoolVal(False), candidate=guard is None):
                    if guard is not None:
                        excluded[p, q] = "infeasible guard"
                    continue
                if guard is not None:
                    self.kill_unborrowed(nxt)
                excluded.pop((p, q), None)
                incoming[q][p] = nxt
                if q not in queued:
                    heappush(queue, int(q[1:]))
                    queued.add(q)
        diagnostics = tuple(sorted(self.errors.values(), key=lambda d: (int(d.point[1:]), d.detail)))
        return StateAnalysis(self.ir, self.nodes, diagnostics, excluded, self)
