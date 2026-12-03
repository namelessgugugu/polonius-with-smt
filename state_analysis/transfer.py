"""Single-point Γ transfer, loan invalidation and contract checks."""
from __future__ import annotations

from collections import defaultdict
from dataclasses import dataclass
from functools import cache

import z3 as z

from frontend import lab_ast as a
from frontend.control_flow import Diagnostic

from . import logical_tree as lt
from . import refined_ir as ir
from .contracts import canonical, demand, possible_sources
from .logical_tree import (
    INT, S, NO_LOANS, Capture, both, carries, either, empty, forall, ite, lent_by, simp, sort, watches,
)


@dataclass
class Gamma:
    slots: dict[str, z.ExprRef]
    phi: z.BoolRef

    def copy(self):
        return Gamma(self.slots.copy(), self.phi)


@dataclass(frozen=True)
class Root:
    kind: str
    name: str


@dataclass(frozen=True)
class LoanInfo:
    """Static classification used to check the lifetime of a returned loan."""
    name: str
    source: Root | None


@dataclass
class Location:
    root: str
    data: a.DataType
    term: z.ExprRef
    parents: list

    def put(self, state, value):
        for data, original, step in reversed(self.parents):
            s = sort(data)
            if isinstance(data, a.Pair):
                value = s.pair(s.left(original), value) if step else s.pair(value, s.right(original))
            else:
                value = s.arr(s.length(original), s.header(original), z.Store(s.elems(original), step, value))
        state.slots[self.root] = simp(value)


class Transfer:
    """Interpret the ordered operations of one program point over a symbolic state."""

    def __init__(self, tree, timeout):
        self.ir = ir.lower(tree)
        self.program = tree
        self.solver = z.Solver()
        self.solver.set(timeout=timeout)
        self.inference_solver = z.Solver()
        self.inference_solver.set(timeout=min(timeout, 100) if timeout > 0 else 100)
        self.cache = {}
        # Immutable slot terms recur across CFG edges; reuse their quantified membership queries.
        self.contains_loan = cache(lt.contains_loan)
        self.unknown = set()
        self.loans = {}
        self.seeds = {}
        self.entry_names = {}
        self.errors = {}
        self.p = "P0"
        self.direct_loans = defaultdict(list)
        for binding in self.ir.points["P0"].bindings.values():
            if isinstance(binding.mode, a.MutRef):
                self.loans[len(self.loans) + 1] = LoanInfo("I_" + binding.name, Root("input", binding.mode.lifetime))
        for name, loan in self.ir.loans.items():
            root = loan.path.root
            source = Root("local", root) if isinstance(self.ir.modes[root], a.Own) else None
            k = len(self.loans) + 1
            self.loans[k] = LoanInfo(name, source)
            self.direct_loans[root].append(k)
        self.loan_ids = {info.name: k for k, info in self.loans.items()}
        self.issued = tuple(self.loan_ids[name] for name in self.ir.loans)

    def data(self, key):
        return canonical(self.ir.modes[key].data)

    def place_name(self, expr):
        if isinstance(expr, a.Var):
            binding = self.ir.bindings.get(expr.name)
            return binding.name if binding else expr.name
        if isinstance(expr, a.Deref):
            return f"(*{self.place_name(expr.place)})"
        if isinstance(expr, a.Field):
            return f"{self.place_name(expr.place)}.{expr.index}"
        idx = expr.index if type(expr.index) is int else "…"
        return f"{self.place_name(expr.place)}[{idx}]"

    def get(self, g, key):
        return g.slots[key] if key in g.slots else empty(self.data(key))

    def proves(self, phi, assertion, *, candidate=False):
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

    def require(self, g, assertion, detail, *, kind="move", cause=None):
        if self.proves(g.phi, assertion):
            return True
        loan = None
        if cause is not None:
            for k in self.issued:
                if not self.proves(both(g.phi, z.Not(assertion)), cause != k):
                    loan, kind = self.loans[k].name, "borrow"
                    break
        point = self.ir.points[self.p]
        msg = Diagnostic(kind, self.p, point.site, point.phase, detail, loan)
        self.errors[(self.p, detail)] = msg
        # Continue checking the executions on which this operation succeeded.
        g.phi = both(g.phi, assertion)
        return False

    def condition(self, g, test):
        return lt.pure(test, {name: Capture(S.value(t), S.is_ready(t)) for name, t in g.slots.items()
                              if self.data(name) == INT}).value

    def scalar(self, g, expr):
        if type(expr) is int:
            return z.IntVal(expr)
        if isinstance(expr, a.Var):
            t = self.get(g, expr.name)
            self.require(g, S.is_ready(t), "integer operand is unavailable", cause=S.cause(t))
            return simp(S.value(t))
        l, r = self.scalar(g, expr.left), self.scalar(g, expr.right)
        return simp(l + r if isinstance(expr, a.Add) else l - r)

    def location(self, g, place):
        if isinstance(place, a.Var):
            return Location(place.name, self.data(place.name), self.get(g, place.name), [])
        loc = self.location(g, place.place)
        if isinstance(place, a.Deref):
            return loc
        data, t = loc.data, loc.term
        s = sort(data)
        self.require(g, z.Not(s.is_empty(t)), f"projection through empty {self.place_name(place.place)}", cause=s.cause(t))
        if isinstance(place, a.Field):
            step = place.index
            loc.data, loc.term = lt.children(data, t)[step]
        else:
            step = self.scalar(g, place.index)
            g.phi = both(g.phi, lt.domain(step, s.length(t)))  # Bounds failure terminates this execution.
            loc.data, loc.term = data.element, simp(z.Select(s.elems(t), step))
        loc.parents.append((data, t, step))
        return loc

    def invalidate(self, data, tree, hits):
        def change(leaf, _):
            w, result = watches(leaf), leaf
            for k, hit in hits.items():
                result = ite(both(hit, z.IsMember(k, w)), S.empty(k), result)
            return result
        return lt.walk(data, tree, change)

    def touch(self, g, root, data, tree, mask=None):
        """Read J from the accessed leaves before changing any slot. Revoke matching W everywhere."""
        hits = {}
        for k in self.direct_loans.get(root, ()):
            hit = self.contains_loan(data, tree, k, lent_by, mask)
            if not z.is_false(hit):
                hits[k] = hit
        if hits:
            for key, value in g.slots.items():
                if isinstance(self.ir.modes[key], a.MutRef):
                    g.slots[key] = self.invalidate(self.data(key), value, hits)
        return hits

    def reclaim(self, root, data, t):
        if root not in self.direct_loans:
            return t
        return lt.walk(data, t, lambda v, cs: ite(S.is_lent(v), S.ready(lt.fresh_int(cs), S.saved(v)), v))

    def release(self, g):
        """An entire static loan is released when no live reference leaf carries its ID."""
        if not self.issued:
            return
        refs = [(self.data(k), t) for k, t in g.slots.items() if isinstance(self.ir.modes[k], a.MutRef)]
        for key, t in g.slots.items():
            data = self.data(key)
            if key not in self.direct_loans or z.is_true(lt.every(data, t, lambda v: z.Not(S.is_lent(v)))):
                continue
            # Test the intersection of J and live W over the finite IDs that can occur in this binding's J.
            live = {}
            for k in self.direct_loans[key]:
                held = either(*(self.contains_loan(typ, ref, k, carries) for typ, ref in refs))
                if not z.is_false(held):
                    live[k] = held

            def restore(v, coords):
                if z.is_false(simp(S.is_lent(v))):
                    return v
                blocked = either(*(both(z.IsMember(k, S.borrowers(v)), held) for k, held in live.items()))
                recovered = S.ready(lt.fresh_int(coords), S.saved(v))
                return ite(both(S.is_lent(v), z.Not(blocked)), recovered, v)

            g.slots[key] = lt.walk(data, t, restore)

    def kill_unborrowed(self, g):
        """An ordinary ID with no possible J anywhere can be forgotten by every holder."""
        if not self.direct_loans:
            return
        refs = {key: (self.data(key), t) for key, t in g.slots.items() if isinstance(self.ir.modes[key], a.MutRef)}
        removed = defaultdict(list)
        # J never moves between bindings. For L, scanning its issuing binding's entire
        # tree covers every J that can contain L, including array elements and headers. Input
        # IDs have no issuing binding here, and so can never be removed.
        for root, loans in self.direct_loans.items():
            lender = self.get(g, root)
            for k in loans:
                present = self.contains_loan(self.data(root), lender, k, lent_by)
                if not self.proves(g.phi, z.Not(present), candidate=True):
                    continue
                for key, (data, t) in refs.items():
                    holds = self.contains_loan(data, t, k, carries)
                    if not self.proves(g.phi, z.Not(holds), candidate=True):
                        removed[key].append(k)
        for key, loans in removed.items():
            data, t = refs[key]
            g.slots[key] = lt.walk(data, t, lambda v, _: lt.without_watches(v, loans))

    def entry(self):
        g = Gamma({}, z.BoolVal(True))
        for name, b in self.ir.points["P0"].bindings.items():
            w = NO_LOANS
            if isinstance(b.mode, a.MutRef):
                w = z.SetAdd(w, self.loan_ids["I_" + name])
            actual = lt.full(self.data(b.key), w)
            t, ok, caps = lt.weaken(self.data(b.key), actual, demand(b.mode), self.entry_names)
            g.slots[b.key] = t
            self.entry_names.update(caps)
            g.phi = both(g.phi, ok)
        self.contract(g, self.program.main.requires, self.entry_names, assume=True)
        self.seeds = g.slots.copy()
        self.entry_phi = g.phi
        return g

    def inspect(self, g, expr, bindings):
        """Pure observation for predicates. Selector results require their constructor guards."""
        if type(expr) is int:
            return INT, S.ready(expr, NO_LOANS), z.BoolVal(True)
        if isinstance(expr, a.Var):
            key = bindings[expr.name].key
            return self.data(key), self.get(g, key), z.BoolVal(True)
        if isinstance(expr, a.Deref):
            return self.inspect(g, expr.place, bindings)
        if isinstance(expr, (a.Field, a.Index, a.Len)):
            data, t, ok = self.inspect(g, expr.place, bindings)
            s = sort(data)
            ok = both(ok, z.Not(s.is_empty(t)))
            if isinstance(expr, a.Len):
                base = expr.place
                while not isinstance(base, a.Var):
                    base = base.place
                if isinstance(bindings[base.name].mode, a.MutRef):
                    ok = both(ok, z.Not(S.is_empty(s.header(t))))
                return INT, S.ready(s.length(t), NO_LOANS), ok
            if isinstance(expr, a.Field):
                typ, v = lt.children(data, t)[expr.index]
                return typ, v, ok
            _, k, valid = self.inspect(g, expr.index, bindings)
            h = S.value(k)
            return data.element, z.Select(s.elems(t), h), both(ok, valid, S.is_ready(k), lt.domain(h, s.length(t)))
        _, l, lv = self.inspect(g, expr.left, bindings)
        _, r, rv = self.inspect(g, expr.right, bindings)
        names = {"l": Capture(S.value(l), both(lv, S.is_ready(l))), "r": Capture(S.value(r), both(rv, S.is_ready(r)))}
        op = (a.Compare(expr.op, a.Var("l"), a.Var("r")) if isinstance(expr, a.Compare)
              else type(expr)(a.Var("l"), a.Var("r")))
        v = lt.pure(op, names)
        if isinstance(expr, a.Compare):
            return v.value, v.defined
        return INT, S.ready(v.value, NO_LOANS), v.defined

    def contract(self, g, conditions, names, *, assume=False, boundary="precondition"):
        for test in conditions:
            v = lt.pure(test, names)
            prop = both(v.defined, v.value)
            if assume:
                g.phi = both(g.phi, prop)
            else:
                self.require(g, prop, f"cannot prove {boundary}: {test}", kind="contract")

    def grant(self, g, data, t, need, names, detail):
        tree, ok, caps = lt.weaken(data, t, need, names)
        if self.proves(g.phi, ok):
            return tree, caps
        # A lost reference leaf retains its invalidating loan as diagnostic evidence.
        cause = ite(sort(data).is_empty(t), sort(data).cause(t), z.IntVal(0))
        if data != INT:
            for k in self.issued:
                if not self.proves(g.phi, self.no_blame(data, t, k)):
                    cause = z.IntVal(k)
                    break
            else:
                cause = z.IntVal(0)
        self.require(g, ok, detail, cause=cause)
        return tree, caps

    def no_blame(self, data, t, k):
        s = sort(data)
        if isinstance(data, a.IntType):
            return z.Not(both(s.is_empty(t), s.cause(t) == k))
        if isinstance(data, a.Pair):
            inner = both(*(self.no_blame(ch, v, k) for ch, v in lt.children(data, t)))
        else:
            h = lt.index()
            inner = both(self.no_blame(INT, s.header(t), k), forall(h, z.Implies(lt.domain(h, s.length(t)),
                         self.no_blame(data.element, z.Select(s.elems(t), h), k))))
        return ite(s.is_empty(t), s.cause(t) != k, inner)

    def lend(self, g, op):
        loc = self.location(g, op.place)
        names = {k: Capture(self.scalar(g, v), z.BoolVal(True)) for k, v in op.names.items()}
        tree, _ = self.grant(g, loc.data, self.reclaim(loc.root, loc.data, loc.term), op.need, names,
                             f"borrow of {self.place_name(op.place)} needs unavailable permissions")
        hits = self.touch(g, loc.root, loc.data, loc.term, None if isinstance(op.need, a.Full) else tree)
        parent_is_ref = isinstance(self.ir.modes[loc.root], a.MutRef)
        if hits and parent_is_ref:
            # A reused ID can revoke a sibling or this handle itself. Keep the same captured values
            # for a value-dependent mask, and rebuild from the surviving parent.
            loc = self.location(g, op.place)
            tree, _ = self.grant(g, loc.data, self.invalidate(loc.data, tree, hits), op.need, names,
                                 f"reborrow of {self.place_name(op.place)} lost a required loan")
        k = self.loan_ids[op.loan]
        direct = z.SetAdd(NO_LOANS, k)

        def inherited(t):
            return watches(t) if parent_is_ref else NO_LOANS

        def add(t, _):
            return ite(S.is_ready(t), S.ready(S.value(t), z.SetAdd(inherited(t), k)), t)

        loc.put(g, lt.update_selected(loc.data, loc.term, tree, lambda v, _: S.lent(direct, inherited(v))))
        g.slots[op.target] = lt.walk(loc.data, tree, add)
        return bool(hits)

    def write(self, g, op):
        loc = self.location(g, op.place)
        src = self.get(g, op.value.name) if isinstance(op.value, a.Var) else S.ready(self.scalar(g, op.value), NO_LOANS)
        through = isinstance(self.ir.modes[loc.root], a.MutRef) and not isinstance(op.place, a.Var)
        hits = {}
        if not op.define and (through or isinstance(self.ir.modes[loc.root], a.Own)):
            hits = self.touch(g, loc.root, loc.data, loc.term)
            if through and hits:
                loc = self.location(g, op.place)
        if through:
            old, _ = self.grant(g, loc.data, self.reclaim(loc.root, loc.data, loc.term), a.Full(), {},
                                f"write through unavailable {self.place_name(op.place)}")
            self.grant(g, loc.data, src, a.Full(), {}, "write through a reference needs a complete replacement")
            src = lt.update_selected(loc.data, old, src, lambda v, new: S.ready(S.value(new), watches(v)))
        loc.put(g, src)
        if isinstance(op.value, a.Var):
            g.slots.pop(op.value.name, None)
        return bool(hits)

    def opaque_source(self, g, sig, actuals, names):
        result = sig.result
        data = canonical(result.data)
        result_term = empty(data)
        alternatives = []
        possible = []
        for param, actual in zip(sig.params, actuals):
            mode = param.mode
            if not isinstance(mode, a.MutRef) or mode.lifetime != result.lifetime:
                continue
            for steps in possible_sources(mode, result):
                typ, t, ok = canonical(mode.data), actual, z.BoolVal(True)
                binders = []
                for step in steps:
                    s = sort(typ)
                    ok = both(ok, z.Not(s.is_empty(t)))
                    if step is None:
                        h = lt.index()
                        binders.append(h)
                        ok = both(ok, lt.domain(h, s.length(t)))
                        typ, t = typ.element, z.Select(s.elems(t), h)
                    else:
                        typ, t = lt.children(typ, t)[step]
                # The callee may change a value which controls the *result's* own Node demand.
                # Pick post-call values before selecting that view; keep the pre-call snapshots in names.
                post = lt.walk(data, t, lambda v, cs: ite(S.is_ready(v), S.ready(lt.fresh_int(cs, binders), watches(v)), v))
                view, valid, _ = lt.weaken(data, post, demand(result), names)
                valid = both(ok, valid)
                alternatives.append((view, valid))
                possible.append(simp(z.Exists(binders, valid)) if binders else valid)
        self.require(g, either(*possible), "no delivered input can supply the declared reference result", kind="contract")
        # One nondeterministic subobject supplies the *entire* result, including every W.
        choice = z.FreshInt("return_source")
        options = []
        for i, (t, ok) in enumerate(alternatives):
            options.append(both(choice == i, ok))
            result_term = ite(choice == i, t, result_term)
        g.phi = both(g.phi, either(*options))
        return result_term

    def apply(self, g, op):
        names, actuals = {}, []
        for key, param in zip(op.args, op.sig.params):
            t, caps = self.grant(g, self.data(key), self.get(g, key), demand(param.mode), names,
                                 f"{op.name}: argument {param.name} cannot supply its demand")
            names.update(caps)
            actuals.append(t)
            g.slots.pop(key, None)
        self.contract(g, op.sig.requires, names)
        if op.target is not None:
            data = self.data(op.target)
            raw = self.opaque_source(g, op.sig, actuals, names) if isinstance(op.sig.result, a.MutRef) else lt.full(data)
            t, ok, caps = lt.weaken(data, raw, demand(op.sig.result), names)
            g.phi = both(g.phi, ok)
            g.slots[op.target] = t
            names.update(caps)
        self.contract(g, op.sig.ensures, names, assume=True)

    def finish(self, g, op):
        names = self.entry_names.copy()
        if op.value is not None:
            mode = op.sig.result
            data = canonical(mode.data)
            raw = self.get(g, op.value.name) if isinstance(op.value, a.Var) else S.ready(self.scalar(g, op.value), NO_LOANS)
            t, caps = self.grant(g, data, raw, demand(mode), names, "return value cannot supply its demand")
            names.update(caps)
            if isinstance(mode, a.MutRef):
                def allowed(v):
                    w = watches(v)
                    good, bad = [], []
                    for k, loan in self.loans.items():
                        if loan.source is not None:
                            (good if loan.source == Root("input", mode.lifetime) else bad).append(z.IsMember(k, w))
                    return both(either(*good), z.Not(either(*bad)))
                self.require(g, lt.every(data, t, allowed), "returned reference may outlive its storage", kind="lifetime")
        self.contract(g, op.sig.ensures, names, boundary="postcondition")

    def transfer(self, p, state):
        self.p = p
        g = state.copy()
        may_release = False
        for op in self.ir.operations.get(p, ()):
            if isinstance(op, ir.Read):
                loc = self.location(g, op.place)
                ref = isinstance(self.ir.modes[loc.root], a.MutRef)
                if op.length:
                    s = sort(loc.data)
                    self.require(g, z.Not(s.is_empty(loc.term)), "length of an empty array", cause=s.cause(loc.term))
                    hits = self.touch(g, loc.root, INT, s.header(loc.term))
                    if ref:
                        if hits:
                            loc = self.location(g, op.place)
                        header = s.header(loc.term)
                        self.require(g, z.Not(S.is_empty(header)), "reading length requires the reference's array header",
                                     cause=S.cause(header))
                    value = s.length(loc.term)
                else:
                    hits = self.touch(g, loc.root, INT, loc.term)
                    if hits and ref:
                        loc = self.location(g, op.place)
                    t = self.reclaim(loc.root, INT, loc.term)
                    self.require(g, S.is_ready(t), f"read of unavailable {self.place_name(op.place)}", cause=S.cause(t))
                    loc.put(g, t)
                    value = S.value(t)
                may_release |= bool(hits)
                g.slots[op.target] = S.ready(simp(value), NO_LOANS)
            elif isinstance(op, ir.Take):
                data, t = self.data(op.source), self.get(g, op.source)
                may_release |= bool(self.touch(g, op.source, data, t))
                t = self.get(g, op.source)
                self.require(g, z.Not(sort(data).is_empty(t)), f"move of empty {self.ir.bindings[op.source].name}",
                             cause=sort(data).cause(t))
                g.slots[op.target] = self.reclaim(op.source, data, t)
                g.slots[op.source] = empty(data)
            elif isinstance(op, ir.Lend):
                may_release |= self.lend(g, op)
            elif isinstance(op, ir.Write):
                may_release |= self.write(g, op)
            elif isinstance(op, ir.Apply):
                self.apply(g, op)
                may_release |= any(isinstance(v.mode, a.MutRef) for v in op.sig.params)
            elif isinstance(op, ir.Finish):
                self.finish(g, op)
            elif isinstance(op, ir.DropSlots):
                for key in op.slots:
                    if isinstance(self.ir.modes[key], a.MutRef):
                        may_release = True
                    else:
                        may_release |= bool(self.touch(g, key, self.data(key), self.get(g, key)))
                    g.slots.pop(key, None)
            else:
                raise AssertionError(op)
        if may_release:
            self.release(g)
        if may_release or not g.phi.eq(state.phi):
            self.kill_unborrowed(g)
        return g
