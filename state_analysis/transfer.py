"""Single-point Γ transfer semantics: borrow issuance, invalidation, reclamation, and contracts."""
from __future__ import annotations

from collections import defaultdict
from dataclasses import dataclass

import z3 as z

from frontend import lab_ast as a

from . import logical_tree as lt
from . import refined_ir as ir
from .contracts import possible_sources
from .logical_tree import (
    INT, NO_LOANS, S, Capture, both, carries, either, empty, ite, lent_by, simp, sort, watches,
)
from .smt_context import Gamma, Root, SmtContext

__all__ = ["Location", "Transfer"]


@dataclass
class Location:
    """Resolved projection chain inside a root binding, supporting functional reconstruction."""
    root: str
    data: a.DataType
    term: z.ExprRef
    parents: list[tuple[a.DataType, z.ExprRef, int | z.ArithRef]]

    def put(self, state: Gamma, value: z.ExprRef) -> None:
        """Rebuild enclosing pair/array terms bottom-up and write back to the root slot."""
        for data, original, step in reversed(self.parents):
            s = sort(data)
            if isinstance(data, a.Pair):
                value = s.pair(s.left(original), value) if step else s.pair(value, s.right(original))
            else:
                value = s.arr(s.length(original), s.header(original), z.Store(s.elems(original), step, value))
        state.slots[self.root] = simp(value)


class Transfer(SmtContext):
    """Interpret the ordered operations of one CFG program point over a symbolic state Γ."""

    # ------------------------------------------------------------------
    # Entry state & place navigation
    # ------------------------------------------------------------------

    def entry(self) -> Gamma:
        """Construct the initial Γ at P0 from ``main``'s parameter views and preconditions."""
        gamma = Gamma({}, z.BoolVal(True))
        for name, binding in self.ir.points["P0"].bindings.items():
            initial_w = NO_LOANS
            if isinstance(binding.mode, a.MutRef):
                initial_w = z.SetAdd(initial_w, self.loan_ids[f"I_{name}"])
            actual = lt.full(self.data(binding.key), initial_w)
            term, ok, caps = lt.weaken(self.data(binding.key), actual, binding.mode.need, self.entry_names)
            gamma.slots[binding.key] = term
            self.entry_names.update(caps)
            gamma.phi = both(gamma.phi, ok)
        self.contract(gamma, self.program.main.requires, self.entry_names, assume=True)
        self.seeds = gamma.slots.copy()
        self.entry_phi = gamma.phi
        return gamma

    def location(self, gamma: Gamma, place: a.Place) -> Location:
        """Walk field/index projections, verifying containers are non-empty and indices in bounds."""
        if isinstance(place, a.Var):
            return Location(place.name, self.data(place.name), self.get(gamma, place.name), [])
        loc = self.location(gamma, place.place)
        if isinstance(place, a.Deref):
            return loc
        data, term = loc.data, loc.term
        s = sort(data)
        self.require(
            gamma,
            z.Not(s.is_empty(term)),
            f"projection through empty {self.place_name(place.place)}",
            cause=s.cause(term),
        )
        if isinstance(place, a.Field):
            step: int | z.ArithRef = place.index
            loc.data, loc.term = lt.children(data, term)[step]
        else:
            step = self.scalar(gamma, place.index)
            gamma.phi = both(gamma.phi, lt.domain(step, s.length(term)))  # Bounds failure terminates this execution.
            loc.data, loc.term = data.element, simp(z.Select(s.elems(term), step))
        loc.parents.append((data, term, step))
        return loc

    # ------------------------------------------------------------------
    # Loan lifecycle: invalidation, reclamation, release, and W cleanup
    # ------------------------------------------------------------------

    def invalidate(self, data: a.DataType, tree: z.ExprRef, hits: dict[int, z.BoolRef]) -> z.ExprRef:
        """Mark any reference leaf whose W overlaps ``hits`` as Empty (recording blame cause)."""
        def change(leaf: z.ExprRef, _) -> z.ExprRef:
            w, result = watches(leaf), leaf
            for loan_id, hit in hits.items():
                result = ite(both(hit, z.IsMember(loan_id, w)), S.empty(loan_id), result)
            return result
        return lt.walk(data, tree, change)

    def touch(
        self,
        gamma: Gamma,
        root: str,
        data: a.DataType,
        tree: z.ExprRef,
        mask: z.ExprRef | None = None,
    ) -> dict[int, z.BoolRef]:
        """Collect direct borrowers J on accessed leaves and invalidate every matching W in Γ."""
        hits: dict[int, z.BoolRef] = {}
        for loan_id in self.direct_loans.get(root, ()):
            hit = self.contains_loan(data, tree, loan_id, lent_by, mask)
            if not z.is_false(hit):
                hits[loan_id] = hit
        if hits:
            def resolve_hit(leaf):
                w = watches(leaf)
                revoked = either(*(both(hit, z.IsMember(k, w)) for k, hit in hits.items()))
                return z.Implies(revoked, lt.resolve(leaf))

            for key, value in gamma.slots.items():
                if isinstance(self.ir.modes[key], a.MutRef):
                    # Resolve before erasing the handle. every guards empty subtrees
                    # and binds array indices, including for conditional revocations.
                    data = self.data(key)
                    gamma.phi = both(gamma.phi, lt.every(data, value, resolve_hit))
                    gamma.slots[key] = self.invalidate(data, value, hits)
        return hits

    def reclaim(self, root: str, data: a.DataType, term: z.ExprRef) -> z.ExprRef:
        """Recover the value promised at issuance, possibly still unconstrained."""
        if root not in self.direct_loans:
            return term
        return lt.walk(data, term, lambda v, _: ite(S.is_lent(v), lt.recover(v), v))

    def release(self, gamma: Gamma) -> None:
        """Restore a Lent leaf once no live reference leaf in Γ still watches its loan IDs."""
        if not self.issued:
            return
        refs = [(self.data(k), t) for k, t in gamma.slots.items() if isinstance(self.ir.modes[k], a.MutRef)]
        for key, term in gamma.slots.items():
            data = self.data(key)
            if key not in self.direct_loans or z.is_true(lt.every(data, term, lambda v: z.Not(S.is_lent(v)))):
                continue
            # Test the intersection of J and live W over the finite IDs that can occur in this binding's J.
            live: dict[int, z.BoolRef] = {}
            for loan_id in self.direct_loans[key]:
                held = either(*(self.contains_loan(typ, ref, loan_id, carries) for typ, ref in refs))
                if not z.is_false(held):
                    live[loan_id] = held

            def restore(leaf: z.ExprRef, _) -> z.ExprRef:
                if z.is_false(simp(S.is_lent(leaf))):
                    return leaf
                blocked = either(*(both(z.IsMember(k, S.borrowers(leaf)), held) for k, held in live.items()))
                return ite(both(S.is_lent(leaf), z.Not(blocked)), lt.recover(leaf), leaf)

            gamma.slots[key] = lt.walk(data, term, restore)

    def kill_unborrowed(self, gamma: Gamma) -> None:
        """Prune ordinary loan IDs from every W once Γ proves no leaf's J can contain them."""
        if not self.direct_loans:
            return
        refs = {key: (self.data(key), t) for key, t in gamma.slots.items() if isinstance(self.ir.modes[key], a.MutRef)}
        removed: dict[str, list[int]] = defaultdict(list)
        # J never moves between bindings. For L, scanning its issuing binding's entire
        # tree covers every J that can contain L, including array elements and headers. Input
        # IDs have no issuing binding here, and so can never be removed.
        for root, loans in self.direct_loans.items():
            lender = self.get(gamma, root)
            for loan_id in loans:
                present = self.contains_loan(self.data(root), lender, loan_id, lent_by)
                if not self.proves(gamma.phi, z.Not(present), candidate=True):
                    continue
                for key, (data, term) in refs.items():
                    holds = self.contains_loan(data, term, loan_id, carries)
                    if not self.proves(gamma.phi, z.Not(holds), candidate=True):
                        removed[key].append(loan_id)
        for key, loans in removed.items():
            data, term = refs[key]
            gamma.slots[key] = lt.walk(data, term, lambda v, _: lt.without_watches(v, loans))

    # ------------------------------------------------------------------
    # Primitive operations: borrow, write, call, return
    # ------------------------------------------------------------------

    def lend(self, gamma: Gamma, op: ir.Lend) -> bool:
        """Issue loan ``op.loan`` on the selected subtree of ``op.place`` into ``op.target``."""
        loc = self.location(gamma, op.place)
        names = {k: Capture(self.scalar(gamma, v), z.BoolVal(True)) for k, v in op.names.items()}
        # A selected field can supply the index for another part of the view.
        # Compute the mask symbolically, then resolve prior borrows of those
        # fields before proving availability (including bounds on that index).
        source = self.reclaim(loc.root, loc.data, loc.term)
        tree, ok, _ = lt.weaken(loc.data, source, op.need, names)
        hits = self.touch(gamma, loc.root, loc.data, loc.term, None if isinstance(op.need, a.Full) else tree)
        self.check_grant(gamma, loc.data, tree, ok,
                         f"borrow of {self.place_name(op.place)} needs unavailable permissions")
        parent_is_ref = isinstance(self.ir.modes[loc.root], a.MutRef)
        if hits and parent_is_ref:
            # A reused ID can revoke a sibling or this handle itself. Keep the same captured values
            # for a value-dependent mask, and rebuild from the surviving parent.
            loc = self.location(gamma, op.place)
            tree, _ = self.grant(
                gamma,
                loc.data,
                self.invalidate(loc.data, tree, hits),
                op.need,
                names,
                f"reborrow of {self.place_name(op.place)} lost a required loan",
            )
        loan_id = self.loan_ids[op.loan]
        direct = z.SetAdd(NO_LOANS, loan_id)

        def inherited(leaf: z.ExprRef) -> z.ExprRef:
            return watches(leaf) if parent_is_ref else NO_LOANS

        def borrow(leaf: z.ExprRef, coords) -> z.ExprRef:
            final = lt.fresh_int(coords, name="prophecy")
            child = S.ready(S.value(leaf), z.SetAdd(inherited(leaf), loan_id), final)
            return ite(S.is_ready(leaf), child, leaf)

        def suspend(parent, child):
            return S.lent(direct, inherited(parent), lt.prophecy(parent), S.prophecy(child))

        # Allocate once per leaf, not per loan ID. The two sides share exactly
        # the same prophecy even for a symbolic index or a repeated borrow site.
        borrowed = lt.walk(loc.data, tree, borrow)
        loc.put(gamma, lt.update_selected(loc.data, loc.term, borrowed, suspend))
        gamma.slots[op.target] = borrowed
        return bool(hits)

    def write(self, gamma: Gamma, op: ir.Write) -> bool:
        """Assign or initialize ``op.place`` with ``op.value``, revoking conflicting loans."""
        loc = self.location(gamma, op.place)
        src = (self.get(gamma, op.value.name) if isinstance(op.value, a.Var)
               else lt.owned(self.scalar(gamma, op.value)))
        through_ref = isinstance(self.ir.modes[loc.root], a.MutRef) and not isinstance(op.place, a.Var)
        hits: dict[int, z.BoolRef] = {}
        if not op.define and (through_ref or isinstance(self.ir.modes[loc.root], a.Own)):
            hits = self.touch(gamma, loc.root, loc.data, loc.term)
            if through_ref and hits:
                loc = self.location(gamma, op.place)
        if through_ref:
            old, _ = self.grant(
                gamma,
                loc.data,
                self.reclaim(loc.root, loc.data, loc.term),
                a.Full(),
                {},
                f"write through unavailable {self.place_name(op.place)}",
            )
            self.grant(gamma, loc.data, src, a.Full(), {}, "write through a reference needs a complete replacement")
            src = lt.update_selected(loc.data, old, src,
                                     lambda v, new: S.ready(S.value(new), watches(v), S.prophecy(v)))
        loc.put(gamma, src)
        if isinstance(op.value, a.Var):
            gamma.slots.pop(op.value.name, None)
        return bool(hits)

    def opaque_source(
        self,
        gamma: Gamma,
        sig: a.Signature,
        actuals: list[z.ExprRef],
        names: dict[str, Capture],
    ) -> z.ExprRef:
        """Nondeterministically select one compatible delivered input subobject as extern return reference."""
        result = sig.result
        assert isinstance(result, a.MutRef)
        data = result.data
        result_term = empty(data)
        alternatives: list[tuple[z.ExprRef, z.BoolRef]] = []
        possible: list[z.BoolRef] = []
        for param, actual in zip(sig.params, actuals):
            mode = param.mode
            if not isinstance(mode, a.MutRef) or mode.lifetime != result.lifetime:
                continue
            for steps in possible_sources(mode, result):
                typ, term, ok = mode.data, actual, z.BoolVal(True)
                binders: list[z.ArithRef] = []
                for step in steps:
                    s = sort(typ)
                    ok = both(ok, z.Not(s.is_empty(term)))
                    if step is None:
                        h = lt.index()
                        binders.append(h)
                        ok = both(ok, lt.domain(h, s.length(term)))
                        typ, term = typ.element, z.Select(s.elems(term), h)
                    else:
                        typ, term = lt.children(typ, term)[step]
                # The callee may change a value which controls the *result's* own Node demand.
                # Pick post-call values before selecting that view; keep the pre-call snapshots in names.
                # Only the returned subobject carries its obligation back. The
                # extern may mutate any delivered cell, so its current value is fresh.
                post = lt.walk(data, term, lambda v, cs: ite(
                    S.is_ready(v), S.ready(lt.fresh_int(cs, binders), watches(v), S.prophecy(v)), v))
                view, valid, _ = lt.weaken(data, post, result.need, names)
                valid = both(ok, valid)
                alternatives.append((view, valid))
                possible.append(simp(z.Exists(binders, valid)) if binders else valid)
        self.require(gamma, either(*possible), "no delivered input can supply the declared reference result", kind="contract")
        # One nondeterministic subobject supplies the *entire* result, including every W.
        choice = z.FreshInt("return_source")
        options: list[z.BoolRef] = []
        for i, (term, ok) in enumerate(alternatives):
            options.append(both(choice == i, ok))
            result_term = ite(choice == i, term, result_term)
        gamma.phi = both(gamma.phi, either(*options))
        return result_term

    def apply(self, gamma: Gamma, op: ir.Apply) -> None:
        """Check extern argument demands & preconditions, produce return slot, and assume postconditions."""
        names: dict[str, Capture] = {}
        actuals: list[z.ExprRef] = []
        for key, param in zip(op.args, op.sig.params):
            term, caps = self.grant(
                gamma,
                self.data(key),
                self.get(gamma, key),
                param.mode.need,
                names,
                f"{op.name}: argument {param.name} cannot supply its demand",
            )
            names.update(caps)
            actuals.append(term)
            # This is a handoff, not a local drop. Unreturned final values
            # remain unconstrained rather than equalling pre-call snapshots.
            gamma.slots.pop(key, None)
        self.contract(gamma, op.sig.requires, names)
        if op.target is not None:
            data = self.data(op.target)
            raw = (self.opaque_source(gamma, op.sig, actuals, names)
                   if isinstance(op.sig.result, a.MutRef) else lt.full(data))
            term, ok, caps = lt.weaken(data, raw, op.sig.result.need, names)
            gamma.phi = both(gamma.phi, ok)
            gamma.slots[op.target] = term
            names.update(caps)
        self.contract(gamma, op.sig.ensures, names, assume=True)

    def finish(self, gamma: Gamma, op: ir.Finish) -> None:
        """Verify ``main``'s return value demand, returned reference lifetime origins, and postconditions."""
        names = self.entry_names.copy()
        if op.value is not None:
            mode = op.sig.result
            assert mode is not None
            data = mode.data
            raw = (self.get(gamma, op.value.name) if isinstance(op.value, a.Var)
                   else lt.owned(self.scalar(gamma, op.value)))
            term, caps = self.grant(gamma, data, raw, mode.need, names, "return value cannot supply its demand")
            names.update(caps)
            if isinstance(mode, a.MutRef):
                def allowed(leaf: z.ExprRef) -> z.BoolRef:
                    w = watches(leaf)
                    good, bad = [], []
                    for loan_id, loan in self.loans.items():
                        if loan.source is not None:
                            (good if loan.source == Root("input", mode.lifetime) else bad).append(z.IsMember(loan_id, w))
                    return both(either(*good), z.Not(either(*bad)))
                self.require(gamma, lt.every(data, term, allowed), "returned reference may outlive its storage", kind="lifetime")
        self.contract(gamma, op.sig.ensures, names, boundary="postcondition")

    # ------------------------------------------------------------------
    # Single-point dispatcher
    # ------------------------------------------------------------------

    def transfer(self, point: str, state: Gamma) -> Gamma:
        """Execute all ordered operations at CFG ``point`` and normalize released/dead loans."""
        self.p = point
        gamma = state.copy()
        may_release = False
        for op in self.ir.operations.get(point, ()):
            if isinstance(op, ir.Read):
                loc = self.location(gamma, op.place)
                is_ref = isinstance(self.ir.modes[loc.root], a.MutRef)
                if op.length:
                    s = sort(loc.data)
                    self.require(gamma, z.Not(s.is_empty(loc.term)), "length of an empty array", cause=s.cause(loc.term))
                    hits = self.touch(gamma, loc.root, INT, s.header(loc.term))
                    if is_ref:
                        if hits:
                            loc = self.location(gamma, op.place)
                        header = s.header(loc.term)
                        self.require(
                            gamma,
                            z.Not(S.is_empty(header)),
                            "reading length requires the reference's array header",
                            cause=S.cause(header),
                        )
                    value = s.length(loc.term)
                else:
                    hits = self.touch(gamma, loc.root, INT, loc.term)
                    if hits and is_ref:
                        loc = self.location(gamma, op.place)
                    reclaimed = self.reclaim(loc.root, INT, loc.term)
                    self.require(
                        gamma,
                        S.is_ready(reclaimed),
                        f"read of unavailable {self.place_name(op.place)}",
                        cause=S.cause(reclaimed),
                    )
                    loc.put(gamma, reclaimed)
                    value = S.value(reclaimed)
                may_release |= bool(hits)
                gamma.slots[op.target] = lt.owned(simp(value))
            elif isinstance(op, ir.Take):
                data, term = self.data(op.source), self.get(gamma, op.source)
                may_release |= bool(self.touch(gamma, op.source, data, term))
                term = self.get(gamma, op.source)
                self.require(
                    gamma,
                    z.Not(sort(data).is_empty(term)),
                    f"move of empty {self.ir.bindings[op.source].name}",
                    cause=sort(data).cause(term),
                )
                gamma.slots[op.target] = self.reclaim(op.source, data, term)
                gamma.slots[op.source] = empty(data)
            elif isinstance(op, ir.Lend):
                may_release |= self.lend(gamma, op)
            elif isinstance(op, ir.Write):
                may_release |= self.write(gamma, op)
            elif isinstance(op, ir.Apply):
                self.apply(gamma, op)
                may_release |= any(isinstance(v.mode, a.MutRef) for v in op.sig.params)
            elif isinstance(op, ir.Finish):
                self.finish(gamma, op)
            elif isinstance(op, ir.DropSlots):
                for key in op.slots:
                    if isinstance(self.ir.modes[key], a.MutRef):
                        gamma.phi = both(gamma.phi, lt.every(self.data(key), self.get(gamma, key), lt.resolve))
                        may_release = True
                    else:
                        may_release |= bool(self.touch(gamma, key, self.data(key), self.get(gamma, key)))
                    gamma.slots.pop(key, None)
            else:
                raise AssertionError(op)
        if may_release:
            self.release(gamma)
        if may_release or not gamma.phi.eq(state.phi):
            self.kill_unborrowed(gamma)
        return gamma
