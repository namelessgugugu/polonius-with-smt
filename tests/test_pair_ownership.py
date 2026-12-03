import unittest
from dataclasses import replace
from itertools import product

from baseline import ProgramError, analyze as naive
from demo import pair_split, partial_reborrow, return_left
from frontend.lab_ast import (
    Array, Assign, Borrow, Call, Compare, Deref, Empty, Extern, Field, Full, If, Index,
    IntType, Let, MutRef, Own, Pair, PairNode, Param, Program, Ready, Reborrow, Signature, Var, While,
)
from state_analysis import Root, analyze


INT = IntType()
PAIR = Pair(INT, INT)
LEFT, RIGHT = PairNode(Ready(), Empty()), PairNode(Empty(), Ready())
p, q, r, s, flag = map(Var, ("p", "q", "r", "s", "flag"))
left, right = Field(p, 0), Field(p, 1)
rl, rr = Field(Deref(r), 0), Field(Deref(r), 1)
SETUP = (Let("p", Var("input"), True),)
INPUT = (Param("input", Own(PAIR)), Param("flag", Own(INT)))


def external(name, *modes, result=None):
    lifetimes = tuple(dict.fromkeys(m.lifetime for m in modes if isinstance(m, MutRef)))
    return Extern(name, Signature(lifetimes, tuple(Param(f"x{i}", m) for i, m in enumerate(modes)), result))


def program(*body, externs=(), params=INPUT):
    return Program(externs, Signature((), params, None), body)


class PairOwnershipTests(unittest.TestCase):
    def check(self, tree, accepts, *, kind=None, site=None):
        result = analyze(tree)
        self.assertEqual(result.accepted, accepts, result.diagnostics)
        if kind or site:
            self.assertTrue(any((kind is None or d.kind == kind) and (site is None or d.site == site)
                                for d in result.diagnostics), result.diagnostics)
        return result

    def test_explicit_full_is_the_default_in_both_checkers(self):
        shape = Pair(PAIR, Array(INT, 4))
        for mode in (Own(shape), MutRef("a", shape)):
            explicit = replace(mode, need=Full())
            self.assertEqual(mode, explicit)
            sig = Signature(("a",), (Param("p", explicit),), mode)
            tree = Program((), sig, (), p)
            for check in (naive, analyze):
                with self.subTest(mode=mode, checker=check.__module__):
                    self.assertTrue(check(tree).accepted)

    def test_direct_call_moves_unrequested_siblings_and_revokes_their_borrows(self):
        self.check(pair_split(), False, kind="borrow", site="body[3]")
        f = external("f", Own(PAIR, need=RIGHT))
        tree = program(*SETUP, Call("f", (p,)), Assign(left, 2), externs=(f,))
        self.check(tree, False, kind="move", site="body[2]")

    def test_repeated_actual_is_moved_even_for_disjoint_and_zero_demands(self):
        shape = Pair(PAIR, INT)
        views = [PairNode(first, last) for first, last in product((Empty(), LEFT, RIGHT, Full()), (Empty(), Ready()))
                 if (first, last) != (Empty(), Empty())]
        for mode in (Own(shape), MutRef("a", shape)):
            binders = ("a",) if isinstance(mode, MutRef) else ()
            for one, two in product(views, repeat=2):
                f = external("f", replace(mode, need=one), replace(mode, need=two))
                tree = Program((f,), Signature(binders, (Param("p", mode),), None), (Call("f", (p, p)),))
                with self.subTest(one=one, two=two, mode=mode):
                    self.assertEqual(analyze(tree).diagnostics[0].phase, "arg[1]")
        f = external("f", Own(PAIR, need=Empty()), Own(PAIR, need=Empty()))
        self.assertEqual(analyze(program(*SETUP, Call("f", (p, p)), externs=(f,))).diagnostics[0].phase, "arg[1]")

    def test_return_weakening_and_owned_refill_without_a_ceiling(self):
        make = external("make", result=Own(PAIR, need=LEFT))
        init = Let("p", Call("make", ()), True)
        for body, mode, ok in (((init,), Own(PAIR), False), ((init,), Own(PAIR, need=LEFT), True),
                               ((init, Assign(right, 8)), Own(PAIR), True)):
            self.check(Program((make,), Signature((), (), mode), body, p), ok)
        self.check(program(init, If(Compare("==", right, 8), ()), externs=(make,)), False)
        self.check(program(init, Let("q", Borrow(right)), externs=(make,)), False)

    def test_whole_block_refill_for_pairs_and_array_children(self):
        for missing in (PAIR, Array(INT, 2)):
            shape = Pair(missing, INT)
            params = (Param("input", Own(shape, need=PairNode(Empty(), Ready()))), Param("new", Own(missing)))
            target = Field(left, 0) if missing == PAIR else Index(left, 0)
            self.check(program(*SETUP, Assign(target, 3), params=params), False, kind="move")
            self.check(program(*SETUP, Assign(left, Var("new")), Assign(target, 3), params=params), True)
            self.check(program(*SETUP, Let("q", p), Assign(left, Var("new")), params=params), False)
        shape = Pair(PAIR, INT)
        present = PairNode(PairNode(Empty(), Empty()), Ready())
        self.check(program(*SETUP, Assign(Field(left, 0), 3), Assign(Field(left, 1), 7),
                           params=(Param("input", Own(shape, need=present)),)), True)

    def test_join_and_loop_require_a_present_container(self):
        take = external("take", Own(PAIR, need=RIGHT))
        take_p = Call("take", (p,))
        test = Compare("==", flag, 0)
        reset = Assign(p, Call("fresh", ()))
        ext = (take, external("fresh", result=Own(PAIR)))
        self.check(program(*SETUP, If(test, (take_p,)), Assign(right, 7), externs=ext), False)
        self.check(program(*SETUP, If(test, (take_p,)), reset, Assign(right, 7), externs=ext), True)
        self.check(program(*SETUP, While(test, (take_p,)), externs=ext), False)
        self.check(program(*SETUP, While(test, (take_p, reset)), take_p, externs=ext), True)

    def test_partial_reference_cannot_gain_missing_authority(self):
        view = MutRef("a", PAIR, need=LEFT)
        sig = Signature(("a",), (Param("r", view), Param("new", Own(PAIR))), None)
        for target, rhs, ok in ((rl, 7, True), (rr, 7, False), (Deref(r), Var("new"), False)):
            self.check(Program((), sig, (Assign(target, rhs),)), ok)
        self.check(Program((), sig, (Let("s", Borrow(Deref(r))),)), False)
        self.check(Program((), sig, (Let("s", Reborrow(Deref(r), LEFT)),)), True)

    def test_failed_demand_blames_only_a_requested_field(self):
        body = (*SETUP, Let("r", Reborrow(p, LEFT)), Assign(left, 5), Call("take", (r,)))
        for need, kind, loan in ((RIGHT, "move", None), (LEFT, "borrow", "L0")):
            with self.subTest(need=need):
                take = external("take", MutRef("a", PAIR, need=need))
                result = analyze(program(*body, externs=(take,)))
                self.assertEqual([(d.phase, d.kind, d.loan) for d in result.diagnostics], [("call", kind, loan)])

    def test_partial_reborrow_keeps_disjoint_permissions_and_refinements(self):
        self.check(partial_reborrow(), True)
        take = external("take", MutRef("a", PAIR, need=LEFT))
        base = (*SETUP, Let("r", Borrow(p)))
        self.check(program(*base, Call("take", (r,)), Assign(rr, 4), externs=(take,)), False, kind="move")
        child = Let("q", Reborrow(Deref(r), LEFT))
        self.check(program(*base, child, Assign(rr, 4), Call("take", (q,)), Assign(rl, 7), externs=(take,)), True)
        for clash in (left, rl):
            self.check(program(*base, child, Assign(clash, 4), Call("take", (q,)), externs=(take,)), False, kind="borrow")

    def test_temporary_argument_receives_later_invalidation(self):
        f = external("f", MutRef("a", PAIR, need=LEFT), Own(PAIR, need=RIGHT))
        tree = program(*SETUP, Let("r", Reborrow(p, LEFT)), Call("f", (r, p)), externs=(f,))
        self.assertEqual([(d.kind, d.phase) for d in analyze(tree).diagnostics], [("borrow", "call")])

    def test_nested_opaque_return_uses_one_compatible_subobject(self):
        data = Pair(PAIR, PAIR)
        source = MutRef("a", data, need=PairNode(LEFT, RIGHT))
        choose = external("choose", source, result=MutRef("a", PAIR, need=RIGHT))
        for initial, lent in ((Borrow(p), set(product(range(2), repeat=2))),
                              (Reborrow(p, PairNode(LEFT, RIGHT)), {(0, 0), (1, 1)})):
            base = (*SETUP, Let("r", initial), Let("s", Call("choose", (r,))))
            for i, j in product(range(2), repeat=2):
                with self.subTest(initial=initial, field=(i, j)):
                    tree = program(*base, Assign(Field(Field(p, i), j), 4), Assign(Field(Deref(s), 1), 9),
                                   params=(Param("input", Own(data)),), externs=(choose,))
                    result = self.check(tree, (i, j) not in lent)
                    pt = result.point_at("body[3]", "write")
                    returned = result.slot_at(pt, "s")
                    self.assertEqual(returned.roots, {Root("local", result.lowered.points[pt].bindings["p"].key)})
                    self.assertEqual(returned.field_at((0,)).status, "empty")
                    self.assertEqual(returned.field_at((1,)).loans, {"L0"})
                    self.assertEqual(result.slot_at(pt, "p").field_at((i, j)).blocked_by, {"L0"} if (i, j) in lent else set())

    def test_return_requires_authority_and_all_possible_input_lifetimes(self):
        left_a, full_a = MutRef("a", PAIR, need=LEFT), MutRef("a", PAIR)
        params = (Param("p", left_a), Param("q", full_a), Param("r", MutRef("b", PAIR)))
        for mode, val, ok in ((left_a, p, True), (left_a, Reborrow(Deref(p), LEFT), True),
                              (full_a, p, False), (full_a, Borrow(Deref(p)), False), (left_a, r, False)):
            self.check(Program((), Signature(("a", "b"), params, mode), (), val), ok)
        with self.assertRaisesRegex(ProgramError, "compatible input"):
            analyze(program(externs=(external("widen", left_a, result=full_a),)))

    def test_either_opaque_source_can_be_invalidated(self):
        handle = MutRef("a", PAIR, need=LEFT)
        choose = external("choose", handle, handle, result=MutRef("a", INT))
        other = Var("other")
        params = INPUT + (Param("second", Own(PAIR)),)
        base = (*SETUP, Let("other", Var("second"), True), Let("r", Reborrow(p, LEFT)), Let("t", Reborrow(other, LEFT)),
                Let("s", Call("choose", (r, Var("t")))))
        for owner in (p, other):
            for i in (0, 1):
                self.check(program(*base, Assign(Field(owner, i), 7), Assign(Deref(s), 4),
                                   params=params, externs=(choose,)), i == 1)

    def test_partial_return_keeps_every_lender_leaf_of_the_original_loan(self):
        # The returned integer carries the one loan that originally lent both fields.
        tree = return_left()
        bad = self.check(tree, False, site="body[4]", kind="borrow")
        before = bad.point_at("body[3]", "write")
        self.assertEqual([bad.slot_at(before, "p").field_at((i,)).blocked_by for i in (0, 1)], [{"L0"}, {"L0"}])
        self.assertEqual(bad.slot_at(before, "s").loans, {"L0"})
        narrow = self.check(return_left(True), True)
        self.assertEqual(narrow.slot_at(narrow.point_at("body[3]", "write"), "p").field_at((1,)).blocked_by, set())
        self.check(replace(tree, body=(*tree.body[:3], tree.body[4], tree.body[3])), True)

        scoped = (tree.body[0], If(Compare("==", 0, 0), tree.body[1:3]), Assign(left, 8))
        good = self.check(replace(tree, body=scoped), True)
        after = good.point_at("body[2]", "write")
        self.assertEqual([good.slot_at(after, "p").field_at((i,)).status for i in (0, 1)], ["ready", "ready"])

    def test_naive_accepts_only_its_original_language(self):
        with self.assertRaisesRegex(ProgramError, "Node contracts"):
            naive(pair_split())
        with self.assertRaisesRegex(ProgramError, "Node contracts"):
            analyze(pair_split()).reachable_facts()
