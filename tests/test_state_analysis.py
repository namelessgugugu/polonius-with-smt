import unittest
from unittest.mock import patch

import z3

from baseline import analyze as baseline
from demo import affine, array, branch, guard, loop, reborrow_snapshot
from frontend.lab_ast import (
    Add, Array, Assign, Borrow, Call, Compare, Deref, Extern, Field, If, Index, IntType,
    Let, MutRef, Own, Pair, Param, Program, Signature, Var, While,
)
from state_analysis import Gamma, Root, analyze
from state_analysis.logical_tree import NO_LOANS, S, lent_by, watches
from tests.test_baseline import cases


x, y, r, s, n, i = map(Var, ("x", "y", "r", "s", "n", "i"))
INT = IntType()
N = (Param("n", Own(INT)),)
SETUP = (Let("x", 4, True), Let("r", Borrow(x)))
MOVED = (Let("x", 4), Let("y", x))
USE_EMPTY = (Let("z", x),)


def program(body, params=(), externs=()):
    return Program(externs, Signature((), params, None), body)


class SymbolicStateTests(unittest.TestCase):
    def test_affine_regression_programs(self):
        for name, tree, expected in cases():
            with self.subTest(name=name):
                result = analyze(tree)
                differences = dict.fromkeys(("rebound parent and independent child", "same guard", "strict indices",
                                             "distinct literal subscripts", "impossible conflict arm"), set())
                differences["local escape at return"] = {"lifetime"}
                kinds = differences.get(name, expected)
                self.assertEqual({d.kind for d in result.diagnostics}, kinds)

    def test_reborrow_captures_a_value_even_if_the_parent_is_later_rebound(self):
        tree = reborrow_snapshot()
        reference = baseline(tree)
        self.assertEqual([(d.site, d.loan) for d in reference.diagnostics], [("body[5].else[0]", "L2")])
        result = analyze(tree)
        self.assertTrue(result.accepted, result.diagnostics)
        p = result.point_at("body[4]", "join")
        bindings = result.lowered.points[p].bindings
        xroot, yroot = (Root("local", bindings[k].key) for k in ("x", "y"))
        self.assertIsInstance(result.nodes[p], Gamma)
        self.assertTrue(z3.eq(result.nodes[p].slots[bindings["s"].key], result.slot_at(p, "s").term))
        self.assertEqual(result.slot_at(p, "r").roots, {xroot, yroot})
        self.assertEqual(result.slot_at(p, "s").roots, {xroot})
        self.assertEqual(result.loans_at(p, "s"), {"L0", "L1"})
        # Only the predecessor that rebinds r has lost the direct borrower L1.
        child_w = watches(result.slot_at(p, "s").term)
        rebound = S.value(result.slot_at(p, "a").term) == 0
        has_l1 = z3.IsMember(result.logic.loan_ids["L1"], child_w)
        self.assertTrue(result.logic.proves(result.nodes[p].phi, has_l1 == z3.Not(rebound)))

    def test_rebinding_prunes_the_rhs_temporary_without_reviving_an_invalid_reference(self):
        body = (Let("x", 0, True), Let("r", Borrow(x), True), Assign(r, Borrow(Deref(r))))
        for access, ok in (((Assign(Deref(r), 7),), True), ((Assign(x, 1), Assign(Deref(r), 7)), False)):
            result = analyze(program((*body, *access)))
            self.assertEqual(result.accepted, ok, result.diagnostics)
            install = result.point_at("body[2]", "install")
            temp = result.lowered.operations[install][0].value.name
            rhs = watches(result.nodes[install].slots[temp])
            self.assertTrue(result.logic.proves(result.nodes[install].phi, rhs == z3.SetAdd(NO_LOANS, result.logic.loan_ids["L0"])))
            self.assertEqual(result.loans_at(result.point_at("body[3]", "write"), "r"), {"L0"})
            if not ok:
                self.assertEqual([(d.site, d.loan) for d in result.diagnostics], [("body[4]", "L0")])

    def test_orphaned_loan_is_removed_from_saved_and_ready_leaves_but_inputs_survive(self):
        data = Pair(Array(INT, 2), INT)
        p, q, t = map(Var, ("p", "q", "t"))
        sig = Signature(("a", "b"), (Param("p", MutRef("a", data)), Param("q", MutRef("b", data))), MutRef("a", INT))
        body = (Let("r", p, True), Let("s", Borrow(Deref(r))),
                Let("t", Borrow(Index(Field(Deref(s), 0), 1))), Assign(r, q))
        result = analyze(Program((), sig, body, t))
        self.assertTrue(result.accepted, result.diagnostics)
        point = result.point_at("return", "eval")
        array = result.slot_at(point, "s").field_at((0,))
        self.assertEqual(array.header.loans, {"I_p"})
        self.assertEqual(array.index_at(0).loans, {"I_p"})
        self.assertEqual(array.index_at(1).blocked_by, {"L1"})
        self.assertEqual(array.index_at(1).loans, {"I_p"})
        self.assertEqual(result.loans_at(point, "t"), {"I_p", "L1"})
        self.assertEqual(result.loans_at(point, "r"), {"I_q"})

    def test_kill_on_one_back_edge_keeps_the_reissued_loan_out_of_the_survivor(self):
        z, t, b = map(Var, ("z", "t", "b"))
        init = (Let("x", 0, True), Let("y", 0, True), Let("z", 0, True), Let("r", Borrow(x), True),
                Let("s", Borrow(y), True), Let("t", Borrow(z), True), Let("i", 0, True))
        body = (Assign(r, Borrow(x)), Assign(t, Borrow(Deref(r))),
                If(Compare("==", b, 0), (Assign(s, t), Assign(r, Borrow(y))), (Assign(s, Borrow(y)),)),
                Assign(i, Add(i, 1)))
        tree = program((*init, While(Compare("<", i, n), body), Assign(Deref(r), 1), Assign(Deref(s), 2)),
                       (*N, Param("b", Own(INT))))
        self.assertTrue(baseline(tree).accepted)
        result = analyze(tree)
        self.assertTrue(result.accepted, result.diagnostics)
        head = result.point_at("body[7]", "condition")
        # On one back edge r still lends to t. On the other s took t and r was rebound.
        self.assertIn("L4", result.slot_at(head, "r").blocked_by)
        self.assertNotIn("L4", result.loans_at(head, "s"))

    def test_checks_without_invoking_the_reference_solver(self):
        with patch("baseline.solve", side_effect=AssertionError("called the baseline")):
            self.assertFalse(analyze(guard(False)).accepted)
            self.assertTrue(analyze(guard()).accepted)

    def test_gamma_checks_loans_and_returns_without_building_naive_facts(self):
        a, b = MutRef("a", INT), MutRef("b", INT)
        wrong = Program((), Signature(("a", "b"), (Param("p", a), Param("q", b)), a), (), Var("q"))
        with patch("baseline.loan_analysis.Facts.__init__", side_effect=AssertionError("allocated Naive facts")):
            self.assertTrue(analyze(reborrow_snapshot()).accepted)
            self.assertEqual({d.kind for d in analyze(wrong).diagnostics}, {"lifetime"})

    def test_later_use_does_not_change_a_prefix_gamma(self):
        prefix = SETUP + (Assign(x, 5),)
        short = analyze(program(prefix))
        long = analyze(program(prefix + (Assign(Deref(r), 1),)))
        self.assertTrue(short.accepted)
        self.assertFalse(long.accepted)
        for site, phase in (("body[1]", "issue"), ("body[2]", "write")):
            p, q = short.point_at(site, phase), long.point_at(site, phase)
            other = long.nodes[q].slots
            if phase == "write":
                # The two runs allocate independent names for the same prediction.
                a = z3.simplify(S.returned(short.slot_at(p, "x").term))
                b = z3.simplify(S.returned(long.slot_at(q, "x").term))
                other = {k: z3.substitute(v, (b, a)) for k, v in other.items()}
            self.assertEqual(short.nodes[p].slots, other)

    def test_empty_handle_dagger_owner_and_release(self):
        result = analyze(affine())
        p = result.point_at("body[3]", "write")
        self.assertEqual(result.slot_at(p, "x").type_text, "†int")
        self.assertEqual(result.slot_at(p, "r").type_text, "empty")
        self.assertEqual(result.slot_at(p, "s").loans, {"L0"})
        self.assertTrue(result.proves_at(p, Compare("==", Deref(s), 4)))
        self.assertFalse(result.proves_at(p, Compare("==", x, 4)))
        q = result.point_at("body[4]", "eval")
        self.assertEqual(result.slot_at(q, "x").type_text, "†int")
        self.assertEqual(result.slot_at(q, "r").status, "empty")
        end = result.point_at("return", "exit_value")
        self.assertEqual(result.slot_at(end, "s").invalidated_by, {"L0"})
        self.assertTrue(result.proves_at(end, Compare("==", y, 6)))
        self.assertFalse(result.proves_at(end, Compare("==", y, 4)))

    def test_suspended_parent_and_damaged_reference(self):
        tree = program(SETUP + (Let("s", Borrow(Deref(r))), Assign(Deref(s), 7), Assign(Deref(r), 6)))
        result = analyze(tree)
        self.assertTrue(result.accepted, result.diagnostics)
        point = result.point_at("body[3]", "write")
        owner, parent, child = (result.slot_at(point, name) for name in ("x", "r", "s"))
        l0, l1 = (result.logic.loan_ids[name] for name in ("L0", "L1"))
        w0 = z3.SetAdd(NO_LOANS, l0)
        self.assertEqual(S.borrowers(owner.term).sort(), z3.SetSort(z3.IntSort()))
        self.assertEqual(watches(child.term).sort(), z3.SetSort(z3.IntSort()))
        self.assertTrue(result.logic.proves(result.nodes[point].phi, z3.And(
            lent_by(owner.term, l0), watches(owner.term) == NO_LOANS,
            lent_by(parent.term, l1), watches(parent.term) == w0,
            S.is_ready(child.term), watches(child.term) == z3.SetAdd(w0, l1))))
        self.assertEqual(parent.blocked_by, {"L1"})
        self.assertFalse(parent.invalidated_by)
        q = result.point_at("body[4]", "write")
        self.assertEqual(result.slot_at(q, "r").status, "dagger")
        self.assertEqual(result.slot_at(q, "r").blocked_by, {"L1"})
        self.assertFalse(result.proves_at(q, Compare("==", Deref(r), 7)))
        end = result.point_at("return", "exit_value")
        self.assertEqual(result.slot_at(end, "r").status, "ready")
        self.assertEqual(result.slot_at(end, "s").status, "empty")
        self.assertTrue(result.proves_at(end, Compare("==", Deref(r), 6)))
        result = analyze(program(SETUP + (Assign(x, 5), Assign(Deref(r), 2))))
        self.assertEqual([(d.kind, d.site) for d in result.diagnostics], [("borrow", "body[3]")])
        damaged = result.slot_at(result.point_at("body[3]", "write"), "r")
        self.assertEqual(damaged.type_text, "empty")
        self.assertEqual(damaged.invalidated_by, {"L0"})

    def test_join_keeps_one_direct_borrower_per_execution(self):
        branches = If(Compare("==", n, 0), (Assign(r, Borrow(x)),), (Assign(r, Borrow(x)),))
        tree = program((Let("x", 1, True), Let("y", 2, True), Let("r", Borrow(y), True),
                        branches, Assign(x, 3), Assign(Deref(r), 4)), N)
        result = analyze(tree)
        self.assertEqual([(d.kind, d.site) for d in result.diagnostics], [("borrow", "body[5]")])
        join = result.point_at("body[3]", "join")
        owner, handle = (result.slot_at(join, name) for name in ("x", "r"))
        self.assertEqual(owner.blocked_by, {"L1", "L2"})
        left, right = (z3.SetAdd(NO_LOANS, result.logic.loan_ids[name]) for name in ("L1", "L2"))
        direct = S.borrowers(owner.term)
        took_left = S.value(result.slot_at(join, "n").term) == 0
        self.assertTrue(result.logic.proves(owner.gamma.phi, z3.And(
            S.is_lent(owner.term), direct == z3.If(took_left, left, right), watches(handle.term) == direct)))

    def test_loop_header_keeps_exactly_one_direct_loan_on_a_lent_leaf(self):
        tree = program((Let("x", 0, True), Let("r", Borrow(x), True), Let("i", 0, True),
                        While(Compare("<", i, n), (Assign(r, Borrow(x)), Assign(i, Add(i, 1)))),
                        Assign(r, Borrow(x))), N)
        result = analyze(tree)
        self.assertTrue(result.accepted, result.diagnostics)
        head = result.point_at("body[3]", "condition")
        owner = result.slot_at(head, "x")
        # L2 also borrows x, but its site is reached only after the loop.
        self.assertEqual(owner.blocked_by, {"L0", "L1"})
        self.assertEqual(result.loans_at(head, "r"), {"L0", "L1"})
        initial, reissued = (z3.SetAdd(NO_LOANS, result.logic.loan_ids[name]) for name in ("L0", "L1"))
        direct = S.borrowers(owner.term)
        self.assertTrue(result.logic.proves(owner.gamma.phi, z3.And(
            S.is_lent(owner.term), z3.Or(direct == initial, direct == reissued))))

    def test_owner_can_reclaim_and_refill_clears_the_old_invalidation(self):
        tree = program((Let("x", 1, True), Let("y", 2, True), Let("r", Borrow(x), True),
                        Assign(Deref(r), 4), Assign(x, 3), Assign(r, Borrow(y)), Assign(Deref(r), 8)))
        result = analyze(tree)
        self.assertTrue(result.accepted, result.diagnostics)
        before = result.point_at("body[4]", "write")
        after = result.point_at("body[5]", "eval")
        self.assertFalse(result.slot_at(before, "r").invalidated_by)
        self.assertEqual(result.slot_at(after, "r").status, "empty")
        self.assertEqual(result.slot_at(after, "r").invalidated_by, {"L0"})
        self.assertEqual(result.slot_at(result.point_at("body[5]", "write"), "r").invalidated_by, {"L0"})
        refilled = result.point_at("body[6]", "write")
        self.assertFalse(result.slot_at(refilled, "r").invalidated_by)
        self.assertEqual(result.slot_at(refilled, "r").loans, {"L1"})

    def test_possible_empty_and_loan_coexist_at_join(self):
        tree = program((Let("x", 1, True), Let("y", 2, True), Let("r", Borrow(y), True),
                        If(Compare("==", n, 0), (Let("s", x),), (Assign(r, Borrow(x)),)),
                        Assign(Deref(r), 9), Let("v", x)), N)
        result = analyze(tree)
        p = result.point_at("body[3]", "join")
        self.assertEqual(result.slot_at(p, "x").type_text, "empty")
        self.assertEqual(result.slot_at(p, "r").loans, {"L0", "L1"})
        self.assertEqual([(d.kind, d.site) for d in result.diagnostics], [("move", "body[5]")])

    def test_external_input_origin_can_hold_no_local_loan(self):
        ref = MutRef("a", INT)
        tree = Program((), Signature(("a",), (Param("p", ref),), ref), (), Var("p"))
        result = analyze(tree)
        p = result.point_at("return", "eval")
        self.assertTrue(result.accepted)
        self.assertEqual(result.slot_at(p, "p").status, "ready")
        self.assertEqual(result.slot_at(p, "p").loans, {"I_p"})
        self.assertEqual(result.slot_at(p, "p").roots, {Root("input", "a")})

    def test_second_move_reports_the_exact_operand(self):
        result = analyze(program((Let("x", 1), Let("y", Add(x, Add(2, x))))))
        self.assertEqual([(d.kind, d.phase) for d in result.diagnostics], [("move", "eval.right.right")])

    def test_empty_owner_overwrite_still_invalidates_other_slots(self):
        prefix = (Let("x", 1, True), Let("y", 2, True), Let("r", Borrow(y), True),
                  If(Compare("==", n, 0), (Let("v", x),), (Assign(r, Borrow(x)),)), Assign(x, 7))
        filled = analyze(program(prefix + (Let("v", x),), N))
        self.assertTrue(filled.accepted)
        result = analyze(program(prefix + (Assign(Deref(r), 9),), N))
        self.assertEqual(result.slot_at(result.point_at("body[3]", "join"), "x").status, "empty")
        p = result.point_at("body[5]", "write")
        self.assertEqual(result.slot_at(p, "x").status, "ready")
        self.assertEqual(result.slot_at(p, "r").invalidated_by, {"L1"})
        self.assertEqual([(d.point, d.loan) for d in result.diagnostics], [(p, "L1")])

    def test_correlated_guard_selects_the_predecessor_with_permission(self):
        prefix = (Let("x", 1, True), If(Compare("==", n, 0), (Let("taken", x),)))
        use = If(Compare("!=", n, 0), (Let("v", x),))
        result = analyze(program(prefix + (use,), N))
        self.assertEqual(result.slot_at(result.point_at("body[1]", "join"), "x").status, "empty")
        self.assertTrue(result.accepted, result.diagnostics)
        self.assertFalse(analyze(program(prefix + (Let("v", x),), N)).accepted)
        self.assertTrue(analyze(program(prefix + (Assign(x, 7), use), N)).accepted)

    def test_parent_and_ancestor_loans_invalidate_the_child_on_use(self):
        prefix = SETUP + (Let("s", Borrow(Deref(r))),)
        for access, loan in ((Assign(Deref(r), 1), "L1"), (Assign(x, 1), "L0"), (Let("t", r), "L1")):
            with self.subTest(access=access):
                result = analyze(program(prefix + (access, Assign(Deref(s), 2))))
                self.assertEqual([(d.site, d.phase, d.loan) for d in result.diagnostics], [("body[4]", "write", loan)])
        self.assertTrue(analyze(program(prefix + (Assign(Deref(s), 1), Assign(Deref(r), 2)))).accepted)

    def test_same_point_checks_guard_and_index_in_order(self):
        arr = Var("a")
        for left, right, accepted in ((Deref(r), x, True), (x, Deref(r), False)):
            tree = program(SETUP + (If(Compare("==", left, right), ()),))
            self.assertEqual(analyze(tree).accepted, accepted)
        # Evaluating the subscript reclaims the owner after the base address was formed.
        tree = program((Let("a", Var("arg"), True), Let("r", Borrow(arr)),
                        Assign(Index(Deref(r), Index(arr, 0)), 7)), (Param("arg", Own(Array(INT, 2))),))
        self.assertEqual([(d.kind, d.phase) for d in analyze(tree).diagnostics], [("borrow", "write")])

    def test_one_bad_branch_and_same_loan_site_on_a_backedge(self):
        one_arm = program(SETUP + (If(Compare("<", n, 0), (Assign(x, 5),)), Assign(Deref(r), 2)), N)
        repeated = next(tree for name, tree, _ in cases() if name == "reissued loan still live True")
        result = analyze(one_arm)
        value = result.slot_at(result.point_at("body[2]", "join"), "r")
        self.assertEqual((value.status, value.loans), ("empty", {"L0"}))
        self.assertEqual([(d.site, d.loan) for d in result.diagnostics], [("body[3]", "L0")])
        result = analyze(repeated)
        self.assertEqual([(d.site, d.loan) for d in result.diagnostics], [("body[4].while[1]", "L1")])

    def test_call_revalidates_temporaries_in_both_argument_orders(self):
        ref = MutRef("a", INT)
        f = Extern("f", Signature(("a",), (Param("p", ref), Param("q", ref)), None))
        for args, phase in (((s, r), "call"), ((r, s), "arg[1]")):
            tree = program(SETUP + (Let("s", Borrow(Deref(r))), Call("f", args)), externs=(f,))
            result = analyze(tree)
            self.assertFalse(result.accepted)
            self.assertIn(("borrow", phase, "L1"), [(d.kind, d.phase, d.loan) for d in result.diagnostics])

    def test_all_possible_return_roots(self):
        a, b = MutRef("a", INT), MutRef("b", INT)
        p, q = Var("p"), Var("q")
        sig = Signature(("a", "b"), (Param("p", a), Param("q", b), *N), a)
        tied = Extern("choose", Signature(("a",), (Param("x", a), Param("y", a)), a))
        left = Extern("first", Signature(("a", "b"), (Param("x", a), Param("y", b)), a))
        examples = (
            ((), (), Borrow(Deref(p)), True),
            ((), (Let("x", 3, True),), Borrow(x), False),
            ((), (), q, False),
            ((), (Let("r", p, True), If(Compare("<", n, 0), (Assign(r, q),))), r, False),
            ((tied,), (Let("r", Call("choose", (p, q))),), Borrow(Deref(r)), False),
            ((left,), (Let("r", Call("first", (p, q))),), Borrow(Deref(r)), True),
            ((tied,), (Let("x", 2, True), Let("s", Borrow(x)), Let("r", Call("choose", (p, s)))), r, False),
        )
        for externs, body, ret, ok in examples:
            with self.subTest(body=body, ret=ret):
                result = analyze(Program(externs, sig, body, ret))
                self.assertEqual(result.accepted, ok, result.diagnostics)
                if not ok:
                    self.assertEqual({(d.kind, d.phase) for d in result.diagnostics}, {("lifetime", "exit_value")})

    def test_block_local_storage_expires_and_dropping_a_parent_preserves_a_child(self):
        prefix = (Let("x", 1, True), Let("r", Borrow(x), True))
        local = If(Compare("==", n, 0), (Let("inner", 0, True), Assign(r, Borrow(Var("inner")))))
        parent = If(Compare("==", n, 0), (Let("inner", Borrow(x)), Assign(r, Borrow(Deref(Var("inner"))))))
        expired = analyze(program(prefix + (local, Assign(Deref(r), 7)), N))
        self.assertEqual([(d.kind, d.site) for d in expired.diagnostics], [("borrow", "body[3]")])
        self.assertTrue(analyze(program(prefix + (parent, Assign(Deref(r), 7)), N)).accepted)


class RefinementTests(unittest.TestCase):
    def test_pruning_an_impossible_return_source(self):
        a, b = MutRef("a", INT), MutRef("b", INT)
        sig = Signature(("a", "b"), (Param("p", a), Param("q", b), *N), a)
        tree = Program((), sig, (Let("r", Var("p"), True),
                                 If(Compare("<", n, n), (Assign(r, Var("q")),))), r)
        self.assertEqual({d.kind for d in baseline(tree).diagnostics}, {"lifetime"})
        result = analyze(tree)
        self.assertTrue(result.accepted)
        self.assertEqual(result.slot_at(result.point_at("return", "eval"), "r").roots, {Root("input", "a")})

    def test_leaving_borrow_scope_restores_the_written_value(self):
        tree = program((Let("x", 4, True), If(Compare("==", 1, 1),
                        (Let("r", Borrow(x)), Assign(Deref(r), 8))), Let("z", x)))
        result = analyze(tree)
        self.assertTrue(result.accepted)
        p = result.point_at("body[2]", "eval")
        self.assertEqual(result.slot_at(p, "x").status, "ready")
        self.assertTrue(result.proves_at(p, Compare("==", x, 8)))
        self.assertFalse(result.proves_at(p, Compare("==", x, 4)))

    def test_discarded_call_result_releases_the_argument_without_writeback(self):
        ref = MutRef("a", INT)
        f = Extern("f", Signature(("a",), (Param("arg", ref),), ref))
        tree = program(SETUP + (Call("f", (r,)), Let("z", x)), externs=(f,))
        result = analyze(tree)
        self.assertTrue(result.accepted)
        p = result.point_at("body[3]", "eval")
        self.assertEqual(result.slot_at(p, "x").status, "ready")
        self.assertFalse(result.proves_at(p, Compare("==", x, 4)))

    def test_pointee_predicate_after_consuming_integer(self):
        result = analyze(guard())
        self.assertTrue(result.accepted, result.diagnostics)
        p = result.point_at("body[2].then[1]", "condition")
        self.assertEqual(result.slot_at(p, "n").status, "empty")
        self.assertTrue(result.proves_at(p, Compare("<", 0, Deref(r))))
        self.assertEqual(set(result.excluded), {(p, result.point_at("body[2].then[1]", "false"))})
        bad = analyze(guard(False))
        self.assertEqual([(d.kind, d.site) for d in bad.diagnostics], [("borrow", "body[2].then[2]")])
        self.assertFalse(bad.excluded)

    def test_infeasible_use_of_invalidated_reference(self):
        tree = program(SETUP + (Assign(x, 8), If(Compare("<", n, n), (Assign(Deref(r), 3),))), N)
        self.assertFalse(baseline(tree).accepted)
        result = analyze(tree)
        self.assertTrue(result.accepted, result.diagnostics)
        p = result.point_at("body[2]", "write")
        self.assertEqual(result.slot_at(p, "x").blocked_by, {"L0"})
        self.assertEqual(result.slot_at(result.point_at("body[3]", "condition"), "r").status, "empty")
        self.assertNotIn(result.point_at("body[3].then[0]", "write"), result.nodes)

    def test_observation_reclaims_owner_then_the_guard_refines_its_current_value(self):
        tree = program(SETUP + (If(Compare("==", x, 4), (Assign(Deref(r), 9),)),))
        result = analyze(tree)
        self.assertEqual([(d.kind, d.site) for d in result.diagnostics], [("borrow", "body[2].then[0]")])
        cond = result.point_at("body[2]", "condition")
        self.assertFalse(result.proves_at(cond, Compare("==", x, 4)))
        p = result.point_at("body[2]", "true")
        self.assertEqual(result.slot_at(p, "x").type_text, "int")
        self.assertEqual(result.slot_at(p, "r").status, "empty")
        self.assertTrue(result.proves_at(p, Compare("==", x, 4)))

    def test_unreachable_body_and_reachable_guard_use(self):
        tree = program(MOVED + (If(Compare("==", 1, 1), (), USE_EMPTY),
                                While(Compare("<", 1, 0), USE_EMPTY)))
        self.assertTrue(analyze(tree).accepted)
        guard_with_empty = program(MOVED + (If(Compare("==", x, x), (), USE_EMPTY),))
        self.assertEqual([(d.kind, d.phase) for d in analyze(guard_with_empty).diagnostics], [("move", "condition")])

    def test_loop_invariant_and_backedge_reopens_an_arm(self):
        def in_loop(test, bound):
            body = (If(test, USE_EMPTY), Assign(i, Add(i, 1)))
            return program(MOVED + (Let("i", 0, True), While(Compare("<", i, bound), body)), N)
        result = analyze(in_loop(Compare("<", i, 0), n))
        self.assertTrue(result.accepted, result.diagnostics)
        self.assertTrue(result.proves_at(result.point_at("body[3]", "condition"), Compare("<=", 0, i)))
        bad = analyze(in_loop(Compare("==", i, 1), 2))
        self.assertEqual([(d.kind, d.site) for d in bad.diagnostics], [("move", "body[3].while[0].then[0]")])
        self.assertIn(bad.point_at("body[3].while[0]", "true"), bad.nodes)

    def test_join_keeps_only_common_value_guarantees(self):
        for other, accepted in ((2, True), (3, False)):
            tree = program(MOVED + (Let("i", 1, True), If(Compare("<", n, 0), (Assign(i, 2),), (Assign(i, other),)),
                                    If(Compare("==", i, 2), (), USE_EMPTY)), N)
            with self.subTest(other=other):
                self.assertEqual(analyze(tree).accepted, accepted)

    def test_shadow_uses_distinct_storage(self):
        tree = program(MOVED + (Let("i", 1), If(Compare("==", n, 0), (Let("i", 2),)),
                                If(Compare("==", i, 1), (), USE_EMPTY)), N)
        self.assertTrue(analyze(tree).accepted)

    def test_nested_pair_and_smt_array_values(self):
        a = Var("a")
        data = Pair(Array(INT, 4), INT)
        for borrowed in (False, True):
            extra = (Let("r", Borrow(a)),) if borrowed else ()
            obj = Deref(r) if borrowed else a
            item = Index(Field(obj, 0), n)
            tag = Field(obj, 1)
            tree = program(MOVED + (Let("a", Var("arg"), True), *extra, Assign(item, 9), Assign(tag, 4),
                                    If(Compare("==", Add(item, tag), 13), (), USE_EMPTY)), N + (Param("arg", Own(data)),))
            with self.subTest(borrowed=borrowed):
                self.assertTrue(analyze(tree).accepted)

    def test_opaque_call_ref_and_owned_result_are_unknown(self):
        ref = MutRef("a", INT)
        identity = Extern("f", Signature(("a",), (Param("ref", ref),), ref))
        unknown = Extern("g", Signature((), (), Own(INT)))
        for steps, handle in (((Let("s", Call("f", (r,))),), s),
                              ((Assign(Deref(r), Call("g", ())),), r)):
            tree = program(SETUP + (*steps, If(Compare("==", Deref(handle), 4), (), (Assign(x, 0),)),
                                    Assign(Deref(handle), 9)), externs=(identity, unknown))
            with self.subTest(steps=steps):
                result = analyze(tree)
                self.assertFalse(result.excluded)
                self.assertEqual([d.kind for d in result.diagnostics], ["borrow"])

    def test_same_opaque_call_site_can_return_different_values_across_iterations(self):
        prev, cur = Var("prev"), Var("cur")
        fresh = Extern("fresh", Signature((), (), Own(INT)))
        tree = program(MOVED + (Let("i", 0, True), Let("prev", 0, True), While(Compare("<", i, 2), (
            Let("cur", Call("fresh", ())),
            If(Compare("==", i, 1), (If(Compare("!=", prev, cur), USE_EMPTY),)),
            Assign(prev, cur), Assign(i, Add(i, 1)),
        ))), externs=(fresh,))
        result = analyze(tree)
        self.assertEqual([(d.kind, d.site) for d in result.diagnostics], [("move", "body[4].while[1].then[0].then[0]")])

    def test_unknown_keeps_a_guard_without_a_proof(self):
        a, b, c = map(Var, "abc")
        body = (If(Compare("<", a, c), (), USE_EMPTY),)
        tree = program(MOVED + (If(Compare("<", a, b), (If(Compare("<", b, c), body),)),),
                       tuple(Param(v.name, Own(INT)) for v in (a, b, c)))
        self.assertTrue(analyze(tree).accepted)
        with patch.object(z3.Solver, "check", return_value=z3.unknown):
            result = analyze(tree)
        self.assertFalse(result.accepted)
        self.assertFalse(result.excluded)

    def test_branch_provenance_and_partial_index_precision(self):
        for tree, expected in ((branch(), True), (branch(True), False), (array(), True),
                               (array(False), False), (loop(), False), (loop(True), True)):
            with self.subTest(tree=tree):
                self.assertEqual(analyze(tree).accepted, expected)
