"""Observable values and borrow errors when mutable references give up access."""
import unittest
from dataclasses import replace

from demo import affine, prophecy
from experiments.concrete import Body, Violation, check_execution
from frontend.lab_ast import (
    Add, Array, Assign, At, Borrow, Call, Compare, Deref, Empty, Extern, Field, If, Index, IntType,
    Let, MutRef, Own, Pair, PairNode, Param, Program, Ready, Reborrow, Signature, Var, While,
)
from state_analysis import analyze


INT = IntType()
MAIN = Signature((), (), None)
x, y, r, s, t = map(Var, "xyrst")


def scope(*statements):
    return If(Compare("==", 1, 1), statements)


class ProphecyTests(unittest.TestCase):
    def accepted(self, tree):
        result = analyze(tree)
        self.assertTrue(result.accepted, result.diagnostics)
        # Detect contradictory resolutions that would prove every value vacuously.
        end = result.point_at("return", "exit_value")
        self.assertFalse(result.proves_at(end, Compare("==", 0, 1)))
        return result

    def test_final_value_reaches_a_postcondition_after_an_owner_move(self):
        for value in (6, 4):
            sig = Signature((), (), Own(INT, need=Ready("v")), ensures=(Compare("==", Var("v"), value),))
            tree = replace(affine(), main=sig, return_value=y)
            if value == 6:
                self.accepted(tree)
                check_execution(tree, ())
            else:
                self.assertEqual([d.kind for d in analyze(tree).diagnostics], ["contract"])
                with self.assertRaises(Violation):
                    check_execution(tree, ())

    def test_ancestor_read_resolves_the_whole_chain_before_checking_the_guard(self):
        self.accepted(prophecy())
        check_execution(prophecy(), ())
        bad = prophecy(False)
        self.assertEqual([d.kind for d in analyze(bad).diagnostics], ["borrow"])
        with self.assertRaises(Violation):
            check_execution(bad, ())

    def test_moving_a_reference_preserves_the_last_write_until_scope_exit(self):
        for writes, expected in (((), 4), ((Assign(Deref(s), 6), Assign(Deref(s), 8)), 8)):
            with self.subTest(expected=expected):
                block = scope(Let("r", Borrow(x)), Let("s", r), *writes)
                result = self.accepted(Program((), MAIN, (Let("x", 4, True), block)))
                end = result.point_at("return", "exit_value")
                self.assertTrue(result.proves_at(end, Compare("==", x, expected)))

    def test_reclaiming_the_written_value_still_invalidates_the_reference(self):
        prefix = (Let("x", 4, True), Let("r", Borrow(x)), Assign(Deref(r), 8))

        def guarded(op):
            return Program((), MAIN, (*prefix, If(Compare(op, x, 8), (Assign(Deref(r), 9),))))

        self.accepted(guarded("!="))
        bad = guarded("==")
        self.assertEqual([(d.kind, d.site) for d in analyze(bad).diagnostics], [("borrow", "body[3].then[0]")])
        with self.assertRaises(Violation) as raised:
            check_execution(bad, ())
        self.assertEqual(raised.exception.kind, "borrow")

    def test_child_returns_its_value_to_the_parent_before_the_owner(self):
        child = scope(Let("s", Borrow(Deref(r))), Assign(Deref(s), 7))
        parent = scope(Let("r", Borrow(x)), child, Assign(Deref(r), 9))
        result = self.accepted(Program((), MAIN, (Let("x", 4, True), parent)))
        after_child = result.point_at("body[1].then[1]", "join")
        self.assertTrue(result.proves_at(after_child, Compare("==", Deref(r), 7)))
        self.assertTrue(result.proves_at(result.point_at("return", "exit_value"), Compare("==", x, 9)))

    def test_descendant_writes_after_both_intermediate_handles_leave_scope(self):
        inner = scope(Let("r", Borrow(x)), Let("s", Borrow(Deref(r))), Assign(t, Borrow(Deref(s))))
        tree = Program((), MAIN, (
            Let("x", 1, True), Let("y", 2, True), Let("t", Borrow(y), True), inner,
            Assign(Deref(t), 11), Let("out", x),
        ))
        check_execution(tree, ())
        result = self.accepted(tree)
        end = result.point_at("return", "exit_value")
        self.assertTrue(result.proves_at(end, Compare("==", Var("out"), 11)))
        self.assertTrue(result.proves_at(end, Compare("==", y, 2)))

    def test_equal_initial_values_do_not_confuse_branch_dependent_targets(self):
        main = Signature((), (Param("n", Own(INT)),), None)
        choose_y = Compare("==", Var("n"), 0)
        block = scope(Let("r", Borrow(x), True), If(choose_y, (Assign(r, Borrow(y)),)), Assign(Deref(r), 9))
        tree = Program((), main, (Let("x", 4, True), Let("y", 4, True), block, If(choose_y, ())))
        result = self.accepted(tree)
        for arm, left, right in (("true", 4, 9), ("false", 9, 4)):
            point = result.point_at("body[3]", arm)
            self.assertTrue(result.proves_at(point, Compare("==", x, left)))
            self.assertTrue(result.proves_at(point, Compare("==", y, right)))

    def test_index_and_partial_view_write_back_to_the_original_position(self):
        main = Signature((), (Param("input", Own(Array(INT, 2))),), None)
        a, i = Var("a"), Var("i")
        init = (Let("a", Var("input"), True), Assign(Index(a, 0), 5), Assign(Index(a, 1), 5), Let("i", 0, True))
        for loan, target in ((Borrow(Index(a, i)), Deref(r)),
                             (Reborrow(a, At(i, Ready())), Index(Deref(r), 0))):
            with self.subTest(loan=loan):
                block = scope(Let("r", loan), Assign(i, 1), Assign(target, 9))
                tree = Program((), main, (*init, block))
                check_execution(tree, ([0, 0],))
                result = self.accepted(tree)
                end = result.point_at("return", "exit_value")
                self.assertTrue(result.proves_at(end, Compare("==", Index(a, 0), 9)))
                self.assertTrue(result.proves_at(end, Compare("==", Index(a, 1), 5)))

    def test_one_loan_can_return_distinct_values_for_initially_equal_elements(self):
        main = Signature((), (Param("input", Own(Array(INT, 2))),), None)
        a = Var("a")
        block = scope(Let("r", Borrow(a)), Assign(Index(Deref(r), 0), 6), Assign(Index(Deref(r), 1), 7))
        tree = Program((), main, (
            Let("a", Var("input"), True), Assign(Index(a, 0), 5), Assign(Index(a, 1), 5), block,
        ))
        result = self.accepted(tree)
        end = result.point_at("return", "exit_value")
        self.assertTrue(result.proves_at(end, Compare("==", Index(a, 0), 6)))
        self.assertTrue(result.proves_at(end, Compare("==", Index(a, 1), 7)))

    def test_symbolic_partial_pair_writes_only_the_selected_field(self):
        a, i, k = map(Var, "aik")
        data = Array(Pair(INT, INT), 4)
        sig = Signature((), (Param("input", Own(data)), Param("i", Own(INT, need=Ready("k")))),
                        None, requires=(Compare("<=", 0, k), Compare("<", k, 4)))
        init = (Let("a", Var("input"), True), Assign(Field(Index(a, i), 1), 12))
        block = scope(Let("r", Reborrow(a, At(i, PairNode(Ready(), Empty())))),
                      Let("s", Borrow(Field(Index(Deref(r), i), 0))), Assign(Deref(s), 7))
        result = self.accepted(Program((), sig, (*init, block)))
        end = result.point_at("return", "exit_value")
        for index, value in enumerate((7, 12)):
            self.assertTrue(result.proves_at(end, Compare("==", Field(Index(a, i), index), value)))

    def test_partial_view_can_select_by_a_just_reclaimed_field(self):
        a = Var("a")
        sig = Signature((), (Param("input", Own(Pair(INT, Array(INT, 2)))),), None)
        view = PairNode(Ready("k"), At(Var("k"), Ready()))
        for index in (1, 2):
            tree = Program((), sig, (
                Let("a", Var("input"), True), Let("r", Borrow(Field(a, 0))), Assign(Deref(r), index),
                Let("s", Reborrow(a, view)), Assign(Index(Field(Deref(s), 1), 1), 8),
            ))
            args = ((0, (1, 2)),)
            if index == 1:
                self.accepted(tree)
                check_execution(tree, args)
            else:
                self.assertEqual([d.site for d in analyze(tree).diagnostics], ["body[3]"])
                with self.assertRaises(Violation):
                    check_execution(tree, args)

    def test_returned_reference_retains_the_chosen_lenders_prophecy(self):
        mode = MutRef("a", INT)
        choose = Extern("choose", Signature(("a",), (Param("p", mode), Param("q", mode)), mode))
        block = scope(Let("r", Borrow(x)), Let("s", Borrow(y)), Let("t", Call("choose", (r, s))),
                      Assign(Deref(t), 9))
        # At least one owner got 9, but the signature doesn't determine which one.
        fail = (Let("first", x), Let("again", x))
        probe = If(Compare("!=", x, 9), (If(Compare("!=", y, 9), fail),))
        tree = Program((choose,), MAIN, (Let("x", 1, True), Let("y", 2, True), block, probe))
        result = self.accepted(tree)
        end = result.point_at("return", "exit_value")
        for owner, param in ((x, "p"), (y, "q")):
            self.assertFalse(result.proves_at(end, Compare("==", owner, 9)))
            check_execution(tree, (), bodies={"choose": Body((), Var(param))})

    def test_repeated_borrow_site_can_end_with_different_values(self):
        i = Var("i")
        writes = If(Compare("==", i, 0), (Assign(Deref(r), 1),), (Assign(Deref(r), 2),))
        def program(target):
            probe = If(Compare("==", x, target), (Assign(Deref(r), 9),))
            loop = While(Compare("<", i, 2), (Let("r", Borrow(x)), writes, probe, Assign(i, Add(i, 1))))
            return Program((), MAIN, (Let("x", 0, True), Let("i", 0, True), loop))
        self.accepted(program(0))
        check_execution(program(0), ())
        self.assertEqual([d.kind for d in analyze(program(2)).diagnostics], ["borrow"])
        with self.assertRaises(Violation):
            check_execution(program(2), ())

    def test_opaque_call_may_keep_or_replace_the_last_written_value(self):
        touch = Extern("touch", Signature(("a",), (Param("p", MutRef("a", INT)),), None))
        body = (Let("x", 4, True), Let("r", Borrow(x)), Assign(Deref(r), 8), Call("touch", (r,)))
        result = self.accepted(Program((touch,), MAIN, body))
        end = result.point_at("return", "exit_value")
        self.assertTrue(result.proves_at(end, Compare("==", x, x)))
        for op in ("==", "!="):
            self.assertFalse(result.proves_at(end, Compare(op, x, 8)))

        # The same signature admits a no-op and a writer that reaches a real double move.
        probe = If(Compare("!=", x, 8), (Let("first", x), Let("again", x)))
        tree = Program((touch,), MAIN, (*body, probe))
        self.assertEqual([d.kind for d in analyze(tree).diagnostics], ["move"])
        check_execution(tree, (), bodies={"touch": Body()})
        with self.assertRaises(Violation) as raised:
            check_execution(tree, (), bodies={"touch": Body((Assign(Deref(Var("p")), 9),))})
        self.assertEqual(raised.exception.kind, "move")
