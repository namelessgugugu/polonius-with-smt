"""End-to-end programs through the public AST, CFG, and refined fixed point."""
import gc
import unittest
import weakref
from dataclasses import replace

import z3
from frontend.control_flow import ProgramError
from demo import affine, take_at
from frontend.lab_ast import (
    Add, Arr, Array, Assign, At, Borrow, Call, Compare, Deref, Empty, Extern, Field, Full,
    ForAllIndex, If, Index, IntType, Len, Let, LoopInvariant, MutRef, Own, Pair, PairNode, Param,
    Program, Ready, Reborrow, Signature, Var, When, While,
)
from state_analysis import Engine, analyze
from state_analysis.logical_tree import sort


INT = IntType()
A = Array(INT, 4)
a, i, j, p, q, k, x, y = map(Var, "aijpqkxy")


def sig(params=(), result=None, *, requires=(), ensures=(), lifetimes=()):
    return Signature(lifetimes, tuple(Param(n, m) for n, m in params), result, requires, ensures)


class ContractTests(unittest.TestCase):
    def test_completed_queries_do_not_retain_the_worklist_engine(self):
        engine = Engine(affine(), 1500)
        reference = weakref.ref(engine)
        result = engine.run()
        point = result.point_at("body[3]", "write")
        engine.nodes.clear()
        del engine
        gc.collect()

        self.assertIsNone(reference())
        self.assertEqual(result.slot_at(point, "x").blocked_by, {"L0"})
        self.assertEqual(result.loans_at(point, "s"), {"L0"})
        value = Deref(Var("s"))
        self.assertTrue(result.proves_at(point, Compare("==", value, value)))
        self.assertTrue(result.reachable_facts().cfg_edge)

    def test_slot_projections_validate_arrays_and_pair_fields(self):
        data = Array(Pair(INT, INT), 2)
        slot = analyze(Program((), sig((("a", Own(data)),)), ())).slot_at("P0", "a")
        pair = slot.index_at(0)
        self.assertTrue(slot.index_at(index=0).term.eq(pair.term))
        self.assertEqual(pair.field_at((1,)).status, "ready")
        for index in (-1, 2, True):
            with self.subTest(index=index), self.assertRaises(IndexError):
                slot.index_at(index)
            with self.subTest(field=index), self.assertRaises(IndexError):
                pair.field_at((index,))
        with self.assertRaises(TypeError):
            pair.field_at((0, 0))

    def test_proof_queries_check_source_types_before_reading_slots(self):
        main = sig((("a", Own(A)), ("i", Own(INT)), ("p", MutRef("b", INT))), lifetimes=("b",))
        result = analyze(Program((), main, ()))
        for expr in (p, Deref(i), Field(i, 0), Len(i), Index(i, 0), Index(a, a), Add(a, 1), a):
            with self.subTest(expr=expr), self.assertRaises(ProgramError):
                result.proves_at("P0", Compare("==", expr, expr))
        self.assertTrue(result.proves_at("P0", Compare("==", Deref(p), Deref(p))))
        self.assertTrue(result.proves_at("P0", Compare("==", Len(a), 4)))

    def test_repeated_engine_run_reconstructs_loop_states_and_pruned_edges(self):
        tree = Program((), sig(), (Let("i", 0, True), While(Compare("<", i, 0), (Assign(i, 1),))))
        engine = Engine(tree, 1500)
        first = engine.run()
        second = engine.run()
        edge = (first.point_at("body[1]", "condition"), first.point_at("body[1]", "true"))
        self.assertEqual(first.excluded, {edge: "infeasible guard"})
        self.assertEqual(second.excluded, first.excluded)
        self.assertEqual(second.nodes.keys(), first.nodes.keys())
        self.assertTrue(second.accepted)
        self.assertNotIn(edge[1], second.nodes)

    def test_call_transfers_a_selected_value_across_the_boundary(self):
        tree = take_at()
        self.assertTrue(analyze(tree).accepted)
        bad = replace(tree, main=replace(tree.main, ensures=(Compare("==", y, 41),)))
        self.assertEqual([(d.kind, d.phase) for d in analyze(bad).diagnostics], [("contract", "exit_value")])

    def test_caller_proves_preconditions_callee_assumes_them(self):
        pos = sig((("i", Own(INT, need=Ready("k"))),), requires=(Compare("<", 0, k),))
        extern = Extern("pos", pos)
        for req, ok in (((), False), (pos.requires, True)):
            main = replace(pos, requires=req)
            result = analyze(Program((extern,), main, (Call("pos", (i,)),)))
            self.assertEqual(result.accepted, ok)
            if not ok:
                self.assertEqual(result.diagnostics[0].kind, "contract")

    def test_value_captures_survive_an_affine_arithmetic_move(self):
        main = sig((("i", Own(INT, need=Ready("x"))),), Own(INT, need=Ready("y")),
                   ensures=(Compare("==", y, Add(x, 1)),))
        self.assertTrue(analyze(Program((), main, (), Add(i, 1))).accepted)

    def test_callee_cannot_see_discarded_slots_or_name_a_hidden_snapshot(self):
        params = (("a", Own(A, need=At(1, Ready("x")))),)
        read = If(Compare("==", Index(a, 2), 0), ())
        self.assertFalse(analyze(Program((), sig(params), (read,))).accepted)
        with self.assertRaisesRegex(ProgramError, "undeclared contract snapshot"):
            analyze(Program((), sig(params, ensures=(Compare("==", Var("hidden"), 4),)), ()))

    def test_indexed_captures_are_guarded_independent_snapshots(self):
        xs = Var("xs")
        need = Arr("h", When(Compare("<", Var("h"), 2), Ready("xs")), length="n")
        params = (("a", Own(A, need=need)),)
        good = Compare("==", Index(xs, 1), 17)
        result = analyze(Program((), sig(params, requires=(good,), ensures=(good, Compare("==", Var("n"), 4))), ()))
        self.assertTrue(result.accepted, result.diagnostics)
        for post in (Compare("==", Index(xs, 2), Index(xs, 2)), Compare("==", Index(xs, 0), Index(xs, 1)),
                     Compare("==", Index(xs, -1), Index(xs, -1))):
            self.assertFalse(analyze(Program((), sig(params, requires=(good,), ensures=(post,)), ())).accepted)

    def test_quantified_postcondition_carries_values_only_in_the_granted_range(self):
        h = Var("h")
        def suffix(name):
            return Own(A, need=Arr("j", When(Compare("<=", 1, j), Ready(name))))
        same = Compare("==", Index(Var("after"), h), Index(Var("before"), h))
        all_same = ForAllIndex("h", 1, 4, same)
        arg, result = suffix("before"), suffix("after")
        spec = sig((("a", arg),), result, ensures=(all_same,))
        identity = Program((), spec, (), a)
        self.assertTrue(analyze(identity).accepted)
        bad = replace(identity, main=replace(spec, ensures=(ForAllIndex("h", 0, 4, same),)))
        self.assertFalse(analyze(bad).accepted)
        call = Program((Extern("identity", spec),), spec, (Let("r", Call("identity", (a,))),), Var("r"))
        self.assertTrue(analyze(call).accepted)

    def test_nested_snapshot_subscript_cannot_use_an_undefined_integer_as_index(self):
        data = Array(A, 2)
        params = (("a", Own(data, need=Arr("h", Arr("j", Ready("grid"))))),
                  ("idx", Own(A, need=Arr("u", When(Compare("==", Var("u"), 0), Ready("idxs"))))))
        bad_index = Index(Var("idxs"), 1)
        leaked = Index(Index(Var("grid"), bad_index), 0)
        tree = Program((), sig(params, ensures=(Compare("==", leaked, leaked),)), ())
        self.assertFalse(analyze(tree).accepted)

    def test_nested_arrays_update_only_one_pair_field_in_one_row(self):
        data = Array(Pair(INT, Array(INT, 3)), 100_000)
        two = Field(Index(a, 2), 1)
        other = Field(Index(a, 3), 1)
        a20, a21, a30 = Index(two, 0), Index(two, 1), Index(other, 0)
        params = (("in", Own(data)),)
        body = (Let("a", Var("in"), True), Assign(a21, 7), Assign(a30, 9), Let("p", Borrow(a20)),
                Assign(Deref(p), 10), If(Compare("!=", Add(a21, a30), 16), (Let("again", Var("in")),)),
                Assign(Deref(p), 11))
        result = analyze(Program((), sig(params), body))
        self.assertTrue(result.accepted, result.diagnostics)
        view = result.slot_at(result.point_at("body[4]", "write"), "a")
        self.assertEqual(view.index_at(2).field_at((1,)).index_at(0).status, "dagger")
        self.assertTrue(z3.is_expr(view.term))

    def test_array_lengths_are_values_in_one_logical_sort(self):
        self.assertTrue(sort(Array(Array(INT, 2), 4)).eq(sort(Array(Array(INT, 9), 100_000))))
        main = sig((("a", Own(Array(INT, 2))),), Own(Array(INT, 9)))
        with self.assertRaises(ProgramError):
            analyze(Program((), main, (), a))

    def test_zero_length_array_still_requires_a_data_element(self):
        invalid = Array(Pair(INT, MutRef("a", INT)), 0)
        for need in (Full(), Empty()):
            main = sig((("xs", Own(invalid, need=need)),), lifetimes=("a",))
            with self.subTest(need=need), self.assertRaisesRegex(ProgramError, "not a data type"):
                analyze(Program((), main, ()))

    def test_partial_array_reborrow_uses_a_snapshot_after_the_index_changes(self):
        data = Array(Pair(INT, INT), 4)
        left = PairNode(Ready(), Empty())
        params = (("p", MutRef("a", data)),)
        base = (Let("i", 1, True), Let("q", Reborrow(Deref(p), At(i, left))), Assign(i, 2))
        write_child = Assign(Field(Index(Deref(q), 1), 0), 2)
        for h, f, ok in ((i, 0, True), (1, 1, True), (1, 0, False)):
            body = (*base, Assign(Field(Index(Deref(p), h), f), 4), write_child)
            result = analyze(Program((), sig(params, lifetimes=("a",)), body))
            self.assertEqual(result.accepted, ok, result.diagnostics)
        for h, f in ((2, 0), (1, 1)):
            body = (*base, Assign(Field(Index(Deref(q), h), f), 9))
            self.assertFalse(analyze(Program((), sig(params, lifetimes=("a",)), body)).accepted)

    def test_reissuing_an_indexed_loan_cannot_revive_last_iterations_handle(self):
        counter = Var("turn")
        base = (Let("a", Var("in"), True), Let("i", 0), Let("old", Borrow(Index(a, 1)), True), Let("turn", 0, True))
        borrow = Let("new", Borrow(Index(a, i)))
        use = Assign(Deref(Var("old")), 8)
        for steps, ok in (((use, borrow), True), ((borrow, use), False)):
            loop = While(Compare("<", counter, 2), (*steps, Assign(Var("old"), Var("new")),
                                                    Assign(counter, Add(counter, 1))))
            result = analyze(Program((), sig((("in", Own(A)),)), (*base, loop)))
            self.assertEqual(result.accepted, ok, result.diagnostics)
            if not ok:
                self.assertEqual([(d.kind, d.site) for d in result.diagnostics], [("borrow", "body[4].while[1]")])

    def test_two_live_iterations_with_distinct_indices_share_one_loan(self):
        old, cur = Var("old"), Var("cur")
        init = (Let("a", Var("in"), True), Let("spare", 0, True), Let("old", Borrow(Var("spare")), True),
                Let("i", 0, True))
        reclaim = If(Compare("==", i, 1), (Assign(Index(a, 0), 5), Assign(Deref(cur), 7)))
        loop = While(Compare("<", i, 2), (Let("cur", Borrow(Index(a, i))), reclaim,
                                           Assign(old, cur), Assign(i, Add(i, 1))))
        tree = Program((), sig((("in", Own(A)),)), (*init, loop))
        self.assertFalse(analyze(tree).accepted)

        # Follow the two concrete CFG iterations to isolate the loss from ID reuse
        # even with exact indices, independently of the loop header's widening.
        engine = Engine(tree, 1500)
        state, point = engine.entry(), "P0"
        for _ in range(3 * len(engine.ir.points)):
            state = engine.transfer(point, state)
            if engine.errors:
                break
            successors = [q for p, q in engine.ir.edges if p == point]
            if point in engine.ir.conditions:
                cond = engine.condition(state, engine.ir.conditions[point])
                successors = [q for q in successors if engine.proves(
                    state.phi, cond if engine.ir.guards[point, q][1] else z3.Not(cond))]
            self.assertEqual(len(successors), 1)
            point = successors[0]
        self.assertEqual([(d.kind, d.site, d.loan) for d in engine.errors.values()],
                         [("borrow", "body[4].while[1].then[1]", "L1")])

        # With two syntactic issuance sites, reclaiming [0] leaves the [1] handle usable.
        straight = (Let("cur", Borrow(Index(a, 0))), Assign(old, cur), Let("cur", Borrow(Index(a, 1))),
                    *reclaim.then_body)
        self.assertTrue(analyze(replace(tree, body=(*init, *straight))).accepted)

    def test_lending_forgets_only_the_selected_value(self):
        arr = Var("arr")
        init = (Let("arr", a, True), Assign(Index(arr, 0), 8), Assign(Index(arr, 1), 9))
        touch = Extern("touch", sig((("p", MutRef("a", A, need=At(0, Ready()))),), lifetimes=("a",)))
        body = (*init, Let("q", Reborrow(arr, At(0, Ready()))), Call("touch", (q,)))
        result = analyze(Program((touch,), sig((("a", Own(A)),)), body))
        end = result.point_at("return", "exit_value")
        self.assertTrue(result.proves_at(end, Compare("==", Index(arr, 1), 9)))
        self.assertFalse(result.proves_at(end, Compare("==", Index(arr, 0), 8)))

    def test_opaque_element_reference_can_come_from_any_delivered_index(self):
        mask = Arr("h", When(Compare("<", Var("h"), 2), Ready()))
        choose = Extern("choose", sig((("p", MutRef("a", A, need=mask)),), MutRef("a", INT), lifetimes=("a",)))
        for initial, lent in ((Borrow(a), {0, 1, 2, 3}), (Reborrow(a, mask), {0, 1})):
            for h in (0, 1, 2):
                with self.subTest(initial=initial, index=h):
                    body = (Let("a", Var("in"), True), Let("p", initial), Let("q", Call("choose", (p,))),
                            Assign(Index(a, h), 7), Assign(Deref(q), 9))
                    result = analyze(Program((choose,), sig((("in", Own(A)),)), body))
                    self.assertEqual(result.accepted, h not in lent, result.diagnostics)

    def test_extern_cannot_manufacture_a_new_index_permission(self):
        ref = MutRef("a", A)
        params = (("i", Own(INT, need=Ready("k"))), ("j", Own(INT, need=Ready("m"))),
                  ("p", replace(ref, need=At(k, Ready()))))
        f = Extern("select", sig(params, replace(ref, need=At(Var("m"), Ready())), lifetimes=("a",)))
        main = sig((("p", ref),), lifetimes=("a",))
        for v, ok in ((0, True), (1, False)):
            tree = Program((f,), main, (Let("i", 0), Let("j", v), Call("select", (i, j, p))))
            result = analyze(tree)
            self.assertEqual(result.accepted, ok, result.diagnostics)
            if not ok:
                self.assertEqual([(d.kind, d.phase) for d in result.diagnostics], [("contract", "call")])

    def test_ref_result_demand_uses_mutated_output_values(self):
        # A callee can change field .0 from 0 to 1 before returning authority over that index.
        data = Pair(INT, A)
        need = PairNode(Ready("idx"), At(Var("idx"), Ready()))
        f = Extern("pick", sig((("p", MutRef("a", data)),), MutRef("a", data, need=need),
                               ensures=(Compare("==", Var("idx"), 1),), lifetimes=("a",)))
        base = (Let("a", Var("in"), True), Assign(Field(a, 0), 0), Let("p", Borrow(a)), Let("q", Call("pick", (p,))))
        use = Assign(Index(Field(Deref(q), 1), 1), 4)
        main = sig((("in", Own(data)),))
        good = analyze(Program((f,), main, (*base, use)))
        self.assertTrue(good.accepted, good.diagnostics)
        self.assertTrue(good.proves_at(good.point_at("body[4]", "write"), Compare("==", Field(Deref(q), 0), 1)))
        self.assertFalse(analyze(Program((f,), main, (*base, Assign(Index(Field(Deref(q), 1), 0), 4)))).accepted)
        # Both indices were covered by the same original loan, even though the result grants only [1].
        for h in (0, 1):
            result = analyze(Program((f,), sig((("in", Own(data)),)), (*base, Assign(Index(Field(a, 1), h), 3), use)))
            self.assertEqual([(d.kind, d.site, d.loan) for d in result.diagnostics], [("borrow", "body[5]", "L0")])

    def test_zero_length_header_has_authority_and_a_return_source(self):
        zero = Array(INT, 0)
        ref = MutRef("a", zero)
        params = (("p", ref), ("in", Own(zero)))
        main = sig(params, ref, lifetimes=("a",))
        self.assertTrue(analyze(Program((), main, (), Borrow(Deref(p)))).accepted)
        local = Program((), main, (Let("a", Var("in"), True),), Borrow(a))
        self.assertEqual([d.kind for d in analyze(local).diagnostics], ["lifetime"])
        nav = MutRef("a", zero, need=Arr("h", Empty()))
        self.assertFalse(analyze(Program((), sig((("p", nav), ("new", Own(zero))), lifetimes=("a",)),
                                         (Assign(Deref(p), Var("new")),))).accepted)

    def test_header_reclaim_revokes_every_reference_leaf_with_its_loan(self):
        main = sig((("in", Own(A)),))
        for initial, ok in ((Borrow(a), False), (Reborrow(a, At(0, Ready())), True)):
            base = (Let("a", Var("in"), True), Let("p", initial), Let("n", Len(a)))
            result = analyze(Program((), main, (*base, Assign(Index(Deref(p), 0), 7))))
            self.assertEqual(result.accepted, ok, result.diagnostics)
            pt = result.point_at("body[2]", "eval")
            self.assertEqual(result.slot_at(pt, "a").header.blocked_by, set() if ok else {"L0"})
            self.assertEqual(result.slot_at(pt, "a").index_at(0).blocked_by, {"L0"})
            self.assertFalse(analyze(Program((), main, (*base, Let("again", Len(Deref(p)))))).accepted)

    def test_array_header_and_whole_block_refill(self):
        data = Array(Pair(INT, INT), 2)
        mode = Own(data, need=Arr("h", Empty()))
        params = (("in", mode), ("new", Own(data.element)))
        base = (Let("a", Var("in"), True),)
        bad = Assign(Field(Index(a, 1), 0), 8)
        self.assertFalse(analyze(Program((), sig(params), (*base, bad))).accepted)
        self.assertTrue(analyze(Program((), sig(params), (*base, Assign(Index(a, 1), Var("new")), bad))).accepted)

    def test_normal_successor_excludes_bounds_failure(self):
        body = (Let("a", Var("in"), True), Assign(Index(a, i), 4),
                If(Compare("<", i, 0), (Let("again", Var("in")),)))
        result = analyze(Program((), sig((("in", Own(A)), ("i", Own(INT)))), body))
        self.assertTrue(result.accepted)
        self.assertNotIn(result.point_at("body[2].then[0]", "eval"), result.nodes)

    def test_array_prefix_loop_checks_an_inductive_demand(self):
        data = Pair(INT, A)
        def suffix(cursor):
            return PairNode(Ready(cursor), Arr("h", When(Compare("<=", Var(cursor), Var("h")), Ready()), header=True))
        advance = Extern("advance", sig((("st", Own(data, need=suffix("p"))),), Own(data, need=suffix("q")),
                         requires=(Compare("<=", 0, p), Compare("<", p, 4)), ensures=(Compare("==", q, Add(p, 1)),)))
        start = Own(data, need=PairNode(Ready("start"), Full()))
        end = Own(data, need=PairNode(Ready("end"), Empty()))
        main = sig((("in", start),), end, requires=(Compare("==", Var("start"), 0),),
                   ensures=(Compare("==", Var("end"), 4),))
        st = Var("st")
        inv = LoopInvariant((("st", suffix("p")),), (Compare("<=", 0, p), Compare("<=", p, 4)))
        def tree(invariant):
            loop = While(Compare("<", Field(st, 0), 4), (Assign(st, Call("advance", (st,))),), invariant)
            return Program((advance,), main, (Let("st", Var("in"), True), loop), st)
        good = analyze(tree(inv))
        self.assertTrue(good.accepted, good.diagnostics)
        wrong = analyze(tree(replace(inv, conditions=(Compare("==", p, 0),))))
        self.assertIn("invariant", {d.kind for d in wrong.diagnostics})
        wrong_entry = analyze(tree(replace(inv, conditions=(Compare("<", 0, p),))))
        self.assertIn("invariant", {d.kind for d in wrong_entry.diagnostics})
