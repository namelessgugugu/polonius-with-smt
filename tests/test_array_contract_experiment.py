from dataclasses import replace
import unittest

from frontend import lab_ast as a
from experiments.borrow_check import compare
from experiments.cases import Implementation, array_cases, contract_cases
from experiments.concrete import BadExtern, Body, BoundsExit, OutsideDomain, Violation, check_execution
from experiments.concrete_views import ArrayData, allocate, cells, select, supplies_subobject
from state_analysis import analyze


class ArrayContractExperimentTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cases = {c.name: c for c in (*array_cases(), *contract_cases())}

    def execute(self, name, args, implementation=None):
        case = self.cases[name]
        choices = {m.name: m.bodies for m in case.implementations}
        bodies = choices[implementation] if implementation else next(iter(choices.values()), {})
        return check_execution(case.tree, args, bodies=bodies)

    def test_actual_indices_and_bounds_have_distinct_outcomes(self):
        data = (4, 5, 6)
        self.execute("array-indices-3-all", (data, 0, 2))
        with self.assertRaisesRegex(Violation, "borrow"):
            self.execute("array-indices-3-all", (data, 1, 1))
        for i in (-1, 3):
            with self.assertRaises(BoundsExit):
                self.execute("array-indices-3-all", (data, i, 0))
        self.execute("array-index-snapshot-raw", ((4, 5), 0))
        with self.assertRaisesRegex(Violation, "borrow"):
            self.execute("array-index-snapshot-raw", ((4, 5), 1))

    def test_loop_reissues_and_nested_subobjects(self):
        self.execute("array-loop-same", ((2, 4), 1))
        with self.assertRaisesRegex(Violation, "borrow"):
            self.execute("array-loop-same", ((2, 4), 2))
        self.execute("array-loop-distinct", ((2, 4), 2))
        self.execute("array-loop-reclaim-first", ((2, 4), 2))
        data = ((1, (2, 3)), (4, (5, 6)))
        for case in ("array-nested-row", "array-nested-field"):
            self.execute(case, (data, 1, 1))
        with self.assertRaisesRegex(Violation, "borrow"):
            self.execute("array-nested-column", (data, 1, 1))
        self.execute("array-refill-whole", (((1, 2), (3, 4)), (8, 9)))
        with self.assertRaisesRegex(Violation, "absent container"):
            self.execute("array-refill-field", (((1, 2), (3, 4)), (8, 9)))

    def test_header_is_real_storage_even_when_length_is_zero(self):
        self.execute("array-empty-header-input", ((), ()))
        with self.assertRaisesRegex(Violation, "lifetime"):
            self.execute("array-empty-header-local", ((), ()))
        self.execute("array-header-element-only", ((4, 5),))
        with self.assertRaisesRegex(Violation, "permission"):
            self.execute("array-header-missing", ((4, 5),))
        result = compare((self.cases["array-header-full"],))
        self.assertEqual(result.programs, {(True, False): 1})
        self.assertEqual(result.executions, {(False, "violation"): 1})
        self.assertEqual(len(result.extended_differences), 1)

    def test_main_domain_extern_precondition_and_index_demand(self):
        with self.assertRaises(OutsideDomain):
            self.execute("extern-inc-domain", (-1,))
        with self.assertRaisesRegex(Violation, "precondition"):
            self.execute("extern-inc-unguarded", (-1,))
        with self.assertRaisesRegex(Violation, "postcondition"):
            self.execute("extern-inc-wrong-post", (0,))
        self.execute("extern-demand-index", (2, (1, 2, 3)))
        for i in (-1, 3):
            with self.assertRaisesRegex(Violation, "requested index"):
                self.execute("extern-demand-index", (i, (1, 2, 3)))
        for name in ("extern-arguments-child-first", "extern-arguments-parent-first"):
            with self.assertRaisesRegex(Violation, "borrow"):
                self.execute(name, ())

    def test_same_caller_and_input_with_different_valid_externs(self):
        args = ((1, 2, 3),)
        for model, hit, safe in (("first", 0, 1), ("second", 1, 0)):
            with self.subTest(model=model):
                with self.assertRaisesRegex(Violation, "borrow"):
                    self.execute(f"extern-choose-write-{hit}", args, model)
                self.execute(f"extern-choose-write-{safe}", args, model)
                self.execute("extern-choose-write-2", args, model)
        for model in ("set-0", "set-1"):
            self.execute("extern-post-index-returned", ((0, (5, 6)),), model)
        with self.assertRaisesRegex(Violation, "missing requested subtree"):
            self.execute("extern-post-index-constant", ((0, (5, 6)),), "set-1")

    def test_quantified_old_values_and_undefined_nested_snapshots(self):
        self.execute("extern-suffix", ((2, 5, 8),))
        with self.assertRaisesRegex(Violation, "undefined snapshot"):
            self.execute("extern-undefined-snapshot", ((2, 5, 8),))
        self.execute("extern-diagonal", (((1, 2), (3, 4)),))
        with self.assertRaisesRegex(Violation, "undefined snapshot"):
            self.execute("extern-off-diagonal", (((1, 2), (3, 4)),))

        # The callee changes a granted, captured slot; its old integer must survive this write.
        case = self.cases["extern-suffix"]
        body = case.implementations[0].bodies["edit"]
        bad = replace(body, statements=(*body.statements, a.Assign(a.Index(a.Var("arr"), 1), 99)))
        with self.assertRaisesRegex(BadExtern, "postcondition"):
            check_execution(case.tree, ((2, 5, 8),), bodies={"edit": bad})
        mutant = replace(case, inputs=(((2, 5, 8),),), implementations=(Implementation("bad", {"edit": bad}),))
        result = compare((mutant,))
        self.assertEqual(result.executions, {(True, "broken extern"): 1})
        self.assertTrue(result.broken_externs)
        self.assertFalse(result.soundness)

    def test_bad_extern_cannot_write_hidden_indices_or_switch_input_lifetimes(self):
        case = self.cases["extern-pick-disjoint"]
        good = case.implementations[0].bodies["pick"]
        bad = replace(good, statements=(a.Assign(a.Index(a.Deref(a.Var("p")), 1), 9),))
        with self.assertRaisesRegex(BadExtern, "permission"):
            check_execution(case.tree, ((7, 8, 9), 0, 1), bodies={"pick": bad})
        case = self.cases["extern-return-lifetime"]
        with self.assertRaisesRegex(BadExtern, "lifetime"):
            check_execution(case.tree, ((3, 3, 3),), bodies={"choose": Body(returns=a.Var("q"))})
        case = self.cases["extern-suffix"]
        with self.assertRaisesRegex(BadExtern, "declared data shape"):
            check_execution(case.tree, ((7, 8, 9),), bodies={"edit": Body(returns=0)})

    def test_return_comes_from_one_physical_subobject(self):
        grid = allocate(a.Array(a.Array(a.IntType(), 2), 2), ((7, 7), (7, 7)))
        left, right = grid.items
        self.assertTrue(supplies_subobject(grid, ArrayData([None, right.items[1]], None)))
        self.assertFalse(supplies_subobject(grid, ArrayData([left.items[0], right.items[1]], None)))
        self.assertFalse(supplies_subobject(grid, right.header))

    def test_pair_field_can_read_a_later_array_elements_snapshot(self):
        integer = a.IntType()
        data = a.Array(a.Pair(integer, integer), 2)
        later_left = a.Index(a.Var("xs"), 1)
        fields = a.PairNode(a.Ready("xs"), a.When(a.Compare("==", later_left, 0), a.Ready()))
        view = a.Own(data, need=a.Arr("h", fields))
        params = (a.Param("p", a.Own(data)),)
        p = a.Var("p")
        take = a.Extern("take", a.Signature((), (a.Param("arg", view),), None))
        returning = a.Program((), a.Signature((), params, view), (), p)
        calling = a.Program((take,), a.Signature((), params, None), (a.Call("take", (p,)),))
        for tree in (returning, calling):
            self.assertTrue(analyze(tree).accepted)
            for second in (0, 9):
                with self.subTest(boundary="return" if tree is returning else "call", second=second):
                    check_execution(tree, (((8, 3), (second, 4)),), bodies={"take": Body()})

        # With only xs[0] granted, the same read must still fail at the return.
        partial = a.When(a.Compare("==", a.Var("h"), 0), a.Ready("xs"))
        missing = replace(view, need=a.Arr("h", replace(fields, first=partial)))
        invalid = replace(returning, main=replace(returning.main, result=missing))
        self.assertFalse(analyze(invalid).accepted)
        with self.assertRaisesRegex(Violation, "undefined snapshot index 1"):
            check_execution(invalid, (((8, 3), (0, 4)),))

    def test_nested_array_snapshot_selects_only_the_requested_cells(self):
        integer = a.IntType()
        row = a.Pair(integer, a.Array(integer, 2))
        grid = allocate(a.Array(a.Array(row, 2), 2),
                        (((0, (10, 11)), (0, (20, 21))), ((1, (30, 31)), (0, (40, 41)))))
        column = a.Index(a.Index(a.Var("xs"), 1), 0)
        fields = a.PairNode(a.Ready("xs"), a.At(column, a.Ready("ys")))
        checked = set()
        delivered, captures = select(grid, a.Arr("r", a.Arr("c", fields)), {}, checked.add)
        self.assertEqual(captures["ys"], {0: {0: 11, 1: 21}, 1: {0: 31, 1: 41}})
        self.assertEqual(checked, set(cells(delivered)))
        for original_row, result_row in zip(grid.items, delivered.items, strict=True):
            for original, result in zip(original_row.items, result_row.items, strict=True):
                self.assertIs(result[0], original[0])
                self.assertIsNone(result[1].header)
                self.assertEqual(result[1].items, [None, original[1].items[1]])

    def test_repeated_extern_call_checks_each_index_and_postcondition(self):
        case = self.cases["extern-loop-cursor"]
        for n in (0, 1, 2):
            self.execute(case.name, ((3, 4), n))
        body = case.implementations[0].bodies["step"]
        i, delta = a.Var("i"), a.Var("delta")
        change = a.If(a.Compare("==", i, 1), (a.Assign(delta, 0),))
        bad = Body((*body.statements, a.Let("delta", 1, True), change), a.Add(i, delta))
        check_execution(case.tree, ((3, 4), 1), bodies={"step": bad})
        with self.assertRaisesRegex(BadExtern, "postcondition"):
            check_execution(case.tree, ((3, 4), 2), bodies={"step": bad})

    def test_each_linked_body_also_checks_against_its_standalone_signature(self):
        programs = {}
        for case in contract_cases():
            for impl in case.implementations:
                for ext in case.tree.externs:
                    body = impl.bodies[ext.name]
                    tree = a.Program((), ext.signature, body.statements, body.returns)
                    programs[tree] = (ext.name, impl.name)
        for tree, label in programs.items():
            with self.subTest(label=label):
                result = analyze(tree)
                self.assertTrue(result.accepted, result.diagnostics)
