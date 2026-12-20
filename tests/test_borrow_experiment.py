import unittest

from experiments.borrow_check import cases, compare
from experiments.concrete import StepLimit, Violation, check_execution


class BorrowExperimentTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        suite = list(cases())
        cls.cases = {c.name: c for c in suite}
        if len(cls.cases) != len(suite):
            raise AssertionError("each generated program needs a unique replay name")

    def test_dynamic_borrows_scope_and_storage_lifetime(self):
        checks = (
            ("loop-reissue-after-x", (1,), None), ("loop-reissue-after-x", (2,), "borrow"),
            ("loop-reissue-before-x", (2,), None), ("loop-storage-same", (2,), "borrow"),
            ("loop-storage-distinct", (2,), None), ("scope-owner-expires", (0,), "borrow"),
            ("scope-parent-expires", (0,), None), ("return-local", (4, 4), "lifetime"),
            ("return-other", (4, 4), "lifetime"), ("return-reborrow", (4, 4), None),
            ("pair-direct-00-01", (((2, 3), 5),), None), ("pair-direct-00-00", (((2, 3), 5),), "borrow"),
        )
        for name, args, expected in checks:
            with self.subTest(name=name, args=args):
                if expected is None:
                    check_execution(self.cases[name].tree, args)
                else:
                    with self.assertRaises(Violation) as error:
                        check_execution(self.cases[name].tree, args)
                    self.assertEqual(error.exception.kind, expected)

    def test_two_comparisons_count_programs_and_concrete_inputs_separately(self):
        suite = [self.cases[n] for n in ("snapshot-y", "return-input", "return-other")]
        result = compare(suite)
        self.assertEqual(result.programs, {(False, True): 1, (True, True): 1, (False, False): 1})
        self.assertEqual(result.executions, {(True, "completed"): 5, (False, "violation"): 1})
        self.assertFalse(result.precision or result.soundness or result.unfinished)

    def test_prophecy_preserves_the_last_write_without_hiding_invalid_borrows(self):
        for name, accepted, violations in (
            ("prophecy-guard-unreachable", True, 0), ("prophecy-guard-reachable", False, 1),
            ("array-prophecy-distinct", True, 0), ("array-prophecy-overlap", False, 2),
        ):
            with self.subTest(name=name):
                result = compare((self.cases[name],))
                self.assertEqual(result.programs, {(False, accepted): 1})
                self.assertEqual(result.executions[accepted, "completed"], 2 - violations)
                self.assertEqual(result.executions[accepted, "violation"], violations)
                self.assertFalse(result.soundness or result.unfinished)

    def test_budget_exhaustion_is_reported_separately(self):
        sample = self.cases["return-input"]
        with self.assertRaises(StepLimit):
            check_execution(sample.tree, sample.inputs[0], max_steps=1)
        result = compare((sample,), max_steps=1)
        self.assertEqual(result.executions, {(True, "step limit"): 1})
        self.assertEqual(len(result.unfinished), 1)
