import unittest

from z3 import Ints, Solver, sat, unsat


class Z3EnvironmentTests(unittest.TestCase):
    def test_strict_order_excludes_equal_indices(self):
        i, j = Ints("i j")
        solver = Solver()
        solver.add(i < j, i == j)
        self.assertEqual(solver.check(), unsat)

    def test_nonstrict_order_allows_equal_indices(self):
        i, j = Ints("i j")
        solver = Solver()
        solver.add(i <= j, i == j)
        self.assertEqual(solver.check(), sat)
