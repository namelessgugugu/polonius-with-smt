"""Unit tests for the AST surface-syntax pretty-printer."""
import unittest

from demo import EXAMPLES, array, pair_split, partial_reborrow, take_at
from frontend.lab_ast import (
    Add, Arr, Array, Compare, Deref, Empty, Field, ForAllIndex, Index, IntType,
    LoopInvariant, MutRef, Own, Pair, PairNode, Param, Program, Ready, Signature, Sub, Var,
    When, While,
)
from frontend.pretty import format_node, format_predicate, format_program, format_term


class PrettyPrinterTests(unittest.TestCase):
    def test_all_demo_examples_format_cleanly(self):
        for name, spec in EXAMPLES.items():
            with self.subTest(case=name):
                rendered = format_program(spec.builder())
                self.assertIn("fn main", rendered)
                self.assertIn("return", rendered)

    def test_array_and_take_at_surface_syntax(self):
        array_text = format_program(array())
        self.assertIn("extern keep: for<'a> fn(p: &'a mut int) -> &'a mut int;", array_text)
        self.assertIn("let p = &mut a[i];", array_text)
        self.assertIn("*u = 1;", array_text)

        take_text = format_program(take_at())
        self.assertIn("a: own int[4] ~ At(k, Ready(x))", take_text)
        self.assertIn("requires 0 <= k, k < 4 ensures y == x;", take_text)
        self.assertIn("return result;", take_text)

    def test_pair_field_views_and_partial_reborrow(self):
        split_text = format_program(pair_split())
        self.assertIn("own pair<int, int> ~ Pair(Empty, Ready())", split_text)
        self.assertIn("own pair<int, int> ~ Pair(Ready(), Empty)", split_text)

        reborrow_text = format_program(partial_reborrow())
        self.assertIn("(*p).1 = 7;", reborrow_text)
        self.assertIn("reborrow(*p, Pair(Ready(), Empty))", reborrow_text)

    def test_precedence_and_advanced_contracts(self):
        i, j, k = map(Var, ("i", "j", "k"))
        self.assertEqual(format_term(Sub(i, Add(j, 1))), "i - (j + 1)")
        self.assertEqual(format_term(Sub(Add(i, j), 1)), "i + j - 1")
        self.assertEqual(format_term(Index(Deref(Var("r")), 0)), "(*r)[0]")
        self.assertEqual(format_term(Field(Deref(Var("r")), 1)), "(*r).1")

        node = Arr("h", When(Compare("<", Var("h"), 2), Ready("xs")), header=True, length="n")
        self.assertEqual(
            format_node(node),
            "Arr(h ↦ if h < 2 then Ready(xs) else Empty, header, length = n)",
        )
        quant = ForAllIndex("h", 1, 4, Compare("==", Index(Var("after"), Var("h")), Index(Var("before"), Var("h"))))
        self.assertEqual(format_predicate(quant), "forall h in [1, 4). after[h] == before[h]")

        integer = IntType()
        nested = Array(Pair(integer, Array(integer, 3)), 4)
        inv = LoopInvariant((("i", Ready("p")),), (Compare("<=", 0, Var("p")),))
        loop_prog = Program(
            (),
            Signature((), (Param("a", Own(nested)), Param("i", Own(IntType()))), None),
            (While(Compare("<", i, 4), (), inv),),
        )
        rendered = format_program(loop_prog)
        self.assertIn("array<pair<int, int[3]>, 4>", rendered)
        self.assertIn("while i < 4 invariant(i ~ Ready(p)) where 0 <= p {", rendered)


if __name__ == "__main__":
    unittest.main()
