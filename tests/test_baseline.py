import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from baseline import Facts, ProgramError, analyze, solve
from demo import affine, array, branch, guard, loop, reborrow_snapshot
from frontend.lab_ast import (
    Add, Array, Assign, Borrow, Call, Compare, Deref, Extern, Field, If, Index, IntType,
    Let, Len, MutRef, Own, Pair, Param, Program, Signature, Sub, Var, While,
)


x, y, r, s, p, q, b, i = map(Var, ("x", "y", "r", "s", "p", "q", "b", "i"))
INT = IntType()
R = MutRef("a", INT)
S = MutRef("b", INT)
DATA = Pair(INT, INT)
SETUP = (Let("x", 0, True), Let("y", 0, True), Let("r", Borrow(x), True))
PAIR_SETUP = (Let("pair", Var("input"), True),)
PAIR_PARAM = (Param("input", Own(DATA)),)
_exe_name = "polonius.exe" if os.name == "nt" else "polonius"
_local_oracle = (Path(__file__).resolve().parents[2] / ".work" / "polonius-baseline-ref"
                 / "upstream" / "target" / "debug" / _exe_name)
ORACLE = os.environ.get("POLONIUS_BIN") or (_local_oracle if _local_oracle.is_file() else None)


def program(body, params=(), externs=()):
    return Program(externs, Signature((), params, None), body)


def cases():
    # Expected errors are properties of the AST programs and are never supplied to the solver.
    yield "same guard", branch(), {"borrow"}
    yield "different guard", branch(True), {"borrow"}
    yield "back edge", loop(), {"borrow"}
    yield "safe back edge", loop(True), set()
    for borrow_first in (False, True):
        take, use_old = Let("s", Borrow(y)), Assign(Deref(r), 2)
        steps = (take, use_old) if borrow_first else (use_old, take)
        yield f"reissued loan still live {borrow_first}", program(SETUP + (
            Let("i", 0, True),
            While(Compare("<", i, b), (*steps, Assign(r, s), Assign(i, Add(i, 1)))),
        ), (Param("b", Own(INT)),)), {"borrow"} if borrow_first else set()
    yield "strict indices", array(), {"borrow"}
    yield "equal indices possible", array(False), {"borrow"}
    yield "last use", program(SETUP + (Assign(Deref(r), 2), Assign(x, 1))), set()
    yield "live at write", program(SETUP + (Assign(x, 1), Assign(Deref(r), 2))), {"borrow"}
    yield "live at read", program(SETUP + (Let("v", Sub(Add(x, 1), 3)), Assign(Deref(r), 2))), {"borrow"}
    yield "rebind", program(SETUP + (Assign(r, Borrow(y)), Assign(x, 1), Assign(Deref(r), 2))), set()
    moved = SETUP + (Let("s", r), Assign(r, Borrow(y)))
    yield "moved old origin survives", program(moved + (Assign(x, 1), Assign(Deref(s), 2), Assign(Deref(r), 3))), {"borrow"}
    yield "use after move", program(SETUP + (Let("s", r), Assign(Deref(r), 1))), {"move"}
    yield "move on one branch", program(SETUP + (
        If(Compare("==", b, 0), (Let("s", r),)), Assign(Deref(r), 1),
    ), (Param("b", Own(INT)),)), {"move"}
    yield "loop carried move", program(SETUP + (
        While(Compare("==", b, 0), (Let("s", r),)),
    ), (Param("b", Own(INT)),)), {"move"}

    obj = Var("pair")
    fields = PAIR_SETUP + (Let("p", Borrow(Field(obj, 0))),)
    yield "pair fields", program(fields + (
        Let("q", Borrow(Field(obj, 1))), Assign(Deref(p), 1), Assign(Deref(q), 2),
    ), PAIR_PARAM), set()
    yield "whole pair write", program(fields + (Assign(obj, Var("replacement")), Assign(Deref(p), 1)),
                                      PAIR_PARAM + (Param("replacement", Own(DATA)),)), {"borrow"}
    for whole in (False, True):
        formal = MutRef("a", DATA) if whole else R
        get_ref = Extern("get_ref", Signature(("a",), (Param("arg", formal),), R))
        yield f"extern borrows whole pair {whole}", program(PAIR_SETUP + (
            Let("p", Borrow(obj if whole else Field(obj, 0))), Let("q", Call("get_ref", (p,))),
            Assign(Field(obj, 1), 3), Assign(Deref(q), 1),
        ), PAIR_PARAM, (get_ref,)), {"borrow"} if whole else set()
    projected = PAIR_SETUP + (Let("p", Borrow(obj)), Let("q", Borrow(Field(Deref(p), 0))))
    for index in (0, 1):
        yield f"reborrow field {index}", program(projected + (
            Assign(Field(Deref(p), index), 3), Assign(Deref(q), 1),
        ), PAIR_PARAM), {"borrow"} if index == 0 else set()
    reborrow = SETUP + (Let("s", Borrow(Deref(r))), Assign(r, Borrow(y)))
    yield "reborrow survives handle overwrite", program(reborrow + (Assign(x, 1), Assign(Deref(s), 2))), {"borrow"}
    yield "parent rebound to new storage", program(reborrow + (Assign(Deref(r), 1), Assign(Deref(s), 2))), set()
    yield "reborrow into same handle", program(SETUP + (Assign(r, Borrow(Deref(r))), Assign(Deref(r), 1))), set()
    yield "move parent with live child", program(SETUP + (
        Let("s", Borrow(Deref(r))), Let("q", r), Assign(Deref(s), 2),
    )), {"borrow"}
    yield "dead block local", program(SETUP + (
        If(Compare("==", b, 0), (Let("tmp", 0, True), Assign(r, Borrow(Var("tmp"))))),
        Assign(Deref(r), 2),
    ), (Param("b", Own(INT)),)), {"borrow"}
    yield "shadowed storage", program(SETUP + (
        Let("x", 3, True), Assign(x, 1), Assign(Deref(r), 2),
    )), set()

    for shared in (False, True):
        choose = Extern("choose", Signature(
            ("a",) if shared else ("a", "b"), (Param("p", R), Param("q", R if shared else S)), R,
        ))
        yield f"call shared lifetime {shared}", program(SETUP + (
            Let("q", Borrow(y)), Let("s", Call("choose", (r, q))),
            Assign(y, 1), Assign(Deref(s), 2),
        ), externs=(choose,)), {"borrow"} if shared else set()
    consume = Extern("f", Signature(("a",), (Param("ref", R), Param("data", Own(INT))), None))
    yield "first argument live through call", program(SETUP + (Call("f", (r, x)),), externs=(consume,)), {"borrow"}
    two = Extern("f", Signature(("a",), (Param("p", R), Param("q", R)), None))
    yield "duplicate moved argument", program(SETUP + (Call("f", (r, r)),), externs=(two,)), {"move"}
    sig = Signature(("a", "b"), (Param("p", R), Param("q", S)), R)
    yield "return from declared input", Program((), sig, (), Borrow(Deref(p))), set()
    yield "wrong returned lifetime", Program((), sig, (), q), {"lifetime"}
    yield "local escape at return", Program((), sig, (Let("x", 1, True),), Borrow(x)), {"borrow"}
    arr = Var("a")
    yield "distinct literal subscripts", program((
        Let("a", Var("input"), True), Let("p", Borrow(Index(arr, 0))),
        Let("q", Borrow(Index(arr, 1))), Assign(Deref(p), 2), Assign(Deref(q), 3),
    ), (Param("input", Own(Array(INT, 2))),)), {"borrow"}
    yield "snapshot conservative after index update", program((
        Let("a", Var("input"), True), Let("i", 0, True), Let("p", Borrow(Index(arr, i))),
        Assign(i, 1), If(Compare("<", i, Len(arr)), (Assign(Index(arr, 0), 1),)),
        Assign(Deref(p), 2),
    ), (Param("input", Own(Array(INT, 2))),)), {"borrow"}

    for data in (INT, DATA, Array(INT, 4)):
        yield f"whole move twice {data}", program((Let("v", x), Let("w", x)), (Param("x", Own(data)),)), {"move"}
    yield "integer addition consumes", program((Let("x", 1), Let("y", Add(x, 0)), Let("z", x))), {"move"}
    yield "two moves in one expression", program((Let("x", 1), Let("y", Add(x, Sub(3, x))))), {"move"}
    two_ints = Extern("f", Signature((), (Param("a", Own(INT)), Param("b", Own(INT))), None))
    yield "two moves in one call", program((Let("x", 1), Call("f", (x, x))), externs=(two_ints,)), {"move"}
    yield "consume and refill", program((Let("x", 1, True), Assign(x, x), Assign(x, Add(x, 1)), Let("y", x))), set()
    yield "observe many times", program((Let("x", 1), If(Compare("==", Add(x, x), 2), ()), Let("y", x))), set()
    yield "moved guard", program((Let("x", 1), Let("y", x), If(Compare("==", x, 1), ()))), {"move"}
    yield "moved index", program((Let("i", 0), Let("j", i), If(Compare("==", Index(arr, i), 0), ())),
                                 (Param("a", Own(Array(INT, 2))),)), {"move"}
    yield "moved length", program((Let("b", arr), Let("n", Len(arr))), (Param("a", Own(Array(INT, 2))),)), {"move"}
    yield "moved borrow", program((Let("x", 1, True), Let("y", x), Let("r", Borrow(x)))), {"move"}
    yield "write field of empty pair", program(PAIR_SETUP + (Let("v", obj), Assign(Field(obj, 1), 4)), PAIR_PARAM), {"move"}
    yield "refill array before writing element", program((
        Let("a", x, True), Let("b", arr), Assign(arr, Var("b")), Assign(Index(arr, 0), 9),
    ), (Param("x", Own(Array(INT, 2))),)), set()
    yield "return empty integer", Program((), Signature((), (), Own(INT)), (Let("x", 1), Let("y", x)), x), {"move"}
    yield "discard unused values", program((Let("x", 4), Let("y", 5))), set()
    yield "moved reference retains loan", affine(), set()
    yield "impossible conflict arm", guard(), {"borrow"}
    yield "possible conflict arm", guard(False), {"borrow"}
    yield "rebound parent and independent child", reborrow_snapshot(), {"borrow"}


class BaselineTests(unittest.TestCase):
    def test_demo_facts_require_baseline_and_include_the_full_cfg(self):
        project = Path(__file__).resolve().parents[1]
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp) / "facts"
            command = [sys.executable, "-m", "demo", "guard", "--facts", str(directory)]
            refined = subprocess.run(command, cwd=project, capture_output=True, timeout=30)
            self.assertEqual(refined.returncode, 2)
            self.assertIn(b"--facts requires --engine baseline", refined.stderr)
            self.assertFalse(directory.exists())

            subprocess.run([*command, "--engine", "baseline"], cwd=project, check=True, capture_output=True, timeout=30)
            rows = (directory / "cfg_edge.facts").read_text(encoding="utf8").splitlines()
            self.assertEqual({tuple(row.split()) for row in rows}, analyze(guard()).lowered.edges)

    def test_loan_and_subset_facts_at_an_isolated_point(self):
        facts = Facts(
            universal_region={"U", "V"},
            var_used_at={("x", "P0")}, use_of_var_derefs_origin={("x", "b")},
            subset_base={("a", "b", "P0"), ("U", "V", "P0")},
            loan_issued_at={("a", "L", "P0")}, loan_invalidated_at={("P0", "L")},
        )
        result = solve(facts)
        self.assertEqual(result.origin_live_on_entry, {("P0", "b")})
        self.assertEqual(result.origin_contains_loan_at, {("P0", "a", "L"), ("P0", "b", "L")})
        self.assertEqual(result.loan_live_at, {("P0", "L")})
        self.assertEqual(result.errors, {("P0", "L")})
        self.assertEqual(result.subset_errors, {("P0", "U", "V")})

    def test_return_source_requires_an_existing_subobject(self):
        empty_array = Array(INT, 0)

        def declaration(source, result):
            sig = Signature(("a",), (Param("p", MutRef("a", source)),), MutRef("a", result))
            return program((), externs=(Extern("select", sig),))

        for source in (empty_array, Pair(empty_array, empty_array)):
            with self.subTest(source=source), self.assertRaisesRegex(ProgramError, "no compatible input"):
                analyze(declaration(source, INT))
        for source, result in ((empty_array, empty_array), (Pair(empty_array, INT), INT), (Array(INT, 1), INT)):
            with self.subTest(source=source, result=result):
                self.assertTrue(analyze(declaration(source, result)).accepted)

    def test_array_calls_check_element_type_and_length(self):
        def example(actual, formal):
            field = Field(Var("record"), 0)
            pick = Extern("pick", Signature(("a",), (Param("p", MutRef("a", formal)),), R))
            main = Signature((), (Param("arg", Own(Pair(actual, INT))),), Own(Pair(formal, INT)))
            return Program((pick,), main, (
                Let("record", Var("arg"), True), Let("size", Len(field)),
                Let("arr", Borrow(field)), Let("item", Call("pick", (Var("arr"),))),
                Assign(Deref(Var("item")), 5), Assign(Index(field, 0), 6),
            ), Var("record"))

        array = Array(INT, 2)
        result = analyze(example(array, Array(INT, 2)))
        self.assertTrue(result.accepted, result.diagnostics)
        for unsupported in (Array(DATA, 2), Array(array, 2)):
            with self.subTest(data=unsupported), self.assertRaises(ProgramError):
                analyze(program((), (Param("arg", Own(unsupported)),)))
        with self.assertRaises(ProgramError):
            analyze(example(array, Array(INT, 3)))

    def test_programs(self):
        for name, tree, expected in cases():
            with self.subTest(name=name):
                result = analyze(tree)
                self.assertEqual({d.kind for d in result.diagnostics}, expected, result.diagnostics)
                self.assertEqual(result.accepted, not expected)

    def test_branch_diagnostics_and_origins(self):
        result = analyze(branch())
        self.assertEqual(result.loans_at(result.point_at("body[4]", "condition"), "r"), {"L0", "L1"})
        self.assertEqual(
            [(d.site, d.phase, d.loan) for d in result.diagnostics],
            [("body[4].then[0]", "write", "L0"), ("body[4].else[0]", "write", "L1")],
        )
        self.assertEqual({loan.place for loan in result.lowered.loans.values()}, {x, y})
        self.assertEqual(len(result.lowered.guards), 4)

    def test_loop_diagnostic_identifies_later_loan(self):
        result = analyze(loop())
        self.assertEqual([(d.site, d.loan) for d in result.diagnostics], [("body[4].while[0]", "L1")])
        self.assertEqual(result.lowered.loans["L1"].site, "body[4].while[2]")
        self.assertEqual(result.loans_at(result.point_at("body[4]", "condition"), "r"), {"L0", "L1"})

    def test_two_dynamic_instances_of_one_loan_site(self):
        tree = next(tree for name, tree, _ in cases() if name == "reissued loan still live True")
        result = analyze(tree)
        self.assertEqual([(d.site, d.phase, d.loan) for d in result.diagnostics],
                         [("body[4].while[0]", "eval", "L1")])
        self.assertEqual(result.lowered.loans["L1"].site, result.diagnostics[0].site)

    def test_return_and_move_diagnostics(self):
        examples = {name: tree for name, tree, _ in cases()}
        result = analyze(examples["wrong returned lifetime"])
        self.assertIn((result.point_at("return", "exit_value"), "U1", "U0"), result.output.subset_errors)
        result = analyze(examples["duplicate moved argument"])
        self.assertEqual([(d.site, d.phase) for d in result.diagnostics], [("body[3]", "arg[1]")])

    def test_ast_occurrences_and_scopes(self):
        repeated = Borrow(x)
        result = analyze(program((Let("x", 1, True), Let("r", repeated),
                                  Let("x", 2, True), Let("s", repeated), Assign(Deref(r), 1))))
        self.assertTrue(result.accepted)
        self.assertEqual(len({v.path.root for v in result.lowered.loans.values()}), 2)

    def test_ill_typed_input(self):
        for tree in (
            program((Assign(x, 3),)),
            program((Let("x", 0), Let("r", Borrow(x)))),
            program((Let("x", 1, True), Assign(x, Borrow(x)))),
            program((Call("unknown", ()),)),
            Program((), Signature((), (), Own(INT)), ()),
            Program((Extern("f", Signature((), (), Own(INT))),), Signature((), (), Own(INT)), (), Call("f", ())),
            Program((), Signature(("a",), (), R), (Let("x", 1, True),), Borrow(x)),
            program((), (Param("bad", Own(Pair(R, INT))),)),
        ):
            with self.subTest(tree=tree), self.assertRaises(ProgramError):
                analyze(tree)

    def test_only_whole_bindings_can_be_moved(self):
        for rhs in (Deref(r), Add(Deref(r), 0), Field(Var("pair"), 0), Index(Var("a"), 0)):
            params = PAIR_PARAM + (Param("a", Own(Array(INT, 2))),)
            with self.subTest(rhs=rhs), self.assertRaisesRegex(ProgramError, "whole binding"):
                analyze(program(SETUP + PAIR_SETUP + (Let("v", rhs),), params))
        with self.assertRaisesRegex(ProgramError, "immutable"):
            analyze(program((Let("x", 1), Let("y", x), Assign(x, 2))))

    @unittest.skipUnless(ORACLE, "set POLONIUS_BIN to run upstream Naive")
    def test_upstream_naive_on_identical_facts(self):
        executable = Path(ORACLE).resolve()
        # Both engines see exactly the same input. Compare the intermediate relations too.
        tables = ("errors", "move_errors", "subset_errors", "loan_live_at",
                  "origin_live_on_entry", "origin_contains_loan_at")
        with tempfile.TemporaryDirectory() as tmp:
            inputs, outputs = Path(tmp) / "input", Path(tmp) / "output"
            for name, tree, _ in cases():
                with self.subTest(name=name):
                    result = analyze(tree)
                    result.lowered.facts.write(inputs)
                    subprocess.run([executable, "-a", "Naive", "--show-tuples", "-v", "-o", outputs, inputs],
                                   check=True, capture_output=True, timeout=30)
                    for table in tables:
                        rows = (outputs / f"{table}.facts").read_text(encoding="utf8").splitlines()
                        upstream = {tuple(row.split()) for row in rows}
                        self.assertEqual(getattr(result.output, table), upstream, table)
