import unittest

from baseline import lower as lower_naive
from frontend import lab_ast as a
from frontend.control_flow import ProgramError
from state_analysis import Engine
from state_analysis.loop_hints import value_hints
from state_analysis.refined_ir import lower


class LoopHintsTests(unittest.TestCase):
    def test_both_lowerings_identify_nested_while_headers_and_their_annotations(self):
        test = a.Compare("<", 0, 1)
        spec = a.LoopInvariant(())
        inner = a.While(test, (), invariant=spec)
        outer = a.While(test, (a.If(test, (inner,)),))
        tree = a.Program((), a.Signature((), (), None), (outer,))
        for build in (lower, lower_naive):
            graph = build(tree)
            self.assertEqual({graph.points[p].site: annotation for p, annotation in graph.loop_headers.items()},
                             {"body[0]": None, "body[0].while[0].then[0]": spec})
        with self.assertRaisesRegex(ProgramError, "invariants"):
            lower_naive(tree).require_naive_language()

    def test_dead_literals_after_loop_do_not_change_candidate_count(self):
        i, n = a.Var("i"), a.Var("n")
        sig = a.Signature((), (a.Param("n", a.Own(a.IntType())),), None)
        loop = a.While(a.Compare("<", i, n), (a.Assign(i, a.Add(i, 1)),))
        def counts(values):
            tail = tuple(a.Let(f"unused{j}", v) for j, v in enumerate(values))
            engine = Engine(a.Program((), sig, (a.Let("i", 0, True), loop, *tail)), 1500)
            result = engine.run()
            self.assertTrue(result.accepted, result.diagnostics)
            head = result.point_at("body[1]", "condition")
            return len(engine.candidates[head][1]), len(engine.loops[head])
        self.assertEqual(counts((0,) * 8), counts(range(101, 109)))

    def test_reaching_moves_exit_guards_and_shadowing(self):
        i, n, b, alias = map(a.Var, ("i", "n", "b", "alias"))
        own = a.Own(a.IntType())
        sig = a.Signature((), (a.Param("n", own), a.Param("b", own)), None)
        loop = a.While(a.Compare("<", i, n), (a.Assign(i, a.Add(i, 1)),))
        shadow = (a.Let("i", 881), a.If(a.Compare("<", i, 882), ()))
        yes = (loop, a.Let("alias", i), a.If(a.Compare("<", alias, 29), shadow))
        no = (a.Assign(i, 991), a.If(a.Compare("<", i, 992), ()))
        tree = a.Program((), sig, (a.Let("seed", 17), a.Let("i", a.Var("seed"), True),
                                  a.If(a.Compare("==", b, 0), yes, no)))
        cfg = lower(tree)
        head = next(k for k, p in cfg.points.items() if (p.site, p.phase) == ("body[2].then[0]", "condition"))
        bounds, guards = value_hints(cfg, head, sig, (cfg.points[head].bindings["i"].key,))
        self.assertEqual(bounds[cfg.points[head].bindings["i"].key], [0, 1, 17, 29])
        self.assertNotIn(a.Compare("<", i, 882), guards)

    def test_called_contract_and_result_snapshot_supply_exit_thresholds(self):
        typ = a.IntType()
        result = a.Own(typ, need=a.Ready("out"))
        sig = a.Signature((), (a.Param("n", a.Own(typ)),), result, ensures=(a.Compare("<=", a.Var("out"), 73),))
        def decl(name, bound):
            formal = a.Param("v", a.Own(typ, need=a.Ready("entry")))
            return a.Extern(name, a.Signature((), (formal,), a.Own(typ),
                                             requires=(a.Compare("<", a.Var("entry"), bound),)))
        i, n = a.Var("i"), a.Var("n")
        loop = a.While(a.Compare("<", i, n), (a.Assign(i, a.Add(i, 1)),))
        tree = a.Program((decl("called", 41), decl("unused", 93)), sig,
                         (a.Let("i", 0, True), loop, a.Let("out", a.Call("called", (i,)))), a.Var("out"))
        cfg = lower(tree)
        head = next(iter(cfg.conditions))
        bounds, _ = value_hints(cfg, head, sig, [b.key for b in cfg.points[head].bindings.values()])
        self.assertEqual(bounds[cfg.points[head].bindings["i"].key], [0, 1, 41, 73])
        self.assertEqual(bounds[cfg.points[head].bindings["n"].key], [0])
