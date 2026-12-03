"""Run the same example with Polonius or the symbolic-state checker."""

import argparse
from pathlib import Path

from frontend.control_flow import ProgramError
from frontend.lab_ast import (
    Add, Assign, Borrow, Call, Compare, Deref, Extern, Field, If, Index, IntArray, IntType,
    Len, Let, MutRef, Own, Pair, Param, Program, Signature, Sub, Var, While,
    At, Empty, PairNode, Ready, Reborrow,
)


def affine() -> Program:
    x, r, s = map(Var, ("x", "r", "s"))
    return Program((), Signature((), (), None), (
        Let("x", 4, True), Let("r", Borrow(x)), Let("s", r),
        Assign(Deref(s), 6), Let("y", x),
    ))


def guard(safe: bool = True) -> Program:
    x, r, n = map(Var, ("x", "r", "n"))
    return Program((), Signature((), (Param("n", Own(IntType())),), None), (
        Let("x", 0, True), Let("r", Borrow(x)),
        If(Compare("<=", 0, n), (
            Assign(Deref(r), Add(n, 1) if safe else Sub(n, 1)),
            If(Compare("<", 0, Deref(r)), (), (Assign(x, 8),)),
            Assign(Deref(r), 9),
        )),
    ))


def reborrow_snapshot() -> Program:
    a, b, x, y, r, s = map(Var, ("a", "b", "x", "y", "r", "s"))
    params = (Param("a", Own(IntType())), Param("b", Own(IntType())))
    return Program((), Signature((), params, None), (
        Let("x", 0, True), Let("y", 0, True), Let("r", Borrow(x), True),
        Let("s", Borrow(Deref(r))),
        If(Compare("==", a, 0), (Assign(r, Borrow(y)),)),
        If(Compare("==", b, 0), (Assign(Deref(r), 1),), (Assign(y, 2), Assign(Deref(s), 3))),
    ))


def pair_split() -> Program:
    data = Pair(IntType(), IntType())
    left, right = Own(data, {(0,)}), Own(data, {(1,)})
    take_right = Extern("take_right", Signature((), (Param("right", right),), None))
    both = Extern("both", Signature((), (Param("left", left), Param("right", right)), None))
    p, r = Var("p"), Var("r")
    return Program((take_right, both), Signature((), (Param("input", Own(data)),), None), (
        Let("p", Var("input"), True), Let("r", Borrow(Field(p, 0))),
        Call("take_right", (p,)), Assign(Deref(r), 3), Assign(Field(p, 1), 4),
        Call("both", (p, p)),
    ))


def partial_reborrow() -> Program:
    data = Pair(IntType(), IntType())
    left = PairNode(Ready(), Empty())
    f = Extern("touch_left", Signature(("a",), (Param("s", MutRef("a", data, need=left)),), None))
    p, q = Var("p"), Var("q")
    return Program((f,), Signature(("a",), (Param("p", MutRef("a", data)),), None), (
        Assign(Field(Deref(p), 1), 7), Let("q", Reborrow(Deref(p), left)), Call("touch_left", (q,)),
        If(Compare("!=", Field(Deref(p), 1), 7), (Call("touch_left", (q,)),)),
        Assign(Field(Deref(p), 0), 3),
    ))


def return_left(narrow: bool = False) -> Program:
    data = Pair(IntType(), IntType())
    left = PairNode(Ready(), Empty())
    first = Extern("first", Signature(("a",), (Param("r", MutRef("a", data, need=left)),), MutRef("a", IntType())))
    p, r, s = map(Var, ("p", "r", "s"))
    initial = Reborrow(p, left) if narrow else Borrow(p)
    return Program((first,), Signature((), (Param("input", Own(data)),), None), (
        Let("p", Var("input"), True), Let("r", initial), Let("s", Call("first", (r,))),
        Assign(Field(p, 1), 7), Assign(Deref(s), 3),
    ))


def take_at() -> Program:
    data = IntArray(4)
    k, x, y, i = map(Var, ("k", "x", "y", "i"))
    selected = Own(data, need=At(k, Ready("x")))
    integer = Own(IntType(), need=Ready("k"))
    bounds = (Compare("<=", 0, k), Compare("<", k, 4))
    take = Extern("take_at", Signature((), (Param("i", integer), Param("a", selected)),
                  Own(IntType(), need=Ready("y")), bounds, (Compare("==", y, x),)))
    main = Signature((), (Param("i", integer), Param("input", Own(data))), Own(IntType(), need=Ready("y")),
                     bounds, (Compare("==", y, 40),))
    arr = Var("a")
    return Program((take,), main, (Let("a", Var("input"), True), Assign(Index(arr, i), 40),
                                   Let("result", Call("take_at", (i, arr)))), Var("result"))


def branch(independent: bool = False) -> Program:
    x, y, r, b, c = map(Var, ("x", "y", "r", "b", "c"))
    params = (Param("b", Own(IntType())),)
    if independent:
        params += (Param("c", Own(IntType())),)
    return Program((), Signature((), params, None), (
        Let("x", 0, True), Let("y", 0, True), Let("r", Borrow(y), True),
        If(Compare("!=", b, 0), (Assign(r, Borrow(x)),)),
        If(Compare("!=", c if independent else b, 0), (Assign(y, 1),), (Assign(x, 1),)),
        Assign(Deref(r), 2),
    ))


def loop(safe: bool = False) -> Program:
    x, y, r, i, n = map(Var, ("x", "y", "r", "i", "n"))
    return Program((), Signature((), (Param("n", Own(IntType())),), None), (
        Let("x", 0, True), Let("y", 0, True), Let("r", Borrow(x), True), Let("i", 0, True),
        While(Compare("<", i, n), (
            Assign(y, 1), Assign(Deref(r), 2),
            Assign(r, Borrow(x if safe else y)), Assign(i, Add(i, 1)),
        )),
    ))


def array(strict: bool = True) -> Program:
    a, i, k, j, p, q, u = map(Var, ("a", "i", "k", "j", "p", "q", "u"))
    ref = MutRef("a", IntType())
    keep = Extern("keep", Signature(("a",), (Param("p", ref),), ref))
    params = (Param("input", Own(IntArray(4))),) + tuple(Param(v.name, Own(IntType())) for v in (i, k, j))
    body = (
        Let("p", Borrow(Index(a, i))), Let("u", Call("keep", (p,))),
        Let("q", Borrow(Index(a, j))), Assign(Deref(u), 1), Assign(Deref(q), 2),
    )
    for guard in reversed((Compare("<=", 0, i), Compare("<" if strict else "<=", i, k),
                           Compare("<=", k, j), Compare("<", j, Len(a)))):
        body = (If(guard, body),)
    return Program((keep,), Signature((), params, None), (Let("a", Var("input"), True), *body))


def main() -> None:
    examples = {
        "branch": branch, "independent": lambda: branch(True),
        "loop": loop, "safe-loop": lambda: loop(True),
        "array": array, "equal-index": lambda: array(False),
        "affine": affine, "guard": guard, "guard-conflict": lambda: guard(False),
        "reborrow-snapshot": reborrow_snapshot,
        "pair-split": pair_split, "partial-reborrow": partial_reborrow, "take-at": take_at,
        "return-left": return_left, "return-left-narrow": lambda: return_left(True),
    }
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", nargs="?", choices=examples, default="branch")
    parser.add_argument("--engine", choices=("baseline", "refined"), default="refined")
    parser.add_argument("--facts", type=Path, help="export this program's facts for the upstream CLI")
    args = parser.parse_args()
    tree = examples[args.case]()
    try:
        if args.engine == "baseline":
            from baseline import analyze
            result = analyze(tree)
        else:
            from state_analysis import analyze as analyze_refined
            result = analyze_refined(tree)
        if args.facts:
            facts = result.lowered.facts if args.engine == "baseline" else result.reachable_facts()
            facts.write(args.facts)
    except ProgramError as error:
        parser.error(str(error))
    print(f"{args.case}: {'accepted' if result.accepted else 'rejected'}")
    for key, loan in result.lowered.loans.items():
        print(f"  {key} = &mut {result.lowered.describe_place(loan.path)} at {loan.site}")
    if args.case in ("branch", "independent", "loop", "safe-loop"):
        point = result.point_at("body[4]", "condition")
        print(f"  {point} condition: r -> {sorted(result.loans_at(point, 'r'))}")
    if args.engine != "baseline":
        if args.case == "affine":
            for site, phase in (("body[3]", "write"), ("body[4]", "define")):
                point = result.point_at(site, phase)
                slots = ", ".join(f"{v}: {result.slot_at(point, v).type_text}" for v in ("x", "r", "s"))
                print(f"  {point} {site} ({phase}): {slots.replace('†', 'dagger ')}")
        if args.case == "reborrow-snapshot":
            point = result.point_at("body[4]", "join")
            for name in ("r", "s"):
                slot = result.slot_at(point, name)
                roots = sorted(result.lowered.bindings[root.name].name for root in slot.roots)
                print(f"  {point} {name}: W={sorted(slot.loans)}, possible J={sorted(slot.blocked_by)}, roots(W)={roots}")
        for (p, q), reason in sorted(result.excluded.items()):
            print(f"  excluded edge {p} -> {q}: {reason}")
    for error in result.diagnostics:
        loan = f" [{error.loan}]" if args.engine == "refined" and error.loan is not None else ""
        print(f"  {error.point} {error.site} ({error.phase}): {error.detail}{loan}")


if __name__ == "__main__":
    main()
