"""Interactive CLI and showcase programs for comparing Polonius Naive and the forward Γ checker."""
from __future__ import annotations

import argparse
from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path

from frontend.control_flow import ProgramError
from frontend.lab_ast import (
    Add, Array, Assign, At, Borrow, Call, Compare, Deref, Empty, Extern, Field, If, Index,
    IntType, Len, Let, MutRef, Own, Pair, PairNode, Param, Program, Ready, Reborrow, Signature,
    Sub, Var, While,
)
from frontend.pretty import format_program


def affine() -> Program:
    """Basic affine move of a mutable reference and restoration of the owner."""
    x, r, s = map(Var, ("x", "r", "s"))
    return Program((), Signature((), (), None), (
        Let("x", 4, True), Let("r", Borrow(x)), Let("s", r),
        Assign(Deref(s), 6), Let("y", x),
    ))


def prophecy(safe: bool = True) -> Program:
    """Reading the owner ends both loans. Only the value written through s is recovered."""
    x, r, s = map(Var, ("x", "r", "s"))
    return Program((), Signature((), (), None), (
        Let("x", 4, True), Let("r", Borrow(x)), Let("s", Borrow(Deref(r))),
        Assign(Deref(s), 5 if safe else 3),
        If(Compare("==", x, 3), (Assign(Deref(r), 9),)),
    ))


def guard(safe: bool = True) -> Program:
    """Path-sensitive branch pruning: conflict arm is unreachable when safe=True."""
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
    """Conditional rebind of parent r does not make child s point to y."""
    a, b, x, y, r, s = map(Var, ("a", "b", "x", "y", "r", "s"))
    params = (Param("a", Own(IntType())), Param("b", Own(IntType())))
    return Program((), Signature((), params, None), (
        Let("x", 0, True), Let("y", 0, True), Let("r", Borrow(x), True),
        Let("s", Borrow(Deref(r))),
        If(Compare("==", a, 0), (Assign(r, Borrow(y)),)),
        If(Compare("==", b, 0), (Assign(Deref(r), 1),), (Assign(y, 2), Assign(Deref(s), 3))),
    ))


def pair_split() -> Program:
    """Passing the whole owner p invalidates existing field borrow r, unlike explicit partial reborrow."""
    data = Pair(IntType(), IntType())
    left = Own(data, need=PairNode(Ready(), Empty()))
    right = Own(data, need=PairNode(Empty(), Ready()))
    take_right = Extern("take_right", Signature((), (Param("right", right),), None))
    both = Extern("both", Signature((), (Param("left", left), Param("right", right)), None))
    p, r = Var("p"), Var("r")
    return Program((take_right, both), Signature((), (Param("input", Own(data)),), None), (
        Let("p", Var("input"), True), Let("r", Borrow(Field(p, 0))),
        Call("take_right", (p,)), Assign(Deref(r), 3), Assign(Field(p, 1), 4),
        Call("both", (p, p)),
    ))


def partial_reborrow() -> Program:
    """Reborrowing only the left pair field preserves the parent's right field and value."""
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
    """Whole-pair borrow vs partial left-field reborrow before passing to extern `first`."""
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
    """Value-refined contract passing element a[i] to an extern and proving main's postcondition."""
    data = Array(IntType(), 4)
    k, x, y, i = map(Var, ("k", "x", "y", "i"))
    selected = Own(data, need=At(k, Ready("x")))
    integer = Own(IntType(), need=Ready("k"))
    bounds = (Compare("<=", 0, k), Compare("<", k, 4))
    take = Extern("take_at", Signature((), (Param("i", integer), Param("a", selected)),
                  Own(IntType(), need=Ready("y")), bounds, (Compare("==", y, x),)))
    main_sig = Signature((), (Param("i", integer), Param("input", Own(data))), Own(IntType(), need=Ready("y")),
                         bounds, (Compare("==", y, 40),))
    arr = Var("a")
    return Program((take,), main_sig, (Let("a", Var("input"), True), Assign(Index(arr, i), 40),
                                       Let("result", Call("take_at", (i, arr)))), Var("result"))


def branch(independent: bool = False) -> Program:
    """Correlated branch guards (accepted by Γ, rejected by Naive) vs independent guards (rejected by both)."""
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
    """Loop back-edge loan rebinding: safe when re-borrowing x, conflicting when re-borrowing y."""
    x, y, r, i, n = map(Var, ("x", "y", "r", "i", "n"))
    return Program((), Signature((), (Param("n", Own(IntType())),), None), (
        Let("x", 0, True), Let("y", 0, True), Let("r", Borrow(x), True), Let("i", 0, True),
        While(Compare("<", i, n), (
            Assign(y, 1), Assign(Deref(r), 2),
            Assign(r, Borrow(x if safe else y)), Assign(i, Add(i, 1)),
        )),
    ))


def array(strict: bool = True) -> Program:
    """Simultaneous mutable borrows of a[i] and a[j] separated by i < k <= j (or conflicting when i <= k)."""
    a, i, k, j, p, q, u = map(Var, ("a", "i", "k", "j", "p", "q", "u"))
    integer = IntType()
    ref = MutRef("a", integer)
    keep = Extern("keep", Signature(("a",), (Param("p", ref),), ref))
    params = (Param("input", Own(Array(integer, 4))),) + tuple(Param(v.name, Own(integer)) for v in (i, k, j))
    body = (
        Let("p", Borrow(Index(a, i))), Let("u", Call("keep", (p,))),
        Let("q", Borrow(Index(a, j))), Assign(Deref(u), 1), Assign(Deref(q), 2),
    )
    for guard_cond in reversed((Compare("<=", 0, i), Compare("<" if strict else "<=", i, k),
                                Compare("<=", k, j), Compare("<", j, Len(a)))):
        body = (If(guard_cond, body),)
    return Program((keep,), Signature((), params, None), (Let("a", Var("input"), True), *body))


@dataclass(frozen=True)
class ExampleSpec:
    builder: Callable[[], Program]
    summary: str


EXAMPLES: dict[str, ExampleSpec] = {
    "branch": ExampleSpec(branch, "路径敏感：同条件守卫避免误报（Naive 拒绝，Γ 接受）"),
    "independent": ExampleSpec(lambda: branch(True), "独立守卫：存在真实冲突路径（两者均拒绝）"),
    "loop": ExampleSpec(loop, "循环回边冲突：末尾改借 y 导致下轮写 y 失效（两者均拒绝）"),
    "safe-loop": ExampleSpec(lambda: loop(True), "安全循环：每轮重借 x，写 y 不冲突（两者均接受）"),
    "array": ExampleSpec(array, "数组下标分离：i < k <= j 同时借出 a[i] 和 a[j]（Naive 拒绝，Γ 接受）"),
    "equal-index": ExampleSpec(lambda: array(False), "数组下标可能相等：i <= k <= j（两者均拒绝）"),
    "affine": ExampleSpec(affine, "仿射引用移动与所有者权限恢复"),
    "prophecy": ExampleSpec(prophecy, "收回嵌套借用后 x 为 5，排除使用失效引用的分支"),
    "prophecy-conflict": ExampleSpec(lambda: prophecy(False), "收回嵌套借用后 x 为 3，使用失效引用报错"),
    "guard": ExampleSpec(guard, "值精化剪枝：冲突分支不可达（Naive 拒绝，Γ 接受）"),
    "guard-conflict": ExampleSpec(lambda: guard(False), "值精化反例：冲突分支可达（两者均拒绝）"),
    "reborrow-snapshot": ExampleSpec(reborrow_snapshot, "条件重绑父引用：子引用保持快照来源（Naive 拒绝，Γ 接受）"),
    "pair-split": ExampleSpec(pair_split, "整值传参失效旧字段借用（对比 partial-reborrow）"),
    "partial-reborrow": ExampleSpec(partial_reborrow, "按字段视图再借用，保留父引用另一字段及值"),
    "take-at": ExampleSpec(take_at, "数组元素值契约跨外部函数调用传播"),
    "return-left": ExampleSpec(return_left, "整块借用 pair 后返回左字段引用，写右字段撤销整笔 loan"),
    "return-left-narrow": ExampleSpec(lambda: return_left(True), "仅再借用左字段后返回引用，允许独立改写右字段"),
}


def main(argv: list[str] | None = None) -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", nargs="?", choices=EXAMPLES, default="branch",
                        help="name of the built-in showcase program")
    parser.add_argument("--engine", choices=("baseline", "refined"), default="refined",
                        help="checker engine to run (default: refined)")
    parser.add_argument("--show-code", action="store_true",
                        help="print the program in readable surface syntax before running")
    parser.add_argument("--list", action="store_true",
                        help="list all built-in showcase programs and exit")
    parser.add_argument("--facts", type=Path,
                        help="export Polonius input facts (requires --engine baseline)")
    args = parser.parse_args(argv)

    if args.list:
        for name, spec in EXAMPLES.items():
            print(f"{name:<20} {spec.summary}")
        return
    if args.facts is not None and args.engine != "baseline":
        parser.error("--facts requires --engine baseline")

    tree = EXAMPLES[args.case].builder()
    if args.show_code:
        print(format_program(tree))
        print("-" * 60)

    try:
        if args.engine == "baseline":
            from baseline import analyze
            result = analyze(tree)
            if args.facts is not None:
                result.lowered.facts.write(args.facts)
        else:
            from state_analysis import analyze as analyze_refined
            result = analyze_refined(tree)
    except ProgramError as error:
        parser.error(str(error))

    print(f"{args.case} [{args.engine}]: {'accepted' if result.accepted else 'rejected'}")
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
