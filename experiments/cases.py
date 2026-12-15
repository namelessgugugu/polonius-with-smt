"""Small source programs and the concrete inputs and extern implementations to exercise."""
from dataclasses import dataclass, replace
from itertools import product

from frontend import lab_ast as a
from experiments.concrete import Body


@dataclass(frozen=True)
class Implementation:
    name: str
    bodies: dict[str, Body]


@dataclass(frozen=True)
class Case:
    name: str
    tree: a.Program
    inputs: tuple[tuple, ...]
    group: str = "core"
    compare_naive: bool = True
    implementations: tuple[Implementation, ...] = ()


def core_cases():
    integer = a.IntType()
    own = a.Own(integer)
    x, y, r, s, t, i, n, b = map(a.Var, ("x", "y", "r", "s", "t", "i", "n", "b"))
    rr, ss = a.Deref(r), a.Deref(s)
    flag = a.Compare("==", b, 0)
    one_flag = ((0,), (1,))
    main = a.Signature((), (a.Param("b", own),), None)
    base = (a.Let("x", 0, True), a.Let("y", 0, True), a.Let("r", a.Borrow(x), True),
            a.Let("s", a.Borrow(rr), True))
    rebind = a.Assign(r, a.Borrow(y))
    for rebinding, steps in (("keep", ()), ("rebind", (rebind,)), ("conditional", (a.If(flag, (rebind,)),))):
        for touched, place in (("x", x), ("y", y), ("r", rr), ("s", ss)):
            for used, destination in (("r", rr), ("s", ss)):
                tree = a.Program((), main, (*base, *steps, a.Assign(place, 1), a.Assign(destination, 2)))
                yield Case(f"scalar-{rebinding}-write-{touched}-use-{used}", tree, one_flag)

    # Reading x revokes r. Only the reachable guard can use the revoked handle.
    update = a.If(flag, (a.Assign(rr, 1),), (a.Assign(rr, 2),))
    for label, value in (("unreachable", 0), ("reachable", 1)):
        guard = a.If(a.Compare("==", x, value), (a.Assign(rr, 9),))
        body = (a.Let("x", 0, True), a.Let("r", a.Borrow(x)), update, guard)
        yield Case(f"prophecy-guard-{label}", a.Program((), main, body), one_flag)

    # Two independent choices can expose an old subset relation after a conditional rebind.
    flags = a.Signature((), (a.Param("b", own), a.Param("c", own)), None)
    for arm, target in (("x", x), ("y", y)):
        split = a.If(a.Compare("==", a.Var("c"), 0), (a.Assign(rr, 1),), (a.Assign(target, 2), a.Assign(ss, 3)))
        yield Case(f"snapshot-{arm}", a.Program((), flags, (*base, a.If(flag, (rebind,)), split)),
                   tuple(product((0, 1), repeat=2)))

    # Each path is an integer leaf; borrow and access paths vary independently.
    pair = a.Pair(a.Pair(integer, integer), integer)
    record = a.Var("record")
    pair_sig = a.Signature((), (a.Param("arg", a.Own(pair)),), None)
    init = (a.Let("record", a.Var("arg"), True),)
    paths = (("00", (0, 0)), ("01", (0, 1)), ("1", (1,)))
    for mode in ("direct", "parent", "owner"):
        prefix = init if mode == "direct" else (*init, a.Let("r", a.Borrow(record)))
        lender = record if mode == "direct" else rr
        writer = rr if mode == "parent" else record
        for (first, p), (second, q) in product(paths, repeat=2):
            body = (*prefix, a.Let("s", a.Borrow(a.project_fields(lender, p))),
                    a.Assign(a.project_fields(writer, q), 7), a.Assign(ss, 8))
            yield Case(f"pair-{mode}-{first}-{second}", a.Program((), pair_sig, body), ((((2, 3), 5),),))

    for name, use in (("parent", rr), ("child", ss), ("new", a.Deref(t))):
        yield Case(f"move-{name}", a.Program((), main, (*base, a.Let("t", r), a.Assign(use, 5))), one_flag)
    scoped = (a.Let("x", 6, True), a.Assign(r, a.Borrow(x)))  # Shadows the outer x.
    yield Case("scope-owner-expires", a.Program((), main, (*base, a.If(flag, scoped), a.Assign(rr, 2))), one_flag)
    scoped = (a.Let("t", a.Borrow(x)), a.Assign(s, a.Borrow(a.Deref(t))))
    yield Case("scope-parent-expires", a.Program((), main, (*base, a.If(flag, scoped), a.Assign(ss, 2))), one_flag)

    ref = a.MutRef("a", integer)
    returns = a.Signature(("a", "b"), (a.Param("p", ref), a.Param("q", a.MutRef("b", integer))), ref)
    p, q = a.Var("p"), a.Var("q")
    for name, value in (("input", p), ("reborrow", a.Borrow(a.Deref(p))), ("other", q), ("local", a.Borrow(x))):
        yield Case(f"return-{name}", a.Program((), returns, (a.Let("x", 4, True),), value), ((1, 2),))

    loop_sig = a.Signature((), (a.Param("n", own),), None)
    counts = tuple((v,) for v in (0, 1, 2, 3))
    init = (*base[:2], a.Let("s", a.Borrow(y), True), a.Let("i", 0, True))
    check_old = a.If(a.Compare("==", i, 1), (a.Assign(ss, 4),))
    advance = a.Assign(i, a.Add(i, 1))
    for target, owner in (("x", x), ("y", y)):
        issue = a.Let("t", a.Borrow(owner))
        for order, steps in (("before", (check_old, issue)), ("after", (issue, check_old))):
            loop = a.While(a.Compare("<", i, n), (*steps, a.Assign(s, t), advance))
            yield Case(f"loop-reissue-{order}-{target}", a.Program((), loop_sig, (*init, loop, a.Assign(ss, 9))), counts)

    init = (*init, a.Let("r", a.Borrow(x), True))
    for name, owner in (("same", x), ("distinct", y)):
        choose = a.If(a.Compare("==", i, 0), (a.Assign(r, a.Borrow(x)),), (a.Assign(r, a.Borrow(owner)),))
        loop = a.While(a.Compare("<", i, n), (choose, a.Let("t", a.Borrow(rr)), check_old, a.Assign(s, t), advance))
        yield Case(f"loop-storage-{name}", a.Program((), loop_sig, (*init, loop)), counts)

    both = a.Signature((), (a.Param("n", own), a.Param("b", own)), None)
    for name, after_move in (("kill", (rebind,)), ("keep", ())):
        choose = a.If(flag, (a.Assign(s, t), *after_move), (a.Assign(s, a.Borrow(y)),))
        loop = a.While(a.Compare("<", i, n), (a.Assign(r, a.Borrow(x)), a.Let("t", a.Borrow(rr)), choose, advance))
        yield Case(f"loop-backedge-{name}", a.Program((), both, (*init, loop, a.Assign(rr, 1), a.Assign(ss, 2))),
                   tuple(product((0, 1, 2, 3), (0, 1))))


def signature(params, result=None, *, lifetimes=(), requires=(), ensures=()):
    return a.Signature(lifetimes, tuple(a.Param(name, mode) for name, mode in params), result, requires, ensures)


def array_cases():
    integer = a.IntType()
    own = a.Own(integer)
    arr, arg, i, j, r, s = map(a.Var, ("arr", "arg", "i", "j", "r", "s"))
    init = a.Let("arr", arg, True)
    access = (a.Let("r", a.Borrow(a.Index(arr, i))), a.Let("s", a.Borrow(a.Index(arr, j))),
              a.Assign(a.Deref(r), 7), a.Assign(a.Deref(s), 8))
    for length in (0, 1, 3):
        sig = signature((("arg", a.Own(a.Array(integer, length))), ("i", own), ("j", own)))
        data = tuple(range(length))
        inputs = tuple((data, u, v) for u, v in product(range(-1, length + 1), repeat=2))
        for label, guard in (("all", None), ("equal", "=="), ("distinct", "!=")):
            body = (init, *access) if guard is None else (init, a.If(a.Compare(guard, i, j), access))
            yield Case(f"array-indices-{length}-{label}", a.Program((), sig, body), inputs, "array")

    data = a.Array(integer, 2)
    sig = signature((("arg", a.Own(data)), ("i", own)))
    pos = a.Var("pos")
    steps = (a.Let("pos", i, True), a.Let("r", a.Borrow(a.Index(arr, pos))), a.Assign(pos, 1),
             a.Assign(a.Index(arr, pos), 5), a.Assign(a.Deref(r), 6))
    for label, body in (("raw", steps), ("guarded", (a.If(a.Compare("!=", i, 1), steps),))):
        yield Case(f"array-index-snapshot-{label}", a.Program((), sig, (init, *body)),
                   tuple(((3, 4), v) for v in (-1, 0, 1, 2)), "array")

    # The two borrows overlap exactly when the index written through p is zero.
    for label, index in (("distinct", 1), ("overlap", 0)):
        body = (init, a.Let("pos", i, True), a.Let("p", a.Borrow(pos)), a.Assign(a.Deref(a.Var("p")), index),
                a.Let("r", a.Borrow(a.Index(arr, 0))), a.Let("s", a.Borrow(a.Index(arr, pos))),
                a.Assign(a.Deref(r), 7), a.Assign(a.Deref(s), 8))
        yield Case(f"array-prophecy-{label}", a.Program((), sig, body), (((3, 4), 0), ((3, 4), 1)), "array")

    grid = a.Array(a.Pair(integer, data), 2)
    sig = signature((("arg", a.Own(grid)), ("i", own), ("j", own)))
    row = a.Index(arr, 0)
    first = a.Index(a.Field(row, 1), i)
    inputs = tuple((((1, (2, 3)), (4, (5, 6))), u, v) for u, v in product(range(2), repeat=2))
    for label, target in (("column", a.Index(a.Field(row, 1), j)), ("row", a.Index(a.Field(a.Index(arr, 1), 1), j)),
                          ("field", a.Field(row, 0))):
        body = (init, a.Let("r", a.Borrow(first)), a.Assign(target, 7), a.Assign(a.Deref(r), 8))
        yield Case(f"array-nested-{label}", a.Program((), sig, body), inputs, "array", compare_naive=False)

    sig = signature((("arg", a.Own(data)),))
    for label, need, use in (("full", a.Full(), a.Len(a.Deref(r))),
                             ("element-only", a.At(0, a.Ready()), a.Index(a.Deref(r), 0)),
                             ("missing", a.At(0, a.Ready()), a.Len(a.Deref(r)))):
        take = a.Borrow(arr) if isinstance(need, a.Full) else a.Reborrow(arr, need)
        body = (init, a.Let("r", take), a.Let("size", a.Len(arr)), a.If(a.Compare("==", use, 2), ()))
        yield Case(f"array-header-{label}", a.Program((), sig, body), (((1, 2),),), "array",
                   compare_naive=isinstance(need, a.Full))

    n, old, cur = map(a.Var, ("n", "old", "cur"))
    sig = signature((("arg", a.Own(data)), ("n", own)))
    start = (init, a.Let("spare", 0, True), a.Let("old", a.Borrow(a.Var("spare")), True), a.Let("i", 0, True))
    for label, index, check in (
        ("same", 0, (a.Assign(a.Deref(old), 4),)), ("distinct", i, (a.Assign(a.Deref(old), 4),)),
        ("reclaim-first", i, (a.Assign(a.Index(arr, 0), 4), a.Assign(a.Deref(cur), 5))),
    ):
        loop = a.While(a.Compare("<", i, n), (a.Let("cur", a.Borrow(a.Index(arr, index))),
                       a.If(a.Compare("==", i, 1), check), a.Assign(old, cur), a.Assign(i, a.Add(i, 1))))
        yield Case(f"array-loop-{label}", a.Program((), sig, (*start, loop)),
                   tuple(((3, 4), v) for v in (0, 1, 2, 3)), "array")

    pair = a.Pair(integer, integer)
    sig = signature((("arg", a.Own(a.Array(pair, 2), need=a.At(0, a.Full()))), ("new", a.Own(pair))))
    target = a.Index(arr, 1)
    for label, fill in (("whole", (a.Assign(target, a.Var("new")),)), ("field", ())):
        tree = a.Program((), sig, (init, *fill, a.Assign(a.Field(target, 0), 8)))
        yield Case(f"array-refill-{label}", tree, ((((1, 2), (3, 4)), (8, 9)),), "array", compare_naive=False)

    zero = a.Array(integer, 0)
    ref = a.MutRef("a", zero)
    sig = signature((("arg", a.Own(zero)), ("p", ref)), ref, lifetimes=("a",))
    for label, source in (("input", a.Deref(a.Var("p"))), ("local", arr)):
        yield Case(f"array-empty-header-{label}", a.Program((), sig, (init,), a.Borrow(source)),
                   (((), ()),), "array")


def contract_cases():
    integer = a.IntType()
    array = a.Array(integer, 3)
    own, ref = a.Own(integer), a.MutRef("a", integer)
    x, y, i, j, k, h, p, q = map(a.Var, ("x", "y", "i", "j", "k", "h", "p", "q"))
    arr, arg, out = map(a.Var, ("arr", "arg", "out"))

    def sample(name, extern, main, stmts, returns, inputs, implementations, *, naive=False):
        models = tuple(Implementation(label, {extern.name: body}) for label, body in implementations)
        return Case("extern-" + name, a.Program((extern,), main, stmts, returns), inputs, "extern", naive, models)

    inc = a.Extern("inc", signature((("v", a.Own(integer, need=a.Ready("x"))),),
                                  a.Own(integer, need=a.Ready("y")), requires=(a.Compare("<=", 0, x),),
                                  ensures=(a.Compare("==", y, a.Add(x, 1)),)))
    impl = (("plus-one", Body(returns=a.Add(a.Var("v"), 1))),)
    for label, requires, post in (
        ("domain", inc.signature.requires, inc.signature.ensures), ("unguarded", (), inc.signature.ensures),
        ("wrong-post", inc.signature.requires, (a.Compare("==", y, x),)),
    ):
        main = replace(inc.signature, requires=requires, ensures=post)
        yield sample("inc-" + label, inc, main, (a.Let("out", a.Call("inc", (a.Var("v"),))),), out,
                     ((-1,), (0,), (4,)), impl)

    before, after = a.Var("before"), a.Var("after")
    suffix = a.Arr("h", a.When(a.Compare("<=", 1, h), a.Ready("before")), header=True)
    result = a.Own(array, need=a.Arr("j", a.Ready("after"), header=True))
    same = a.Compare("==", a.Index(after, h), a.Index(before, h))
    edit = a.Extern("edit", signature((("arg", a.Own(array, need=suffix)),), result,
                    ensures=(a.Compare("==", a.Index(after, 0), 9), a.ForAllIndex("h", 1, 3, same))))
    impl = (("fill-first", Body((a.Let("arr", arg, True), a.Assign(a.Index(arr, 0), 9)), arr)),)
    for label, main in (("suffix", edit.signature), ("undefined-snapshot",
                        replace(edit.signature, ensures=(a.ForAllIndex("h", 0, 3, same),)))):
        yield sample(label, edit, main, (a.Let("out", a.Call("edit", (arg,))),), out,
                     (((2, 5, 8),), ((9, -1, 0),)), impl)

    matrix = a.Array(a.Array(integer, 2), 2)
    row, col = a.Var("row"), a.Var("col")
    def diagonal(name):
        return a.Own(matrix, need=a.Arr("row", a.Arr("col", a.When(a.Compare("==", row, col), a.Ready(name)))))
    def element(snapshot, row, col):
        return a.Index(a.Index(snapshot, row), col)
    agree = a.ForAllIndex("h", 0, 2, a.Compare("==", element(before, h, h), element(after, h, h)))
    identity = a.Extern("diagonal", signature((("arg", diagonal("before")),), diagonal("after"), ensures=(agree,)))
    for label, ensures in (("diagonal", (agree,)), ("off-diagonal", (a.Compare("==", element(after, 0, 1), 1),))):
        yield sample(label, identity, replace(identity.signature, ensures=ensures),
                     (a.Let("out", a.Call("diagonal", (arg,))),), out, ((((1, 2), (3, 4)),),),
                     (("identity", Body(returns=arg)),))

    pick = a.Extern("pick", signature((("idx", a.Own(integer, need=a.Ready("k"))),
                    ("p", a.MutRef("a", array, need=a.At(k, a.Ready("x"))))),
                    a.MutRef("a", integer, need=a.Ready("y")), lifetimes=("a",),
                    requires=(a.Compare("<=", 0, k), a.Compare("<", k, 3)), ensures=(a.Compare("==", y, x),)))
    impl = (("borrow-index", Body(returns=a.Borrow(a.Index(a.Deref(p), a.Var("idx"))))),)
    main = signature((("arg", a.Own(array)), ("i", own), ("j", own)))
    calls = (a.Let("p", a.Reborrow(arr, a.At(i, a.Ready()))), a.Let("q", a.Call("pick", (i, p))),
             a.Assign(a.Index(arr, j), 7), a.Assign(a.Deref(q), 8))
    for label, relation in (("disjoint", "!="), ("overlap", "==")):
        guarded = a.If(a.Compare("<=", 0, i), (a.If(a.Compare("<", i, 3), (a.If(a.Compare(relation, i, j), calls),)),))
        inputs = tuple(((7, 8, 9), u, v) for u, v in product(range(-1, 4), repeat=2))
        yield sample("pick-" + label, pick, main, (a.Let("arr", arg, True), guarded), None, inputs, impl)

    demand_at = a.Extern("at", signature((("i", a.Own(integer, need=a.Ready("k"))),
                                          ("arg", a.Own(array, need=a.At(k, a.Ready()))))))
    main = signature((("i", own), ("arg", a.Own(array))))
    yield sample("demand-index", demand_at, main, (a.Call("at", (i, arg)),), None,
                 tuple((u, (7, 8, 9)) for u in (-1, 0, 2, 3)), (("consume", Body()),))

    choose = a.Extern("choose", signature((("p", ref), ("q", ref)), ref, lifetimes=("a",)))
    impl = (("first", Body(returns=p)), ("second", Body(returns=q)))
    main = signature((("arg", a.Own(array)),))
    start = (a.Let("arr", arg, True), a.Let("p", a.Borrow(a.Index(arr, 0))), a.Let("q", a.Borrow(a.Index(arr, 1))),
             a.Let("out", a.Call("choose", (p, q))))
    for n in range(3):
        yield sample(f"choose-write-{n}", choose, main, (*start, a.Assign(a.Index(arr, n), 4), a.Assign(a.Deref(out), 5)),
                     None, (((0, 1, 2),),), impl, naive=True)
    left = a.Extern("choose", signature((("p", ref), ("q", a.MutRef("b", integer))), ref, lifetimes=("a", "b")))
    yield sample("return-lifetime", left, main, (*start, a.Assign(a.Index(arr, 1), 4), a.Assign(a.Deref(out), 5)),
                 None, (((3, 3, 3),),), (("first", Body(returns=p)),), naive=True)

    data = a.Pair(integer, a.Array(integer, 2))
    need = a.PairNode(a.Ready("k"), a.At(k, a.Ready()))
    choose_index = a.Extern("set_index", signature((("p", a.MutRef("a", data)),),
                            a.MutRef("a", data, need=need), lifetimes=("a",),
                            ensures=(a.Compare("<=", 0, k), a.Compare("<", k, 2))))
    impl = tuple((f"set-{n}", Body((a.Assign(a.Field(a.Deref(p), 0), n),), p)) for n in (0, 1))
    main = signature((("arg", a.Own(data)),))
    start = (a.Let("arr", arg, True), a.Let("p", a.Borrow(arr)), a.Let("out", a.Call("set_index", (p,))))
    for label, index in (("returned", a.Field(a.Deref(out), 0)), ("constant", 0)):
        use = a.Assign(a.Index(a.Field(a.Deref(out), 1), index), 42)
        yield sample("post-index-" + label, choose_index, main, (*start, use), None,
                     (((0, (6, 7)),), ((1, (-2, 4)),)), impl)

    touch = a.Extern("touch", signature((("p", ref), ("q", ref)), lifetimes=("a",)))
    start = (a.Let("x", 1, True), a.Let("p", a.Borrow(x)), a.Let("q", a.Borrow(a.Deref(p))))
    for label, args in (("child-first", (q, p)), ("parent-first", (p, q))):
        yield sample("arguments-" + label, touch, signature(()), (*start, a.Call("touch", args)),
                     None, ((),), (("noop", Body()),), naive=True)

    # Each iteration delivers just arr[i]. The extern advances the cursor and consumes that reference.
    two = a.Array(integer, 2)
    n, initial, end, cur, stop = map(a.Var, ("n", "initial", "end", "cur", "stop"))
    step = a.Extern("step", signature(
        (("i", a.Own(integer, need=a.Ready("k"))), ("p", a.MutRef("a", two, need=a.At(k, a.Ready())))),
        a.Own(integer, need=a.Ready("next")), lifetimes=("a",), requires=(a.Compare("<=", 0, k), a.Compare("<", k, 2)),
        ensures=(a.Compare("==", a.Var("next"), a.Add(k, 1)),)))
    main = signature((("arg", a.Own(two)), ("n", a.Own(integer, need=a.Ready("initial")))),
                     a.Own(integer, need=a.Ready("end")), requires=(a.Compare("<=", 0, initial), a.Compare("<=", initial, 2)),
                     ensures=(a.Compare("==", end, initial),))
    inv = a.LoopInvariant((("arr", a.Full()), ("i", a.Ready("cur")), ("n", a.Ready("stop"))),
                          (a.Compare("<=", 0, cur), a.Compare("<=", cur, stop)))
    loop = a.While(a.Compare("<", i, n), (a.Let("p", a.Reborrow(arr, a.At(i, a.Ready()))),
                   a.Assign(i, a.Call("step", (i, p)))), inv)
    impl = (("write-advance", Body((a.Assign(a.Index(a.Deref(p), i), 9),), a.Add(i, 1))),)
    yield sample("loop-cursor", step, main, (a.Let("arr", arg, True), a.Let("i", 0, True), loop), i,
                 tuple(((3, 4), v) for v in (-1, 0, 1, 2, 3)), impl)


def cases():
    yield from core_cases()
    yield from array_cases()
    yield from contract_cases()
