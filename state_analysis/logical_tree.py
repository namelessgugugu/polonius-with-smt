"""Type-directed SMT slots. Array operations traverse type depth, never array length."""
from __future__ import annotations

from dataclasses import dataclass
from functools import cache
from itertools import count

import z3 as z

from frontend import lab_ast as a


INT = a.IntType()
I = z.IntSort()
LOANS = z.SetSort(I)
NO_LOANS = z.EmptySet(I)
_ids = count()


def simp(t):
    return z.simplify(t)


def both(*xs):
    return simp(z.And(*xs))


def either(*xs):
    return simp(z.Or(*xs))


def ite(cond, yes, no):
    return simp(z.If(cond, yes, no))


def index():
    return z.FreshInt("h")


def forall(v, body):
    body = simp(body)
    return body if z.is_true(body) or z.is_false(body) else simp(z.ForAll([v], body))


def domain(k, n):
    return both(0 <= k, k < n)


@cache
def _layout(data):
    if isinstance(data, a.Pair):
        return ("pair", _layout(data.first), _layout(data.second))
    if isinstance(data, a.Array):
        return ("array", _layout(data.element))
    return ("int",)


def sort(data):
    return _sort(_layout(data))


@cache
def _sort(layout):
    d = z.Datatype(f"GammaSlot{next(_ids)}")
    d.declare("empty", ("cause", I))  # cause is diagnostic only; zero denotes a move/undelivered slot.
    if layout[0] == "int":
        # A reference owes its lender a final value, even while reborrowed.
        # The second prophecy in Lent is what its own borrower will return.
        d.declare("ready", ("value", I), ("watches", LOANS), ("prophecy", I))
        d.declare("lent", ("borrowers", LOANS), ("saved", LOANS),
                  ("saved_prophecy", I), ("returned", I))
    elif layout[0] == "pair":
        d.declare("pair", ("left", _sort(layout[1])), ("right", _sort(layout[2])))
    else:
        d.declare("arr", ("length", I), ("header", sort(INT)), ("elems", z.ArraySort(I, _sort(layout[1]))))
    return d.create()


S = sort(INT)


def empty(data, cause=0):
    return sort(data).empty(cause)


def owned(value):
    """An owned integer has no lender. Its unused prophecy is never resolved."""
    return S.ready(value, NO_LOANS, 0)


def watches(t):
    return ite(S.is_ready(t), S.watches(t), ite(S.is_lent(t), S.saved(t), NO_LOANS))


def prophecy(t):
    """Final value owed to the parent of this present leaf."""
    return ite(S.is_ready(t), S.prophecy(t), S.saved_prophecy(t))


def recover(t):
    """Take the child's final value, retaining the parent's own obligation."""
    return S.ready(S.returned(t), S.saved(t), S.saved_prophecy(t))


def resolve(t):
    """End a present reference or forward its obligation to a live descendant."""
    return prophecy(t) == ite(S.is_ready(t), S.value(t), S.returned(t))


def lent_by(t, loan):
    return both(S.is_lent(t), z.IsMember(loan, S.borrowers(t)))


def carries(t, loan):
    return z.IsMember(loan, watches(t))


def without_watches(t, loans):
    """Forget these IDs in a ready or suspended reference, preserving its value, J and blame."""
    w = watches(t)
    for loan in loans:
        w = z.SetDel(w, loan)
    return ite(S.is_ready(t), S.ready(S.value(t), w, S.prophecy(t)),
               ite(S.is_lent(t), S.lent(S.borrowers(t), w, S.saved_prophecy(t), S.returned(t)), t))


def loan_set(ids):
    loans = NO_LOANS
    for k in ids:
        loans = z.SetAdd(loans, k)
    return loans


def children(data, t):
    s = sort(data)
    return ((data.first, simp(s.left(t))), (data.second, simp(s.right(t))))


def fresh_int(coords=(), binders=None, *, name="value"):
    value_sort = I
    for _ in coords:
        value_sort = z.ArraySort(I, value_sort)
    value = z.FreshConst(value_sort, name)
    if binders is not None:
        binders.append(value)
    for h in coords:
        value = z.Select(value, h)
    return value


def full(data, loans=NO_LOANS, coords=()):
    def ready(value):
        if loans.eq(NO_LOANS):
            return owned(value)
        return S.ready(value, loans, fresh_int(coords, name="prophecy"))

    s = sort(data)
    if isinstance(data, a.IntType):
        return ready(fresh_int(coords))
    if isinstance(data, a.Pair):
        return s.pair(full(data.first, loans, coords), full(data.second, loans, coords))
    h = index()
    return s.arr(data.length, ready(0), z.Lambda(h, full(data.element, loans, (*coords, h))))


def walk(data, t, leaf, coords=()):
    """Map actual leaves (including headers), keeping missing containers and their blame."""
    s = sort(data)
    t = simp(t)
    if z.is_true(simp(s.is_empty(t))):
        return t
    if isinstance(data, a.IntType):
        return simp(leaf(t, coords))
    if isinstance(data, a.Pair):
        made = s.pair(*(walk(ch, v, leaf, coords) for ch, v in children(data, t)))
    else:
        h = index()
        made = s.arr(s.length(t), leaf(s.header(t), coords),
                     z.Lambda(h, walk(data.element, z.Select(s.elems(t), h), leaf, (*coords, h))))
    return ite(s.is_empty(t), t, made)


def every(data, t, leaf, mask=None):
    """Check every present leaf selected by the mask, including a selected array header."""
    s = sort(data)
    skip = s.is_empty(t) if mask is None else either(s.is_empty(t), s.is_empty(mask))
    if z.is_true(simp(skip)):
        return z.BoolVal(True)
    if isinstance(data, a.IntType):
        body = leaf(t)
    elif isinstance(data, a.Pair):
        masks = (None, None) if mask is None else (s.left(mask), s.right(mask))
        body = both(*(every(ch, v, leaf, m) for (ch, v), m in zip(children(data, t), masks)))
    else:
        h = index()
        head = None if mask is None else s.header(mask)
        element = None if mask is None else z.Select(s.elems(mask), h)
        body = both(every(INT, s.header(t), leaf, head), forall(h, z.Implies(domain(h, s.length(t)),
                    every(data.element, z.Select(s.elems(t), h), leaf, element))))
    return either(skip, body)


def contains_loan(data, tree, loan, matches, mask=None):
    return simp(z.Not(every(data, tree, lambda t: z.Not(matches(t, loan)), mask)))


def update_selected(data, original, mask, leaf):
    """Apply leaf(old, delivered) only where the mask grants a permission."""
    s = sort(data)
    if isinstance(data, a.IntType):
        new = leaf(original, mask)
    elif isinstance(data, a.Pair):
        new = s.pair(*(update_selected(ch, v, w, leaf)
                       for (ch, v), (_, w) in zip(children(data, original), children(data, mask))))
    else:
        h = index()
        new = s.arr(s.length(original), update_selected(INT, s.header(original), s.header(mask), leaf),
                    z.Lambda(h, update_selected(data.element, z.Select(s.elems(original), h),
                                                z.Select(s.elems(mask), h), leaf)))
    return ite(s.is_empty(mask), original, new)


@dataclass(frozen=True)
class Capture:
    value: z.ExprRef
    defined: z.ExprRef
    guard: z.BoolRef | bool = True


def pure(expr, names):
    if type(expr) is int:
        return Capture(z.IntVal(expr), z.BoolVal(True))
    if isinstance(expr, a.Var):
        return names[expr.name]
    if isinstance(expr, a.ForAllIndex):
        lower, upper = pure(expr.lower, names), pure(expr.upper, names)
        h = index()
        cond = pure(expr.body, names | {expr.index: Capture(h, z.BoolVal(True))})
        inside = both(lower.value <= h, h < upper.value)
        return Capture(forall(h, z.Implies(inside, cond.value)),
                       both(lower.defined, upper.defined, forall(h, z.Implies(inside, cond.defined))))
    if isinstance(expr, a.Index):
        arr, h = pure(expr.place, names), pure(expr.index, names)
        value = simp(z.Select(arr.value, h.value))
        defined = simp(z.Select(arr.defined, h.value))
        guard = both(arr.guard, h.guard, h.defined)
        if defined.sort().kind() == z.Z3_BOOL_SORT:
            return Capture(value, both(guard, defined))
        return Capture(value, defined, guard)
    x, y = pure(expr.left, names), pure(expr.right, names)
    if isinstance(expr, a.Compare):
        val = {"==": lambda: x.value == y.value, "!=": lambda: x.value != y.value,
               "<": lambda: x.value < y.value, "<=": lambda: x.value <= y.value}[expr.op]()
    else:
        val = x.value + y.value if isinstance(expr, a.Add) else x.value - y.value
    return Capture(simp(val), both(x.defined, y.defined))


def weaken(data, t, need, names):
    """Return the exact delivered term, availability obligation, and scoped old-value snapshots."""
    captures = {}

    def bind(name, val, allowed, coords):
        if name is not None:
            for h in reversed(coords):
                val, allowed = z.Lambda(h, val), z.Lambda(h, allowed)
            captures[name] = Capture(val, allowed)

    def go(data, t, pat, env, allowed, coords):
        s = sort(data)
        exists = simp(z.Not(s.is_empty(t)))
        if isinstance(pat, a.Empty):
            return empty(data), z.BoolVal(True)
        if isinstance(pat, a.When):
            c = pure(pat.test, env)
            l, lv = go(data, t, pat.yes, env, both(allowed, c.value), coords)
            r, rv = go(data, t, pat.no, env, both(allowed, z.Not(c.value)), coords)
            return ite(c.value, l, r), both(c.defined, ite(c.value, lv, rv))
        if isinstance(data, a.IntType):
            bind(getattr(pat, "name", None), s.value(t), both(allowed, s.is_ready(t)), coords)
            return t, simp(s.is_ready(t))
        if isinstance(data, a.Pair):
            pats = (pat, pat) if isinstance(pat, a.Full) else (pat.first, pat.second)
            left, right = children(data, t)
            l = go(*left, pats[0], env, both(allowed, exists), coords)
            r = go(*right, pats[1], env | captures, both(allowed, exists), coords)
            return ite(exists, s.pair(l[0], r[0]), t), both(exists, l[1], r[1])
        n, head, elems = s.length(t), s.header(t), s.elems(t)
        requested = isinstance(pat, a.Full) or pat.header
        ok = both(exists, n == data.length, S.is_ready(head) if requested else True)
        delivered_head = head if requested else empty(INT)
        if isinstance(pat, a.At):
            k = pure(pat.index, env)
            ok = both(ok, k.defined, domain(k.value, n))
            item, valid = go(data.element, z.Select(elems, k.value), pat.element, env, both(allowed, ok), coords)
            delivered = s.arr(n, delivered_head, z.Store(z.K(I, empty(data.element)), k.value, item))
            return ite(exists, delivered, t), both(ok, valid)
        h = index()
        if isinstance(pat, a.Arr) and isinstance(pat.length, str):
            bind(pat.length, n, both(allowed, exists), coords)
        child_env = env if isinstance(pat, a.Full) else env | captures | {pat.index: Capture(h, z.BoolVal(True))}
        child = pat if isinstance(pat, a.Full) else pat.element
        item, valid = go(data.element, z.Select(elems, h), child, child_env,
                         both(allowed, exists, domain(h, n)), (*coords, h))
        delivered = s.arr(n, delivered_head, z.Lambda(h, item))
        return ite(exists, delivered, t), both(ok, forall(h, z.Implies(domain(h, n), valid)))

    delivered, valid = go(data, t, need, names, z.BoolVal(True), ())
    return simp(delivered), simp(valid), captures
