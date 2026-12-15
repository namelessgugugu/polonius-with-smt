"""SMT obligations for the refined Γ, using its actual leaf sort and symbolic array lengths."""

import unittest

import z3
from state_analysis.logical_tree import NO_LOANS, S as Cell, lent_by, owned, recover, resolve, watches


MISSING = Cell.empty(0)


def singleton(loan):
    return z3.SetAdd(NO_LOANS, loan)


def array_sort(name, element):
    node = z3.Datatype(name)
    node.declare("empty")
    node.declare("arr", ("length", z3.IntSort()), ("owns_header", z3.BoolSort()),
                 ("cells", z3.ArraySort(z3.IntSort(), element)))
    return node.create()


def pair_sort(name, left, right):
    node = z3.Datatype(name)
    node.declare("empty")
    node.declare("pair", ("left", left), ("right", right))
    return node.create()


CellArray = array_sort("ExampleCellArray", Cell)
IntPair = pair_sort("ExampleIntPair", Cell, Cell)
Pair = pair_sort("ExamplePairOfIntAndArray", Cell, CellArray)
NestedArray = array_sort("ExampleArrayOfPairs", Pair)


def in_bounds(index, length):
    return z3.And(0 <= index, index < length)


def replace_element(node, array, index, new):
    """Build the successor term. The transfer rule checks the container and bounds first."""
    return node.arr(node.length(array), node.owns_header(array), z3.Store(node.cells(array), index, new))


def can_address_element(node, array, index):
    return z3.And(node.is_arr(array), in_bounds(index, node.length(array)))


def move_to_temporary(node, before, caller_after, temporary):
    """Whole binding move after its loan effects. The argument is narrowed at handoff."""
    moved = MISSING if node is Cell else node.empty
    return z3.And(z3.Not(node.is_empty(before)), caller_after == moved, temporary == before)


def matches_ready_at(array, index):
    return z3.And(can_address_element(CellArray, array, index), Cell.is_ready(CellArray.cells(array)[index]))


def deliver_left(actual, delivered):
    """Pair(Ready(x), Empty) accepts any right node and erases it from the delivered value."""
    left = IntPair.left(actual)
    return z3.And(IntPair.is_pair(actual), Cell.is_ready(left), delivered == IntPair.pair(left, MISSING))


def deliver_index(actual, index, delivered, *, header):
    """Retain exactly one ready element and the requested header permission."""
    exposed = z3.Store(z3.K(z3.IntSort(), MISSING), index, CellArray.cells(actual)[index])
    return z3.And(matches_ready_at(actual, index), z3.Implies(header, CellArray.owns_header(actual)),
                  delivered == CellArray.arr(CellArray.length(actual), header, exposed))


def has_ref_write_permission(view, index):
    """An integer reference leaf must still carry authority, including during a reborrow."""
    field = CellArray.cells(view)[index]
    usable = z3.And(Cell.is_ready(field), Cell.watches(field) != NO_LOANS)
    reclaimable = z3.And(Cell.is_lent(field), Cell.saved(field) != NO_LOANS)
    return z3.And(can_address_element(CellArray, view, index), z3.Or(usable, reclaimable))


class LogicalSlotTests(unittest.TestCase):
    def assert_possible(self, *constraints):
        solver = z3.Solver()
        solver.add(*constraints)
        self.assertEqual(solver.check(), z3.sat)

    def assert_entails(self, assumptions, claim):
        solver = z3.Solver()
        solver.add(*assumptions)
        self.assertEqual(solver.check(), z3.sat, "inconsistent premises")
        solver.add(z3.Not(claim))
        answer = solver.check()
        self.assertEqual(answer, z3.unsat, solver.model() if answer == z3.sat else solver.reason_unknown())

    def test_take_at_consumes_the_binding_and_delivers_only_the_required_index(self):
        n, i, j, old_value = z3.Ints("n i j old_value")
        cells = z3.Array("entry_cells", z3.IntSort(), Cell)
        original = CellArray.arr(n, True, cells)
        caller_after, temporary, parameter = z3.Consts("after_take take_tmp parameter", CellArray)
        result = z3.Const("result", Cell)
        pre = [in_bounds(i, n), cells[i] == owned(old_value),
               move_to_temporary(CellArray, original, caller_after, temporary)]
        self.assert_entails(pre, matches_ready_at(temporary, i))
        handoff = deliver_index(temporary, i, parameter, header=True)
        post = z3.And(Cell.is_ready(result), Cell.value(result) == Cell.value(CellArray.cells(parameter)[i]))
        self.assert_entails([*pre, handoff, post, in_bounds(j, n), j != i],
                            z3.And(Cell.value(result) == old_value, Cell.is_empty(CellArray.cells(parameter)[j]),
                                   caller_after == CellArray.empty, z3.Not(can_address_element(CellArray, caller_after, j))))

    def test_two_formals_cannot_move_the_same_binding_even_for_disjoint_requirements(self):
        n, i, j = z3.Ints("n i j")
        actual = CellArray.arr(n, True, z3.K(z3.IntSort(), owned(4)))
        after_first, first, after_second, second = z3.Consts("after_first first after_second second", CellArray)
        pre = [in_bounds(i, n), in_bounds(j, n), i != j]
        self.assert_entails(pre, z3.And(matches_ready_at(actual, i), matches_ready_at(actual, j)))
        self.assert_entails([*pre, move_to_temporary(CellArray, actual, after_first, first)],
                            z3.Not(move_to_temporary(CellArray, after_first, after_second, second)))

    def test_delivery_checks_the_current_argument_temporary_after_later_accesses(self):
        n, i, j = z3.Ints("n i later_hit")
        origin = singleton(1)
        cells = z3.Store(z3.K(z3.IntSort(), MISSING), i, Cell.ready(7, origin, 0))
        actual = CellArray.arr(n, False, cells)
        caller_after, temporary, delivered = z3.Consts("late_after late_tmp late_parameter", CellArray)
        base = [in_bounds(i, n), in_bounds(j, n), move_to_temporary(CellArray, actual, caller_after, temporary)]
        at_call = replace_element(CellArray, temporary, j, MISSING)
        self.assert_entails([*base, j == i], z3.Not(deliver_index(at_call, i, delivered, header=False)))
        self.assert_entails([*base, j != i], deliver_index(at_call, i, actual, header=False))

    def test_empty_demand_identifies_inputs_with_different_right_nodes(self):
        right = z3.Const("actual_right", Cell)
        left = owned(3)
        delivered, from_empty = z3.Consts("delivered from_empty", IntPair)
        actual = IntPair.pair(left, right)
        # Supply is possible for every right node, including Ready, Lent, and Empty.
        self.assert_entails([], deliver_left(actual, IntPair.pair(left, MISSING)))
        handoff = [deliver_left(actual, delivered), deliver_left(IntPair.pair(left, MISSING), from_empty)]
        self.assert_entails(handoff, z3.And(delivered == from_empty, IntPair.right(delivered) == MISSING))
        self.assert_possible(*handoff, right == owned(23))
        self.assert_possible(*handoff, right == owned(99))
        self.assert_entails([], z3.Not(deliver_left(IntPair.pair(MISSING, right), delivered)))

    def test_a_satisfiable_precondition_does_not_establish_callability(self):
        n, i = z3.Ints("n i")
        cells = z3.Array("cells", z3.IntSort(), Cell)
        array = CellArray.arr(n, True, cells)
        requires = matches_ready_at(array, i)
        self.assert_possible(n > 0, requires)
        self.assert_possible(n > 0, i == n, z3.Not(requires))
        self.assert_possible(in_bounds(i, n), Cell.is_empty(cells[i]), z3.Not(requires))
        self.assert_entails([in_bounds(i, n), Cell.is_ready(cells[i])], requires)

    def test_extern_cannot_write_a_dropped_element_through_the_delivered_reference(self):
        n, i, j = z3.Ints("n i j")
        cells = z3.Array("caller_referents", z3.IntSort(), Cell)
        origin_i = origin_j = singleton(1)
        actual = CellArray.arr(n, True, cells)
        after_move, temporary, parameter = z3.Consts("ref_after ref_tmp ref_parameter", CellArray)
        base = [in_bounds(i, n), in_bounds(j, n), i != j,
                cells[i] == Cell.ready(7, origin_i, 0), cells[j] == Cell.ready(23, origin_j, 0),
                move_to_temporary(CellArray, actual, after_move, temporary),
                deliver_index(temporary, i, parameter, header=False)]
        self.assert_entails(base, z3.And(after_move == CellArray.empty, has_ref_write_permission(actual, j),
                                         has_ref_write_permission(parameter, i), CellArray.cells(parameter)[i] == cells[i],
                                         z3.Not(has_ref_write_permission(parameter, j)), z3.Not(CellArray.owns_header(parameter))))
        # Any legal write through this handle preserves the concrete contents of j.
        k, new = z3.Ints("written_index new_value")
        memory = z3.Array("referent_memory", z3.IntSort(), z3.IntSort())
        self.assert_entails([*base, has_ref_write_permission(parameter, k)],
                            z3.And(k == i, z3.Store(memory, k, new)[j] == memory[j]))

    def test_result_weakening_publishes_only_declared_values_and_sources(self):
        x, y = z3.Ints("in_x out_y")
        retained, hidden = singleton(1), singleton(2)
        local = IntPair.pair(Cell.ready(y, retained, 0), Cell.ready(99, hidden, 0))
        public = z3.Const("public_result", IntPair)
        self.assert_entails([x == 7, y == x + 1, deliver_left(local, public)],
                            z3.And(IntPair.left(public) == Cell.ready(8, retained, 0), IntPair.right(public) == MISSING))

    def test_whole_move_element_move_and_zero_length_have_distinct_container_states(self):
        i = z3.Int("i")
        original = CellArray.arr(1, True, z3.K(z3.IntSort(), owned(5)))
        residual = replace_element(CellArray, original, 0, MISSING)
        self.assert_entails([], z3.And(CellArray.owns_header(residual), can_address_element(CellArray, residual, 0),
                                       z3.Not(can_address_element(CellArray, CellArray.empty, 0))))
        zero = CellArray.arr(0, True, z3.K(z3.IntSort(), MISSING))
        self.assert_entails([], z3.And(zero != CellArray.empty, CellArray.owns_header(zero),
                                       z3.Not(can_address_element(CellArray, zero, i))))

    def test_partial_owned_argument_can_fill_a_new_slot_and_return_it(self):
        n, i, j = z3.Ints("n i j")
        cells = z3.Array("caller_cells", z3.IntSort(), Cell)
        original = CellArray.arr(n, True, cells)
        caller_after, temporary, received = z3.Consts("fill_after fill_tmp fill_parameter", CellArray)
        returned = replace_element(CellArray, received, j, owned(7))
        pre = [in_bounds(i, n), in_bounds(j, n), i != j,
               cells[i] == owned(3), cells[j] == owned(23),
               move_to_temporary(CellArray, original, caller_after, temporary), deliver_index(temporary, i, received, header=True)]
        # An output contract requiring i and j can expose the newly initialized j.
        output = z3.Store(z3.Store(z3.K(z3.IntSort(), MISSING), i, CellArray.cells(returned)[i]),
                          j, CellArray.cells(returned)[j])
        self.assert_entails(pre, z3.And(Cell.is_empty(CellArray.cells(received)[j]), can_address_element(CellArray, received, j),
                                        output[i] == owned(3), output[j] == owned(7),
                                        caller_after == CellArray.empty))

    def test_whole_owner_move_revokes_a_loan_to_an_unmentioned_element(self):
        n, i, j, h = z3.Ints("n i j h")
        reference = Cell.ready(23, singleton(1), 0)
        untouched = z3.K(z3.IntSort(), owned(3))
        cells = z3.Store(untouched, j, Cell.lent(singleton(1), NO_LOANS, 0, 0))
        def after_moving(tree):
            hit = z3.Exists(h, z3.And(in_bounds(h, n), lent_by(tree[h], 1)))
            return z3.If(z3.And(hit, z3.IsMember(1, watches(reference))), MISSING, reference)
        pre = [in_bounds(i, n), in_bounds(j, n), i != j, matches_ready_at(CellArray.arr(n, True, cells), i)]
        self.assert_entails(pre, after_moving(cells) == MISSING)
        self.assert_entails(pre, after_moving(untouched) == reference)

    def test_partial_pair_reborrow_keeps_the_sibling_value_and_permission_in_the_parent(self):
        x, y = z3.Ints("left_value right_value")
        left_origin = right_origin = singleton(1)
        parent = IntPair.pair(Cell.ready(x, left_origin, 0), Cell.ready(y, right_origin, 0))
        direct_after, direct_tmp, direct = z3.Consts("direct_after direct_tmp direct_parameter", IntPair)
        direct_call = [move_to_temporary(IntPair, parent, direct_after, direct_tmp), deliver_left(direct_tmp, direct)]
        self.assert_entails(direct_call, z3.And(IntPair.is_empty(direct_after), IntPair.right(direct) == MISSING))

        # One new loan is recorded on the left lender leaf and inherited by the child.
        left = IntPair.left(parent)
        parent_lent = IntPair.pair(Cell.lent(singleton(2), Cell.watches(left), 0, 0), IntPair.right(parent))
        child_left = Cell.ready(Cell.value(left), z3.SetAdd(Cell.watches(left), 2), 0)
        child = IntPair.pair(child_left, MISSING)
        child_after, child_tmp, formal = z3.Consts("child_after child_tmp child_formal", IntPair)
        child_call = [move_to_temporary(IntPair, child, child_after, child_tmp), deliver_left(child_tmp, formal)]
        child_w = watches(IntPair.left(formal))
        self.assert_entails(child_call, z3.And(IntPair.is_empty(child_after), IntPair.right(formal) == MISSING,
                                               IntPair.right(parent_lent) == Cell.ready(y, right_origin, 0),
                                               IntPair.left(parent_lent) == Cell.lent(singleton(2), left_origin, 0, 0),
                                               IntPair.left(formal) == child_left,
                                               child_w == z3.SetAdd(singleton(1), 2),
                                               z3.Not(lent_by(IntPair.right(parent_lent), 2))))

    def test_passing_an_element_reference_moves_the_handle(self):
        n, i, j = z3.Ints("n i j")
        cells = z3.Array("owner_before_borrow", z3.IntSort(), Cell)
        owner = replace_element(CellArray, CellArray.arr(n, True, cells), i, Cell.lent(singleton(1), NO_LOANS, 0, 0))
        handle = Cell.ready(Cell.value(cells[i]), singleton(1), 0)
        caller_handle, parameter = z3.Consts("caller_handle passed_handle", Cell)
        pre = [in_bounds(i, n), in_bounds(j, n), i != j, Cell.is_ready(cells[i]), Cell.is_ready(cells[j]),
               move_to_temporary(Cell, handle, caller_handle, parameter)]
        self.assert_entails(pre, z3.And(caller_handle == MISSING, parameter == handle, matches_ready_at(owner, j),
                                        CellArray.cells(owner)[j] == cells[j]))

    def test_partial_reference_cannot_initialize_a_missing_leaf(self):
        n, i, j = z3.Ints("n i j")
        origin = singleton(1)
        cells = z3.Store(z3.K(z3.IntSort(), MISSING), i, Cell.ready(5, origin, 0))
        view = CellArray.arr(n, False, cells)
        pre = [in_bounds(i, n), in_bounds(j, n), i != j]
        self.assert_entails(pre, z3.And(has_ref_write_permission(view, i), can_address_element(CellArray, view, j),
                                        z3.Not(has_ref_write_permission(view, j))))
        lent = replace_element(CellArray, view, i, Cell.lent(singleton(2), origin, 0, 0))
        self.assert_entails(pre, has_ref_write_permission(lent, i))
        # Even when [i] covers every element, this view cannot replace the original array header.
        self.assert_entails([n == 1, i == 0], z3.And(has_ref_write_permission(view, 0), z3.Not(CellArray.owns_header(view))))

    def test_owned_refill_requires_the_missing_subarray_to_be_replaced_first(self):
        n, i = z3.Ints("n i")
        partial = Pair.pair(owned(3), CellArray.empty)
        replacement = CellArray.arr(n, True, z3.K(z3.IntSort(), owned(4)))
        repaired = Pair.pair(Pair.left(partial), replacement)
        self.assert_entails([in_bounds(i, n)], z3.And(Pair.is_pair(partial),
                                                     z3.Not(can_address_element(CellArray, Pair.right(partial), i)),
                                                     can_address_element(CellArray, Pair.right(repaired), i)))

    def test_nested_update_preserves_sibling_fields_and_other_indices(self):
        n, i, j, k, h = z3.Ints("n i j k h")
        rows = z3.Array("rows", z3.IntSort(), Pair)
        outer = NestedArray.arr(n, True, rows)
        row = rows[i]
        inner = Pair.right(row)
        pre = [in_bounds(i, n), Pair.is_pair(row), CellArray.is_arr(inner),
               in_bounds(k, CellArray.length(inner)), Cell.is_ready(CellArray.cells(inner)[k])]
        new_row = Pair.pair(Pair.left(row), replace_element(CellArray, inner, k, MISSING))
        new_rows = NestedArray.cells(replace_element(NestedArray, outer, i, new_row))
        new_inner = Pair.right(new_rows[i])
        self.assert_entails(pre, z3.And(CellArray.cells(new_inner)[k] == MISSING,
                                        Pair.left(new_rows[i]) == Pair.left(row),
                                        CellArray.length(new_inner) == CellArray.length(inner)))
        self.assert_entails([*pre, in_bounds(j, n), j != i], new_rows[j] == rows[j])
        self.assert_entails([*pre, in_bounds(h, CellArray.length(inner)), h != k],
                            CellArray.cells(new_inner)[h] == CellArray.cells(inner)[h])

    def test_join_keeps_the_relation_between_a_value_and_a_permission(self):
        flag, i, n = z3.Ints("flag i n")
        cells = z3.Array("before_branch", z3.IntSort(), Cell)
        joined = z3.If(flag == 0, z3.Store(cells, i, MISSING), cells)
        pre = [in_bounds(i, n), Cell.is_ready(cells[i])]
        self.assert_possible(*pre, z3.Not(Cell.is_ready(joined[i])))
        self.assert_entails([*pre, flag != 0], z3.And(Cell.is_ready(joined[i]), joined[i] == cells[i]))

    def test_lender_cells_capture_the_index_and_invalidation_survives_reissue(self):
        old_i, new_i, written = z3.Ints("old_i new_i written")
        ready = z3.K(z3.IntSort(), owned(9))
        lent = Cell.lent(singleton(1), NO_LOANS, 0, 0)
        first = z3.Store(ready, old_i, lent)
        original = Cell.ready(9, singleton(1), 0)

        def write(tree, reference, index):
            hit = z3.And(lent_by(tree[index], 1), z3.IsMember(1, watches(reference)))
            return z3.If(hit, MISSING, reference)

        after_write = write(first, original, written)
        second = z3.Store(ready, new_i, lent)
        self.assert_entails([new_i != old_i], write(first, original, new_i) == original)
        self.assert_entails([written == old_i], z3.And(after_write == MISSING,
                                                       write(second, after_write, new_i) == MISSING))
        concurrent = z3.Store(first, new_i, lent)
        self.assert_entails([new_i != old_i], write(concurrent, original, new_i) == MISSING)

    def test_reclamation_uses_the_returned_value_only_when_resolved(self):
        final, child, written = z3.Ints("final child written")
        suspended = Cell.lent(singleton(2), singleton(1), final, child)
        handle = Cell.ready(written, singleton(2), child)
        recovered = recover(suspended)
        self.assert_possible(Cell.value(recovered) != written)
        self.assert_entails([resolve(handle)], recovered == Cell.ready(written, singleton(1), final))
        self.assert_possible(resolve(handle), final != written)
        self.assert_entails([resolve(suspended), resolve(handle)], final == written)

    def test_prefix_loop_invariant_is_inductive_for_symbolic_length(self):
        n, p, h = z3.Ints("n p h")
        cells = z3.Array("loop_cells", z3.IntSort(), Cell)
        in_range = in_bounds(h, n)

        def invariant_at(array, cursor, index):
            return z3.If(index < cursor, Cell.is_empty(array[index]), Cell.is_ready(array[index]))

        # advance(st) consumes the (cursor, array) pair and returns the next pair.
        # h is a free, arbitrary in-bounds index in its induction obligations.
        start = [n >= 0, in_range, Cell.is_ready(cells[h])]
        self.assert_entails(start, invariant_at(cells, 0, h))
        self.assert_entails([in_bounds(p, n), invariant_at(cells, p, p)], Cell.is_ready(cells[p]))
        step = [in_bounds(p, n), in_range, invariant_at(cells, p, h)]
        self.assert_entails(step, z3.And(0 <= p + 1, p + 1 <= n,
                                         invariant_at(z3.Store(cells, p, MISSING), p + 1, h)))
        self.assert_entails([in_range, 0 <= p, p <= n, p >= n, invariant_at(cells, p, h)], Cell.is_empty(cells[h]))
        self.assert_entails([n == 0], z3.Not(in_bounds(0, n)))
