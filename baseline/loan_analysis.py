"""Location-sensitive Polonius Naive relations for the lab's data and reference types."""

from __future__ import annotations

from collections import defaultdict, deque
from dataclasses import dataclass, field, fields
from pathlib import Path


type PairSet = set[tuple[str, str]]
type TripleSet = set[tuple[str, str, str]]


@dataclass
class Facts:
    cfg_edge: PairSet = field(default_factory=set)
    loan_issued_at: TripleSet = field(default_factory=set)
    loan_invalidated_at: PairSet = field(default_factory=set)  # Point, Loan (AllFacts order)
    loan_killed_at: PairSet = field(default_factory=set)
    subset_base: TripleSet = field(default_factory=set)
    var_used_at: PairSet = field(default_factory=set)
    var_defined_at: PairSet = field(default_factory=set)
    use_of_var_derefs_origin: PairSet = field(default_factory=set)
    universal_region: set[str] = field(default_factory=set)
    placeholder: PairSet = field(default_factory=set)
    known_placeholder_subset: PairSet = field(default_factory=set)
    path_is_var: PairSet = field(default_factory=set)
    path_assigned_at_base: PairSet = field(default_factory=set)
    path_moved_at_base: PairSet = field(default_factory=set)
    path_accessed_at_base: PairSet = field(default_factory=set)

    def on_cfg(self, points: set[str], excluded: set[tuple[str, str]]) -> Facts:
        """Restrict static events to a reachable graph for independent replay."""
        result = Facts()
        global_tables = {"use_of_var_derefs_origin", "universal_region", "placeholder",
                         "known_placeholder_subset", "path_is_var"}
        for table in fields(self):
            rows = getattr(self, table.name)
            if table.name == "cfg_edge":
                kept = {(p, q) for p, q in rows - excluded if p in points and q in points}
            elif table.name in global_tables:
                kept = rows.copy()
            else:
                index = 0 if table.name == "loan_invalidated_at" else -1
                kept = {row for row in rows if row[index] in points}
            setattr(result, table.name, kept)
        return result

    def write(self, directory: Path) -> None:
        """Export all 18 tables accepted by the upstream Polonius CLI."""
        directory = Path(directory)
        directory.mkdir(parents=True, exist_ok=True)
        for table in fields(self):
            rows = sorted(getattr(self, table.name))
            with (directory / f"{table.name}.facts").open("w", encoding="utf8", newline="\n") as out:
                for row in rows:
                    out.write((row if isinstance(row, str) else "\t".join(row)) + "\n")
        # All types move as whole bindings. The language has no destructors.
        for name in ("child_path", "var_dropped_at", "drop_of_var_derefs_origin"):
            (directory / f"{name}.facts").write_bytes(b"")


@dataclass
class Output:
    # Output tuples use the upstream CLI's column order, with Point first.
    origin_live_on_entry: PairSet
    subset: TripleSet
    origin_contains_loan_at: TripleSet
    loan_live_at: PairSet
    errors: PairSet
    move_errors: PairSet
    subset_errors: TripleSet


def _by_first(pairs: PairSet) -> dict[str, set[str]]:
    result = defaultdict(set)
    for left, right in pairs:
        result[left].add(right)
    return result


def transitive_subsets(pairs: PairSet) -> PairSet:
    """Transitive closure of origin inclusions, omitting reflexive pairs."""
    edges = _by_first(pairs)
    result = set()
    for start in edges:
        seen = {start}
        todo = list(edges[start])
        while todo:
            dest = todo.pop()
            if dest not in seen:
                seen.add(dest)
                result.add((start, dest))
                todo.extend(edges.get(dest, ()))
    return result


def _live_origins(facts: Facts, cfg_points: set[str]) -> dict[str, set[str]]:
    predecessors = _by_first({(b, a) for a, b in facts.cfg_edge})
    live_vars = set(facts.var_used_at)
    todo = deque(live_vars)
    while todo:
        var, point = todo.popleft()
        for pred in predecessors.get(point, ()):
            item = (var, pred)
            if item not in facts.var_defined_at and item not in live_vars:
                live_vars.add(item)
                todo.append(item)
    origins = _by_first(facts.use_of_var_derefs_origin)
    live = defaultdict(set, {p: set(facts.universal_region) for p in cfg_points})
    for var, point in live_vars:
        live[point].update(origins.get(var, ()))
    return live


def _move_errors(facts: Facts, successors: dict[str, set[str]]) -> PairSet:
    # A moved binding is empty on following edges until reassigned.
    moved_on_exit = set(facts.path_moved_at_base)
    todo = deque(moved_on_exit)
    errors = set()
    while todo:
        path, point = todo.popleft()
        for dest in successors.get(point, ()):
            item = (path, dest)
            if item in facts.path_accessed_at_base:
                errors.add((dest, path))
            if item not in facts.path_assigned_at_base and item not in moved_on_exit:
                moved_on_exit.add(item)
                todo.append(item)
    return errors


def solve(facts: Facts) -> Output:
    """Compute the least fixed point of Naive R1–R9 on the lab facts."""
    cfg_points = {p for edge in facts.cfg_edge for p in edge}
    successors = _by_first(facts.cfg_edge)
    live = _live_origins(facts, cfg_points)
    subsets: dict[str, PairSet] = defaultdict(set)
    contents: dict[str, PairSet] = defaultdict(set)
    for left, right, point in facts.subset_base:
        subsets[point].add((left, right))
    for origin, loan, point in facts.loan_issued_at:
        contents[point].add((origin, loan))

    # An isolated point may still issue a loan or introduce a subset after CFG pruning.
    todo = deque(sorted(cfg_points | subsets.keys() | contents.keys()))
    queued = set(todo)
    while todo:
        point = todo.popleft()
        queued.remove(point)
        subsets[point] = transitive_subsets(subsets[point])
        flows = _by_first(subsets[point])
        contents[point].update({
            (dest, loan) for origin, loan in contents[point] for dest in flows.get(origin, ())
        })
        for dest in successors.get(point, ()):
            next_subsets = {(a, b) for a, b in subsets[point] if a in live[dest] and b in live[dest]}
            next_loans = {
                (origin, loan) for origin, loan in contents[point]
                if origin in live[dest] and (loan, point) not in facts.loan_killed_at
            }
            if next_subsets <= subsets[dest] and next_loans <= contents[dest]:
                continue
            subsets[dest].update(next_subsets)
            contents[dest].update(next_loans)
            if dest not in queued:
                todo.append(dest)
                queued.add(dest)

    contains = {(p, o, loan) for p, rows in contents.items() for o, loan in rows}
    loan_live = {(p, loan) for p, o, loan in contains if o in live[p]}
    subset = {(p, a, b) for p, rows in subsets.items() for a, b in rows}
    known = transitive_subsets(facts.known_placeholder_subset)
    subset_errors = {
        (p, a, b) for p, a, b in subset
        if a in facts.universal_region and b in facts.universal_region and (a, b) not in known
    }
    return Output(
        {(p, o) for p, origins in live.items() for o in origins}, subset, contains, loan_live,
        loan_live & facts.loan_invalidated_at, _move_errors(facts, successors), subset_errors,
    )
