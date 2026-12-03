"""Compare static judgements with bounded source executions and checked extern bodies."""
import argparse
from collections import Counter
from collections.abc import Iterable
from dataclasses import dataclass, field

from baseline import analyze as naive
from experiments.cases import Case, Implementation, cases
from experiments.concrete import BadExtern, BoundsExit, OutsideDomain, StepLimit, Violation, check_execution
from state_analysis import analyze as refined


@dataclass
class Comparison:
    programs: Counter = field(default_factory=Counter)
    executions: Counter = field(default_factory=Counter)
    precision: list[str] = field(default_factory=list)
    extended_differences: list[str] = field(default_factory=list)
    soundness: list[str] = field(default_factory=list)
    broken_externs: list[str] = field(default_factory=list)
    unfinished: list[str] = field(default_factory=list)


def compare(suite: Iterable[Case], *, max_steps=128, report=None):
    result = Comparison()
    for case in suite:
        gamma = refined(case.tree)
        base = naive(case.tree).accepted if case.compare_naive else None
        result.programs[base, gamma.accepted] += 1
        if base and not gamma.accepted:
            differences = result.precision if case.group == "core" else result.extended_differences
            differences.append(f"{case.name}: {gamma.diagnostics}")
        if report and not gamma.accepted:
            report(f"{case.name} | Gamma diagnostics {gamma.diagnostics}")
        for impl in case.implementations or (Implementation("default", {}),):
            for args in case.inputs:
                replay = f"{case.name} [{impl.name}] {args!r}"
                detail = ""
                try:
                    check_execution(case.tree, args, max_steps=max_steps, bodies=impl.bodies)
                    outcome = "completed"
                except Violation as error:
                    outcome = "violation"
                    detail = str(error)
                    if gamma.accepted:
                        result.soundness.append(f"{replay}: {error}")
                except BoundsExit as error:
                    outcome = "bounds exit"
                    detail = str(error)
                except OutsideDomain as error:
                    outcome = "outside domain"
                    detail = str(error)
                except BadExtern as error:
                    outcome = "broken extern"
                    detail = str(error)
                    result.broken_externs.append(f"{replay}: {error}")
                except StepLimit as limit:
                    outcome = "step limit"
                    detail = str(limit)
                    result.unfinished.append(f"{replay} at {limit}")
                result.executions[gamma.accepted, outcome] += 1
                if report:
                    report(f"{replay} | {outcome} {detail}".rstrip())
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    suite = list(cases())
    which = parser.add_mutually_exclusive_group()
    which.add_argument("--case", choices=[c.name for c in suite], help="replay one generated source program")
    which.add_argument("--group", choices=("core", "array", "extern"), help="run one family of experiments")
    parser.add_argument("--max-steps", type=int, default=128, help="statement/guard budget per concrete execution")
    args = parser.parse_args()
    if args.max_steps <= 0:
        parser.error("--max-steps must be positive")
    selected = [c for c in suite if (not args.case or c.name == args.case)
                and (not args.group or c.group == args.group)]
    result = compare(selected, max_steps=args.max_steps, report=print if args.case else None)
    print(f"Programs {result.programs.total()} | Concrete input/implementation combinations {result.executions.total()}")
    for accepted in (True, False):
        outcomes = ", ".join(f"{name} {result.executions[accepted, name]}" for name in
                             ("completed", "violation", "bounds exit", "outside domain", "broken extern", "step limit"))
        print(f"Gamma {'accept' if accepted else 'reject'} | Naive accept {result.programs[True, accepted]}, "
              f"Naive reject {result.programs[False, accepted]}, outside Naive {result.programs[None, accepted]} | {outcomes}")
    for label, messages in (("Naive accepts / Gamma rejects", result.precision),
                            ("Naive accepts / Gamma rejects outside the core fragment", result.extended_differences),
                            ("Gamma accepts / concrete violation", result.soundness),
                            ("Extern implementation violation", result.broken_externs), ("Step limit", result.unfinished)):
        for message in messages:
            print(f"{label}: {message}")
    return int(bool(result.precision or result.soundness or result.broken_externs or result.unfinished))


if __name__ == "__main__":
    raise SystemExit(main())
