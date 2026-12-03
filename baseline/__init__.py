"""Public entry point for the Polonius Naive reference checker."""
from __future__ import annotations

from frontend import lab_ast as ast
from frontend.control_flow import ProgramError

from .loan_analysis import Facts, Output, solve
from .lowering import Analysis, Lowered, NaiveLowering, diagnostics_for, lower

__all__ = [
    "analyze", "lower", "solve", "Analysis", "Facts", "Lowered", "NaiveLowering",
    "Output", "ProgramError", "diagnostics_for",
]


def analyze(program: ast.Program) -> Analysis:
    """Run Polonius Naive on the source program and map its diagnostics to source sites."""
    ir = lower(program)
    ir.require_naive_language()
    output = solve(ir.facts)
    return Analysis(ir, output, diagnostics_for(program, ir, output))
