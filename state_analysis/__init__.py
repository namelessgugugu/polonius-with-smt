"""Public entry point and query types for the forward Γ borrow checker."""
from frontend import lab_ast as a

from .results import SlotView, StateAnalysis
from .smt_context import Gamma, LoanInfo, Root, SmtContext
from .solver import Engine

__all__ = [
    "analyze",
    "Engine",
    "Gamma",
    "LoanInfo",
    "Root",
    "SlotView",
    "SmtContext",
    "StateAnalysis",
]


def analyze(program: a.Program, *, timeout_ms: int = 1500) -> StateAnalysis:
    """Run the forward symbolic-state Γ checker on ``program``."""
    return Engine(program, timeout_ms).run()
