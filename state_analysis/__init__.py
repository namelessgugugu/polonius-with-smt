"""Public entry point and query types for the forward Γ checker."""
from frontend import lab_ast as a

from .results import SlotView, StateAnalysis
from .solver import Engine
from .transfer import Gamma, Root

__all__ = ["analyze", "Engine", "Gamma", "Root", "SlotView", "StateAnalysis"]


def analyze(program: a.Program, *, timeout_ms: int = 1500) -> StateAnalysis:
    return Engine(program, timeout_ms).run()
