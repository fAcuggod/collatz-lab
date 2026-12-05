"""Exact rational cycle equations and log2(3) convergent window analysis."""

from collatz_lab.cycles.convergents import (
    Convergent,
    ConvergentSide,
    continued_fraction_log2_3,
    convergents_log2_3,
    cycle_window_bounds,
    in_cycle_window,
    upper_convergents_log2_3,
)
from collatz_lab.cycles.equation import (
    RationalCycleReport,
    cycle_solution,
    one_cycle_solution,
    step_terras_rational,
    verify_rational_cycle,
)

__all__ = [
    "Convergent",
    "ConvergentSide",
    "RationalCycleReport",
    "continued_fraction_log2_3",
    "convergents_log2_3",
    "cycle_solution",
    "cycle_window_bounds",
    "in_cycle_window",
    "one_cycle_solution",
    "step_terras_rational",
    "upper_convergents_log2_3",
    "verify_rational_cycle",
]
