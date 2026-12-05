"""Exact rational cycle equation and 1-cycle formulas for the Terras map."""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
from fractions import Fraction

from collatz_lab.parity.vectors import ParityBit, affine_form


@dataclass(frozen=True, slots=True)
class RationalCycleReport:
    """Verification report for the unique rational cycle of a parity vector."""

    parity_vector: tuple[ParityBit, ...]
    start: Fraction
    trajectory: tuple[Fraction, ...]
    is_integer: bool
    is_positive: bool
    closes_exact_cycle: bool


def step_terras_rational(x: Fraction) -> Fraction:
    """Apply the Terras map to a rational number with an odd denominator.

    In the 2-adic localization Z_(2) (rationals with odd denominator), parity is
    well-defined via the parity of the reduced numerator.
    """
    if x.denominator & 1 == 0:
        raise ValueError(
            f"Terras rational map requires an odd denominator, got {x}."
        )
    if x.numerator & 1 == 0:
        return x / 2
    return (3 * x + 1) / 2


def cycle_solution(vector: Sequence[int]) -> Fraction:
    """Solve T^(k)(n) = n for the given parity vector v.

    Returns the unique exact rational solution:
        n = C(v) / (2^k - 3^m).

    Positive denominators (2^k > 3^m) yield positive rationals (or 0 for all-zero
    vectors); negative denominators (2^k < 3^m) yield negative rationals.
    """
    if len(vector) == 0:
        raise ValueError("Parity vector must be non-empty.")
    form = affine_form(vector)
    return Fraction(form.constant, form.denominator - form.multiplier)


def one_cycle_solution(odd_count: int, total_steps: int) -> Fraction:
    """Evaluate Steiner's exact 1-cycle formula n = (3^m - 2^m) / (2^k - 3^m).

    Corresponds to the parity vector [1, ..., 1, 0, ..., 0] with m consecutive
    odd climbs followed by (k - m) consecutive even halvings.
    """
    if odd_count < 1:
        raise ValueError(f"odd_count m must be at least 1, got {odd_count}.")
    if total_steps < odd_count:
        raise ValueError(
            f"total_steps k ({total_steps}) must be >= odd_count m ({odd_count})."
        )
    numerator = 3**odd_count - (1 << odd_count)
    denominator = (1 << total_steps) - 3**odd_count
    return Fraction(numerator, denominator)


def verify_rational_cycle(vector: Sequence[int]) -> RationalCycleReport:
    """Compute n = cycle_solution(v) and verify it closes the exact cycle under T."""
    start = cycle_solution(vector)
    form = affine_form(vector)
    bits = form.parity_vector

    trajectory: list[Fraction] = [start]
    observed_bits: list[ParityBit] = []
    current = start

    for _ in range(form.steps):
        observed_bits.append(1 if (current.numerator & 1) else 0)
        current = step_terras_rational(current)
        trajectory.append(current)

    closes = (current == start) and (tuple(observed_bits) == bits)
    return RationalCycleReport(
        parity_vector=bits,
        start=start,
        trajectory=tuple(trajectory),
        is_integer=(start.denominator == 1),
        is_positive=(start > 0),
        closes_exact_cycle=closes,
    )
