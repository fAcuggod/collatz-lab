"""Exact-arithmetic core formulations of the Collatz (3n + 1) dynamical system."""

from __future__ import annotations

from dataclasses import dataclass


@dataclass(frozen=True, slots=True)
class SyracuseTransition:
    """Result of a single odd-to-odd Syracuse transition S(m) = (3m + 1) / 2^v2."""

    value: int
    next_value: int
    valuation: int


def v2(x: int) -> int:
    """Return the 2-adic valuation of a nonzero integer x.

    This is the exponent of the highest power of 2 dividing x, equivalently the
    number of trailing zero bits in the binary representation of |x|.
    """
    if x == 0:
        raise ValueError("2-adic valuation v2(0) is undefined (infinite).")
    return (x & -x).bit_length() - 1


def step_standard(n: int) -> int:
    """Apply one step of the standard Collatz map C(n)."""
    if n & 1 == 0:
        return n // 2
    return 3 * n + 1


def step_terras(n: int) -> int:
    """Apply one step of the accelerated (Terras / shortcut) Collatz map T(n)."""
    if n & 1 == 0:
        return n // 2
    return (3 * n + 1) // 2


def syracuse_transition(m: int) -> SyracuseTransition:
    """Apply one odd-to-odd Syracuse step and return the full transition record."""
    if m & 1 == 0:
        raise ValueError(f"Syracuse map requires an odd integer, got {m}.")
    raised = 3 * m + 1
    valuation = v2(raised)
    return SyracuseTransition(
        value=m,
        next_value=raised >> valuation,
        valuation=valuation,
    )


def step_syracuse(m: int) -> int:
    """Apply one step of the odd-to-odd Syracuse map S(m) = (3m + 1) / 2^v2."""
    return syracuse_transition(m).next_value
