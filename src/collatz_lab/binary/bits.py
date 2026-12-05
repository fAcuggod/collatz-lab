"""Bit-level anatomy of Collatz and Syracuse transitions."""

from __future__ import annotations

from dataclasses import dataclass
from typing import Literal

from collatz_lab.core.maps import syracuse_transition, v2

EndingClass = Literal["even", "climb", "drop_4", "collapse_8_plus"]


@dataclass(frozen=True, slots=True)
class BitStepSnapshot:
    """Bit-level state at a single step of an odd-to-odd Syracuse orbit."""

    step: int
    value: int
    binary: str
    bit_length: int
    trailing_ones: int
    ending_class: EndingClass
    v2_next: int


def to_binary(n: int) -> str:
    """Return the binary string of n without the '0b' prefix."""
    return format(n, "b")


def trailing_zeros(x: int) -> int:
    """Return the number of trailing zero bits in a nonzero integer x."""
    return v2(x)


def trailing_ones(n: int) -> int:
    """Return the count of consecutive trailing '1' bits in a non-negative integer n.

    Uses the binary carry domino identity: adding 1 turns k trailing ones into
    k trailing zeros, so trailing_ones(n) == v2(n + 1).
    """
    if n < 0:
        raise ValueError(f"trailing_ones requires a non-negative integer, got {n}.")
    return v2(n + 1)


def classify_ending(n: int) -> EndingClass:
    """Classify an integer's immediate 3n + 1 behavior from its lowest 3 bits.

    - ``...0``   (even):             divides by 2 immediately.
    - ``...11``  (n == 3 mod 4):     v2(3n + 1) == 1, Syracuse step climbs (~1.5x).
    - ``...001`` (n == 1 mod 8):     v2(3n + 1) == 2, Syracuse step drops (~0.75x).
    - ``...101`` (n == 5 mod 8):     v2(3n + 1) >= 3, Syracuse step collapses (<=0.375x).
    """
    if n & 1 == 0:
        return "even"
    if n & 3 == 3:
        return "climb"
    if n & 7 == 1:
        return "drop_4"
    return "collapse_8_plus"


def predicted_climb_length(m: int) -> int:
    """Predict exact consecutive upward Terras/Syracuse steps for a positive odd m.

    An odd integer ending in k consecutive '1' bits has the form c * 2^k - 1
    (with c odd). Each upward step consumes exactly one trailing '1', so it
    climbs exactly k - 1 times before ending in '...01' and dropping.
    """
    if m <= 0 or (m & 1 == 0):
        raise ValueError(
            f"predicted_climb_length requires a positive odd integer, got {m}."
        )
    return trailing_ones(m) - 1


def is_single_step_extinguisher(m: int) -> bool:
    """Return True if a positive odd m collapses to 1 in a single Syracuse step.

    Equivalently, 3m + 1 is an exact power of 2 (m in {1, 5, 21, 85, 341, ...},
    whose binary expansions are alternating '1010...101').
    """
    if m <= 0 or (m & 1 == 0):
        return False
    raised = 3 * m + 1
    return (raised & (raised - 1)) == 0


def syracuse_bit_trace(m: int, *, max_steps: int = 10_000) -> list[BitStepSnapshot]:
    """Trace a positive odd integer under Syracuse, recording bit anatomy at every step."""
    if m <= 0 or (m & 1 == 0):
        raise ValueError(
            f"syracuse_bit_trace requires a positive odd integer, got {m}."
        )
    if max_steps < 0:
        raise ValueError(f"max_steps must be non-negative, got {max_steps}.")

    snapshots: list[BitStepSnapshot] = []
    seen: set[int] = set()
    current = m

    for step_idx in range(max_steps + 1):
        transition = syracuse_transition(current)
        snapshots.append(
            BitStepSnapshot(
                step=step_idx,
                value=current,
                binary=to_binary(current),
                bit_length=current.bit_length(),
                trailing_ones=trailing_ones(current),
                ending_class=classify_ending(current),
                v2_next=transition.valuation,
            )
        )
        if current == 1 or current in seen:
            break
        seen.add(current)
        current = transition.next_value

    return snapshots
