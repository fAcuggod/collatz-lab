"""Iterative orbit generation and trajectory metrics for Collatz maps."""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass
from typing import Literal

from collatz_lab.core.maps import step_standard, step_syracuse, step_terras

MapKind = Literal["standard", "terras", "syracuse"]

_STEP_FUNCTIONS: dict[MapKind, Callable[[int], int]] = {
    "standard": step_standard,
    "terras": step_terras,
    "syracuse": step_syracuse,
}


@dataclass(frozen=True, slots=True)
class OrbitSummary:
    """Immutable summary of a Collatz orbit."""

    start: int
    map_kind: MapKind
    trajectory: tuple[int, ...]
    total_steps: int
    peak: int
    stopping_time: int | None
    terminated_at_cycle: bool
    cycle_entry: int | None


def _get_step_fn(map_kind: MapKind) -> Callable[[int], int]:
    try:
        return _STEP_FUNCTIONS[map_kind]
    except KeyError as exc:
        raise ValueError(
            f"Unknown map_kind {map_kind!r}. Expected one of: 'standard', 'terras', 'syracuse'."
        ) from exc


def analyze_orbit(
    n: int,
    *,
    map_kind: MapKind = "standard",
    max_steps: int = 100_000,
    stop_at_one: bool = True,
) -> OrbitSummary:
    """Iteratively trace the orbit of n and compute summary metrics.

    Uses an explicit loop (no recursion) so arbitrarily long orbits never hit
    Python's recursion limit. Cycles (including negative cycles such as -1, -5,
    and -17) are detected via a visited set.
    """
    if max_steps < 0:
        raise ValueError(f"max_steps must be non-negative, got {max_steps}.")

    step_fn = _get_step_fn(map_kind)
    if map_kind == "syracuse" and (n & 1 == 0):
        raise ValueError(f"Syracuse orbit requires an odd starting integer, got {n}.")

    trajectory: list[int] = [n]
    seen: set[int] = {n}
    current = n
    peak = n
    first_drop: int | None = None
    terminated_at_cycle = False
    cycle_entry: int | None = None

    if stop_at_one and n == 1:
        terminated_at_cycle = True
        cycle_entry = 1
    else:
        for step_idx in range(1, max_steps + 1):
            nxt = step_fn(current)
            trajectory.append(nxt)

            if nxt > peak:
                peak = nxt
            if first_drop is None and n > 0 and nxt < n:
                first_drop = step_idx

            if stop_at_one and n > 0 and nxt == 1:
                terminated_at_cycle = True
                cycle_entry = 1
                break
            if nxt in seen:
                terminated_at_cycle = True
                cycle_entry = nxt
                break

            seen.add(nxt)
            current = nxt

    return OrbitSummary(
        start=n,
        map_kind=map_kind,
        trajectory=tuple(trajectory),
        total_steps=len(trajectory) - 1,
        peak=peak,
        stopping_time=first_drop,
        terminated_at_cycle=terminated_at_cycle,
        cycle_entry=cycle_entry,
    )


def orbit(
    n: int,
    *,
    map_kind: MapKind = "standard",
    max_steps: int = 100_000,
    stop_at_one: bool = True,
) -> list[int]:
    """Return the trajectory list starting at n under the chosen Collatz map."""
    return list(
        analyze_orbit(
            n,
            map_kind=map_kind,
            max_steps=max_steps,
            stop_at_one=stop_at_one,
        ).trajectory
    )


def stopping_time(
    n: int,
    *,
    map_kind: MapKind = "terras",
    max_steps: int = 100_000,
) -> int | None:
    """Return the smallest k >= 1 such that f^(k)(n) < n for positive n.

    Computes in O(1) memory without storing the full trajectory. Returns None
    if n <= 1 or if the orbit does not drop below n within max_steps.
    """
    if max_steps < 0:
        raise ValueError(f"max_steps must be non-negative, got {max_steps}.")
    step_fn = _get_step_fn(map_kind)
    if map_kind == "syracuse" and (n & 1 == 0):
        raise ValueError(f"Syracuse map requires an odd starting integer, got {n}.")
    if n <= 1:
        return None

    current = n
    for step_idx in range(1, max_steps + 1):
        current = step_fn(current)
        if current < n:
            return step_idx
    return None


def total_stopping_time(
    n: int,
    *,
    map_kind: MapKind = "standard",
    max_steps: int = 100_000,
) -> int:
    """Return the number of steps for a positive integer n to reach 1."""
    if n <= 0:
        raise ValueError(f"total_stopping_time requires a positive integer, got {n}.")
    summary = analyze_orbit(n, map_kind=map_kind, max_steps=max_steps, stop_at_one=True)
    if summary.cycle_entry != 1:
        raise RuntimeError(
            f"Orbit of {n} did not reach 1 within {max_steps} steps under {map_kind!r}."
        )
    return summary.total_steps
