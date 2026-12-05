"""Continued fraction convergents of log2(3) and exact cycle-window bounds."""

from __future__ import annotations

from dataclasses import dataclass
from decimal import Decimal, localcontext
from typing import Literal

ConvergentSide = Literal["lower", "upper"]


@dataclass(frozen=True, slots=True)
class Convergent:
    """A continued-fraction convergent k / m approximating log2(3)."""

    index: int
    k: int
    m: int
    partial_quotient: int
    side: ConvergentSide

    @property
    def ratio(self) -> float:
        """Floating-point value of k / m (for display only)."""
        return self.k / self.m

    @property
    def odd_ratio(self) -> float:
        """Floating-point fraction m / k of odd steps (for display only)."""
        return self.m / self.k


def continued_fraction_log2_3(
    terms: int,
    *,
    precision: int | None = None,
) -> list[int]:
    """Compute the first ``terms`` partial quotients of the continued fraction of log2(3).

    Uses arbitrary-precision ``Decimal`` arithmetic with automatic precision scaling
    to avoid IEEE 754 float truncation.
    """
    if terms < 1:
        raise ValueError(f"terms must be at least 1, got {terms}.")

    work_prec = precision if precision is not None else max(80, terms * 4 + 40)
    with localcontext() as ctx:
        ctx.prec = work_prec
        x = Decimal(3).ln() / Decimal(2).ln()
        coeffs: list[int] = []
        for _ in range(terms):
            a = int(x)
            coeffs.append(a)
            frac = x - a
            if frac == 0:
                break
            x = Decimal(1) / frac
    return coeffs


def convergents_log2_3(
    terms: int,
    *,
    precision: int | None = None,
) -> list[Convergent]:
    """Return the first ``terms`` convergents k / m of log2(3).

    Even indices lie strictly below log2(3) (2^k < 3^m, negative-cycle domain).
    Odd indices lie strictly above log2(3) (2^k > 3^m, positive-cycle domain).
    """
    coeffs = continued_fraction_log2_3(terms, precision=precision)
    result: list[Convergent] = []

    p_prev2, p_prev1 = 0, 1
    q_prev2, q_prev1 = 1, 0

    for idx, a in enumerate(coeffs):
        k = a * p_prev1 + p_prev2
        m = a * q_prev1 + q_prev2
        side: ConvergentSide = "lower" if (idx & 1 == 0) else "upper"
        result.append(
            Convergent(
                index=idx,
                k=k,
                m=m,
                partial_quotient=a,
                side=side,
            )
        )
        p_prev2, p_prev1 = p_prev1, k
        q_prev2, q_prev1 = q_prev1, m

    return result


def upper_convergents_log2_3(
    count: int,
    *,
    precision: int | None = None,
) -> list[Convergent]:
    """Return the first ``count`` upper convergents k / m > log2(3)."""
    if count < 1:
        raise ValueError(f"count must be at least 1, got {count}.")
    all_convs = convergents_log2_3(2 * count, precision=precision)
    return [conv for conv in all_convs if conv.side == "upper"]


def in_cycle_window(k: int, m: int, n_min: int = 1) -> bool:
    """Test whether (k, m) satisfies the exact positive-cycle window for minimum n_min.

    Checks the necessary condition:
        log2(3) < k / m <= log2(3 + 1 / n_min)

    using 100% exact integer arithmetic (zero floats, zero logarithms):
        3^m < 2^k   and   2^k * n_min^m <= (3 * n_min + 1)^m.
    """
    if k < 1 or m < 1 or n_min < 1:
        raise ValueError(
            f"k, m, and n_min must all be positive integers, got ({k}, {m}, {n_min})."
        )
    two_k = 1 << k
    if 3**m >= two_k:
        return False
    return two_k * (n_min**m) <= (3 * n_min + 1) ** m


def cycle_window_bounds(
    n_min: int,
    *,
    precision: int | None = None,
) -> tuple[Decimal, Decimal]:
    """Return high-precision Decimal bounds (log2(3), log2(3 + 1 / n_min)).

    Automatically scales precision above the digit count of ``n_min`` so even
    huge bounds such as Barina's 2^71 retain a non-collapsed window width.
    """
    if n_min < 1:
        raise ValueError(f"n_min must be a positive integer, got {n_min}.")

    digits = len(str(n_min))
    work_prec = precision if precision is not None else max(50, digits + 30)
    with localcontext() as ctx:
        ctx.prec = work_prec
        ln2 = Decimal(2).ln()
        lower = Decimal(3).ln() / ln2
        upper_arg = Decimal(3 * n_min + 1) / Decimal(n_min)
        upper = upper_arg.ln() / ln2
    return lower, upper
