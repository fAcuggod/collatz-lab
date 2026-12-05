"""Parity vectors, iterated affine forms, and the Terras bijection mod 2^k."""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
from fractions import Fraction
from typing import Literal

from collatz_lab.core.maps import step_terras

ParityBit = Literal[0, 1]


def _normalize_vector(vector: Sequence[int]) -> tuple[ParityBit, ...]:
    normalized: list[ParityBit] = []
    for idx, bit in enumerate(vector):
        if bit not in (0, 1) or isinstance(bit, bool):
            raise ValueError(
                f"Parity vector entries must be 0 or 1, got {bit!r} at index {idx}."
            )
        normalized.append(1 if bit == 1 else 0)
    return tuple(normalized)


@dataclass(frozen=True, slots=True)
class AffineForm:
    """Iterated affine representation T^(k)(n) = (3^m * n + C) / 2^k."""

    parity_vector: tuple[ParityBit, ...]
    steps: int
    odd_count: int
    multiplier: int
    constant: int
    denominator: int

    @property
    def is_contractive(self) -> bool:
        """Return True if the multiplicative factor 3^m / 2^k is strictly less than 1."""
        return self.multiplier < self.denominator

    @property
    def odd_ratio(self) -> float:
        """Return the fraction m / k of odd steps (0.0 for the empty vector)."""
        if self.steps == 0:
            return 0.0
        return self.odd_count / self.steps

    def evaluate(self, n: int) -> Fraction:
        """Evaluate the exact rational value (3^m * n + C) / 2^k."""
        return Fraction(self.multiplier * n + self.constant, self.denominator)

    def evaluate_int(self, n: int) -> int:
        """Evaluate T^(k)(n) as an exact integer, raising ValueError if not divisible."""
        numerator = self.multiplier * n + self.constant
        quotient, remainder = divmod(numerator, self.denominator)
        if remainder != 0:
            raise ValueError(
                f"n={n} does not match parity vector {self.parity_vector} "
                f"(remainder {remainder} mod {self.denominator})."
            )
        return quotient


def parity_vector(n: int, k: int) -> tuple[ParityBit, ...]:
    """Compute the length-k Terras parity vector of an integer n.

    Entry i is 0 if T^(i)(n) is even and 1 if T^(i)(n) is odd.
    """
    if k < 0:
        raise ValueError(f"Vector length k must be non-negative, got {k}.")

    bits: list[ParityBit] = []
    current = n
    for _ in range(k):
        bits.append(1 if (current & 1) else 0)
        current = step_terras(current)
    return tuple(bits)


def compute_c(vector: Sequence[int]) -> int:
    """Compute the exact numerator constant C(v) = sum_{j=1}^m 3^(m-j) * 2^(i_j).

    Evaluated in O(k) time using the recurrence:
    start at C = 0; if v[i] == 1, update C = 3 * C + 2^i.
    """
    bits = _normalize_vector(vector)
    constant = 0
    for idx, bit in enumerate(bits):
        if bit == 1:
            constant = 3 * constant + (1 << idx)
    return constant


def affine_form(vector: Sequence[int]) -> AffineForm:
    """Construct the iterated affine form T^(k)(n) = (3^m * n + C) / 2^k."""
    bits = _normalize_vector(vector)
    k = len(bits)
    m = sum(bits)
    return AffineForm(
        parity_vector=bits,
        steps=k,
        odd_count=m,
        multiplier=3**m,
        constant=compute_c(bits),
        denominator=1 << k,
    )


def residue_for_parity_vector(vector: Sequence[int]) -> int:
    """Return the unique residue r in [0, 2^k - 1] whose k-step parity vector is v.

    Inverts the Terras bijection mod 2^k by solving:
        3^m * r + C(v) == 0 (mod 2^k).
    """
    form = affine_form(vector)
    if form.steps == 0:
        return 0
    inv_multiplier = pow(form.multiplier, -1, form.denominator)
    return (-form.constant * inv_multiplier) % form.denominator
