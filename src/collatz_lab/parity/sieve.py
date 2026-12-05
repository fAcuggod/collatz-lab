"""Modular sieving mod 2^k (Terras stopping-time elimination)."""

from __future__ import annotations

from dataclasses import dataclass


@dataclass(frozen=True, slots=True)
class SieveResult:
    """Summary of residue classes mod 2^k surviving a k-step stopping-time sieve.

    Every integer n > threshold whose residue (n mod 2^k) is NOT in
    ``surviving_residues`` is mathematically guaranteed to satisfy T^(j)(n) < n
    for some 1 <= j <= k.
    """

    bits: int
    modulus: int
    eliminated_count: int
    surviving_residues: tuple[int, ...]
    threshold: int

    @property
    def eliminated_fraction(self) -> float:
        """Fraction of residue classes mod 2^k eliminated within k Terras steps."""
        return self.eliminated_count / self.modulus

    @property
    def surviving_fraction(self) -> float:
        """Fraction of residue classes mod 2^k that still need direct testing."""
        return len(self.surviving_residues) / self.modulus


def sieve_mod_2k(k: int) -> SieveResult:
    """Partition residues mod 2^k into eliminated vs. surviving classes in <= k steps.

    Expands the binary suffix tree level by level (j = 1..k), pruning a branch as
    soon as 3^(m_j) < 2^j. At that depth, T^(j)(n) < n holds for every n strictly
    greater than floor(C_j / (2^j - 3^(m_j))).
    """
    if k < 1:
        raise ValueError(f"Bit width k must be at least 1, got {k}.")

    # Each surviving node stores (residue_mod_2^{j-1}, T^{j-1}(r), 3^m, C).
    frontier: list[tuple[int, int, int, int]] = [(0, 0, 1, 0)]
    max_cutoff = 0

    for j in range(1, k + 1):
        step_bit = 1 << (j - 1)
        denom = 1 << j
        next_frontier: list[tuple[int, int, int, int]] = []

        for residue, current_val, p3, constant in frontier:
            for offset in (0, step_bit):
                child_res = residue + offset
                # Since T^{j-1}(r + 2^{j-1}) = T^{j-1}(r) + 3^m:
                child_val = current_val if offset == 0 else current_val + p3

                if child_val & 1 == 0:
                    next_val = child_val >> 1
                    next_p3 = p3
                    next_c = constant
                else:
                    next_val = (3 * child_val + 1) >> 1
                    next_p3 = 3 * p3
                    next_c = 3 * constant + step_bit

                if next_p3 < denom:
                    cutoff = next_c // (denom - next_p3)
                    if cutoff > max_cutoff:
                        max_cutoff = cutoff
                else:
                    next_frontier.append((child_res, next_val, next_p3, next_c))

        frontier = next_frontier

    modulus = 1 << k
    survivors = tuple(sorted(node[0] for node in frontier))
    return SieveResult(
        bits=k,
        modulus=modulus,
        eliminated_count=modulus - len(survivors),
        surviving_residues=survivors,
        threshold=max_cutoff,
    )
