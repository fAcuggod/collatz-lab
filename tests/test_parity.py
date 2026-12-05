"""Unit tests for collatz_lab.parity vectors, affine forms, and modular sieve."""

from __future__ import annotations

import itertools
import unittest
from fractions import Fraction

from collatz_lab.core import step_terras, stopping_time
from collatz_lab.parity import (
    affine_form,
    compute_c,
    parity_vector,
    residue_for_parity_vector,
    sieve_mod_2k,
)


def _compute_c_direct_sum(vector: tuple[int, ...]) -> int:
    """Reference implementation of C(v) = sum_{j=1}^m 3^(m-j) * 2^(i_j)."""
    one_positions = [idx for idx, bit in enumerate(vector) if bit == 1]
    m = len(one_positions)
    return sum((3 ** (m - j - 1)) * (1 << pos) for j, pos in enumerate(one_positions))


class TestParityVectors(unittest.TestCase):
    def test_last_k_bits_theorem(self) -> None:
        v7 = parity_vector(7, 5)
        self.assertEqual(v7, (1, 1, 1, 0, 1))
        # Adding any multiple of 2^5 = 32 preserves the first 5 parity bits.
        for q in (1, 2, 7, 1000):
            self.assertEqual(parity_vector(7 + 32 * q, 5), v7)

    def test_compute_c_known_values_and_direct_sum_equivalence(self) -> None:
        self.assertEqual(compute_c([]), 0)
        self.assertEqual(compute_c([1, 0]), 1)
        self.assertEqual(compute_c([1, 1, 0]), 5)
        self.assertEqual(compute_c([1, 0, 1]), 7)
        self.assertEqual(compute_c([1, 0, 1, 0, 1]), 37)

        for vector in itertools.product((0, 1), repeat=6):
            self.assertEqual(compute_c(vector), _compute_c_direct_sum(vector))

    def test_compute_c_rejects_invalid_entries(self) -> None:
        for bad in ([2], [-1], [True, 0], [0, False]):
            with self.assertRaises(ValueError):
                compute_c(bad)

    def test_affine_form_evaluation(self) -> None:
        form = affine_form([1, 1, 0])
        self.assertEqual((form.steps, form.odd_count), (3, 2))
        self.assertEqual((form.multiplier, form.constant, form.denominator), (9, 5, 8))
        self.assertFalse(form.is_contractive)
        self.assertEqual(form.evaluate_int(3), 4)
        self.assertEqual(form.evaluate_int(11), 13)
        self.assertEqual(form.evaluate(1), Fraction(14, 8))

        with self.assertRaises(ValueError):
            form.evaluate_int(1)

    def test_terras_bijection_and_inverse(self) -> None:
        for k in range(1, 7):
            modulus = 1 << k
            seen_vectors: set[tuple[int, ...]] = set()
            for r in range(modulus):
                vec = parity_vector(r, k)
                seen_vectors.add(vec)
                self.assertEqual(residue_for_parity_vector(vec), r)
            self.assertEqual(len(seen_vectors), modulus)

    def test_inverse_bijection_100_step_choreography(self) -> None:
        # 90 consecutive odd climbs followed by 10 even halvings (exceeds int64).
        vec = (1,) * 90 + (0,) * 10
        r = residue_for_parity_vector(vec)
        self.assertEqual(parity_vector(r, 100), vec)

        # Verify affine form matches 100 iterated Terras steps exactly.
        cur = r
        for _ in range(100):
            cur = step_terras(cur)
        self.assertEqual(affine_form(vec).evaluate_int(r), cur)


class TestModularSieve(unittest.TestCase):
    def test_small_moduli(self) -> None:
        s1 = sieve_mod_2k(1)
        self.assertEqual(s1.surviving_residues, (1,))
        self.assertAlmostEqual(s1.eliminated_fraction, 0.5)

        s2 = sieve_mod_2k(2)
        self.assertEqual(s2.surviving_residues, (3,))
        self.assertAlmostEqual(s2.eliminated_fraction, 0.75)
        self.assertEqual(s2.threshold, 1)

        s4 = sieve_mod_2k(4)
        self.assertEqual(s4.surviving_residues, (7, 11, 15))
        self.assertEqual(s4.eliminated_count, 13)
        self.assertAlmostEqual(s4.eliminated_fraction, 13 / 16)

    def test_eliminated_classes_drop_below_start_exhaustively(self) -> None:
        for k in range(1, 9):
            result = sieve_mod_2k(k)
            survivors = set(result.surviving_residues)
            start = result.threshold + 1
            for n in range(start, start + 2 * result.modulus):
                if (n & (result.modulus - 1)) not in survivors:
                    st = stopping_time(n, map_kind="terras", max_steps=k)
                    self.assertIsNotNone(
                        st,
                        f"Expected n={n} (res {n % result.modulus} mod 2^{k}) to drop in <= {k} steps",
                    )

    def test_invalid_k_raises(self) -> None:
        with self.assertRaises(ValueError):
            sieve_mod_2k(0)


if __name__ == "__main__":
    unittest.main()
