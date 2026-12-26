"""Unit tests for H014 exact Python oracle, Track 1 identities, and verdict logic."""

from __future__ import annotations

import math
import unittest
from fractions import Fraction

from research.H014_qadic_projective_measure.experiment import (
    dft_qadic,
    exact_cross_identity_check,
    exact_stationary_fraction,
    exact_stationary_matrix_power,
    exact_typical_prefix_count,
    fourier_shell_analysis,
    ord_mod,
    solve_single_coset_f64,
)


class TestH014Oracle(unittest.TestCase):
    def test_exact_stationarity_and_nilpotency_prime_and_composite(self) -> None:
        for q, r in ((3, 3), (5, 2), (7, 2), (9, 2)):
            pi_orb = exact_stationary_fraction(q, r)
            pi_mat = exact_stationary_matrix_power(q, r)
            self.assertEqual(sum(pi_orb), Fraction(1, 1))
            self.assertEqual(pi_orb, pi_mat)
            # Check projective consistency down to r - 1
            pi_prev = exact_stationary_fraction(q, r - 1)
            m_prev = q ** (r - 1)
            for a in range(m_prev):
                self.assertEqual(
                    sum(pi_orb[a + j * m_prev] for j in range(q)),
                    pi_prev[a],
                )

    def test_theorem_a1_typical_prefix_cardinality_and_dimh(self) -> None:
        for r in range(1, 8):
            for max_sum in range(0, 20):
                self.assertLessEqual(exact_typical_prefix_count(r, max_sum), 1 << max_sum)
        self.assertLess(2.0 / math.log2(5), 0.86136)
        self.assertLess(2.0 / math.log2(7), 0.71242)
        self.assertLess(2.0 / math.log2(9), 0.63093)

    def test_lemma_a3_universal_cross_identity_for_odd_q(self) -> None:
        for q, max_r in ((3, 4), (5, 3), (7, 2), (9, 2)):
            for r in range(1, max_r + 1):
                chk = exact_cross_identity_check(q, r)
                self.assertEqual(chk["cross_diff"], Fraction(0, 1))
                self.assertGreaterEqual(chk["L_curr"], Fraction(q, 3) ** r)
        # Known exact baseline values for q=3: L_1 = 5/3, Delta L_2 = 10/21
        chk1 = exact_cross_identity_check(3, 1)
        chk2 = exact_cross_identity_check(3, 2)
        self.assertEqual(chk1["L_curr"], Fraction(5, 3))
        self.assertEqual(chk2["L_curr"] - chk2["L_prev"], Fraction(10, 21))

    def test_single_coset_f64_matches_exact_fraction(self) -> None:
        for q, max_r in ((3, 5), (5, 3), (7, 2), (9, 2)):
            rows = solve_single_coset_f64(q, max_r)
            for row in rows:
                r = row["r"]
                exact_pi = exact_stationary_fraction(q, r)
                max_err = max(abs(a - float(b)) for a, b in zip(row["full_pi"], exact_pi))
                self.assertLess(max_err, 1e-14)
                self.assertLess(row["mass_err"], 1e-13)

    def test_lemma_a3_fourier_functional_eq_orthogonality_and_sharp_bounds(self) -> None:
        for q, max_r in ((3, 5), (5, 4), (7, 3), (9, 3), (15, 2)):
            d_q = ord_mod(2, q)
            bound = 2.0 / ((1 << d_q) - 1)
            rows = solve_single_coset_f64(q, max_r)
            frows = fourier_shell_analysis(q, rows)
            for fr in frows:
                self.assertLess(fr["fe_max_err"], 1e-13)
                self.assertLess(fr["parseval_err"], 1e-12)
                if fr["r"] >= 2:
                    assert fr["eps_spatial"] is not None
                    assert fr["eps_neumann"] is not None
                    assert fr["eps_parity_err"] is not None
                    self.assertLess(fr["eps_parity_err"], 1e-12)
                    self.assertLessEqual(abs(fr["eps_spatial"]), bound + 1e-12)
                    if fr["non_mult_orth_err"] is not None:
                        self.assertLess(fr["non_mult_orth_err"], 1e-13)

    def test_dft_cooley_tukey_matches_direct_sum(self) -> None:
        rows = solve_single_coset_f64(3, 3)
        pi = rows[-1]["full_pi"]
        phi = dft_qadic(pi)
        n = len(pi)
        for a in range(n):
            direct = sum(
                pi[y] * complex(math.cos(2 * math.pi * a * y / n), math.sin(2 * math.pi * a * y / n))
                for y in range(n)
            )
            self.assertLess(abs(phi[a] - direct), 1e-13)

    def test_support_size_and_renyi2_bound_for_q5_q7(self) -> None:
        for q, max_r in ((5, 4), (7, 3)):
            d_q = ord_mod(2, q)
            log2_3_over_q = math.log2(3.0) / math.log2(q)
            rows = solve_single_coset_f64(q, max_r)
            for row in rows:
                r = row["r"]
                self.assertEqual(row["supp_size"], d_q * (q ** (r - 1)))
                self.assertLessEqual(row["D_alpha"][2.0], log2_3_over_q + 1e-12)
                if r >= 2:
                    self.assertAlmostEqual(row["d_alpha"][0.0], 1.0, places=12)


if __name__ == "__main__":
    unittest.main()
