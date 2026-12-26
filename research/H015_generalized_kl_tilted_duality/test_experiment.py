"""Unit tests for H015 exact Python oracle, analytic identities, and verdict rules."""

from __future__ import annotations

import math
import unittest
from fractions import Fraction

from research.H015_generalized_kl_tilted_duality.experiment import (
    Q2_THRESHOLD,
    alpha2_q,
    build_general_q_spine,
    critical_lambda_q,
    exact_base_coset_identities_fraction,
    exact_tilted_matrix_power_fraction,
    exact_tilted_stationary_fraction,
    gamma_crit_q,
    is_non_wieferich_prime,
    ord_2_mod,
    phi_balance,
    rho_crit_q,
    solve_kl_prime_f64,
    solve_tilted_base_series_f64,
    tri_eps_bound,
)


class TestH015ExactOracle(unittest.TestCase):
    def test_non_wieferich_and_orders(self) -> None:
        for q, expected_d in ((5, 4), (7, 3), (11, 10), (13, 12), (17, 8)):
            self.assertTrue(is_non_wieferich_prime(q))
            self.assertEqual(ord_2_mod(q), expected_d)
        # Reject composites and Wieferich primes (1093, 3511)
        for bad in (3, 9, 15, 25, 1093, 3511):
            self.assertFalse(is_non_wieferich_prime(bad))

    def test_bifurcation_renyi_duality_and_q2_threshold(self) -> None:
        # Exact q_2 = 3 + 2*sqrt(2) crossing
        self.assertAlmostEqual(gamma_crit_q(Q2_THRESHOLD), 0.5, places=13)
        self.assertAlmostEqual(rho_crit_q(Q2_THRESHOLD), 1.0 - 1.0 / math.sqrt(2.0), places=13)
        self.assertAlmostEqual(alpha2_q(Q2_THRESHOLD, rho_crit_q(Q2_THRESHOLD)), 1.0, places=13)

        # Universal supercritical tilt margin rho_crit * log(q) < log(2) and sign of alpha2 - 1
        for q in (4.05, 5.0, 5.8, 5.85, 7.0, 11.0, 13.0, 31.0, 101.0):
            gc = gamma_crit_q(q)
            rc = rho_crit_q(q)
            self.assertGreater(gc, 0.0)
            self.assertLess(gc, 1.0)
            self.assertAlmostEqual(phi_balance(q, 2.0**gc), 1.0, places=13)
            # Exact Renyi crossing identity: log(2^gc - 1) / ((gc - 1) * log q) == 1
            renyi_ub = math.log(2.0**gc - 1.0) / ((gc - 1.0) * math.log(q))
            self.assertAlmostEqual(renyi_ub, 1.0, places=12)
            # Universal supercritical margin
            self.assertLess(rc * math.log(q), math.log(2.0))
            if q < Q2_THRESHOLD:
                self.assertGreater(alpha2_q(q, rc), 1.0)
            else:
                self.assertLess(alpha2_q(q, rc), 1.0)

        # Triangle ceiling exceeds 1 for all tested odd primes (confirming BLOCKER 1 guard)
        for q in (5, 7, 11, 13, 17, 31):
            rc = rho_crit_q(float(q))
            self.assertGreater(alpha2_q(float(q), rc) * (1.0 + tri_eps_bound(q, rc)), 1.0)

    def test_exact_fraction_tilted_measure_and_matrix_power(self) -> None:
        for q, r, rho in (
            (5, 3, Fraction(1, 3)),
            (5, 3, Fraction(2, 5)),
            (7, 3, Fraction(1, 4)),
            (11, 2, Fraction(1, 5)),
        ):
            pi_cyc = exact_tilted_stationary_fraction(q, r, rho)
            pi_mat = exact_tilted_matrix_power_fraction(q, r, rho)
            self.assertEqual(pi_cyc, pi_mat)
            ids = exact_base_coset_identities_fraction(q, r, rho)
            self.assertEqual(ids["total_mass_err"], Fraction(0, 1))
            self.assertEqual(ids["base_sum_err"], Fraction(0, 1))
            self.assertEqual(ids["l2_formula_err"], Fraction(0, 1))

    def test_single_cycle_spine_vs_bruteforce_zmod(self) -> None:
        for q, k in ((5, 3), (7, 3), (11, 2), (17, 2)):
            spine = build_general_q_spine(q, k)
            expected_set = {m for m in range(q**k) if (2 * m) % q == 1}
            self.assertEqual(set(spine["spine_res"]), expected_set)
            self.assertEqual(len(spine["spine_res"]), q ** (k - 1))
            # Check exact fiber stride q^{k-2}
            n_prev = spine["n_prev"]
            mod_prev = q ** (k - 1)
            for s in range(n_prev):
                base_mod = spine["spine_res"][s] % mod_prev
                for j in range(1, q):
                    self.assertEqual(spine["spine_res"][s + j * n_prev] % mod_prev, base_mod)

    def test_kl_t5b_and_monotonicity(self) -> None:
        for q in (5, 7, 11):
            r2 = solve_kl_prime_f64(q, 2)
            r3 = solve_kl_prime_f64(q, 3)
            self.assertLess(r2["lambda_k"], r3["lambda_k"])
            self.assertLess(r3["lambda_k"], critical_lambda_q(float(q)))
            self.assertLess(r2["t5b_err"], 1e-13)
            self.assertLess(r3["t5b_err"], 1e-13)

    def test_linearized_a_dual_fixed_point_exact(self) -> None:
        for q, r_max in ((5, 4), (7, 3), (11, 3), (13, 2)):
            rho = rho_crit_q(float(q))
            rows = solve_tilted_base_series_f64(q, r_max, rho)
            # Verify r = 1 closed-form L_1 formula
            d_q = ord_2_mod(q)
            a = (1.0 - rho) ** d_q
            expected_l1 = alpha2_q(float(q), rho) * (1.0 + a) / (1.0 - a)
            self.assertAlmostEqual(rows[0]["l2_energy"], expected_l1, places=13)
            for row in rows:
                self.assertLess(row["mass_err"], 1e-13)
                if row["a_dual_fixed_err"] is not None:
                    self.assertLess(row["a_dual_fixed_err"], 1e-13)


if __name__ == "__main__":
    unittest.main()
