"""Unit tests for H016 exact Python oracle, Golden Bridge inequalities, and 2-step shell identities."""

from __future__ import annotations

import math
import unittest

from research.H015_generalized_kl_tilted_duality.experiment import (
    critical_lambda_q,
    ord_2_mod,
    phi_balance,
    rho_crit_q,
    solve_kl_prime_f64,
)
from research.H016_golden_bridge_and_barrier.experiment import (
    compute_two_step_shell_row_f64,
    solve_atom_floor_regime_f64,
    tri1_bound,
    two_step_b2_and_xmax,
    verify_golden_bridge_inequality,
    w_dq_mod_q,
)


class TestH016Oracle(unittest.TestCase):
    def test_fermat_quotients_and_one_step_tanh_barrier(self) -> None:
        self.assertEqual(w_dq_mod_q(5), 3)
        self.assertEqual(w_dq_mod_q(7), 1)
        self.assertEqual(w_dq_mod_q(11), 5)
        self.assertEqual(w_dq_mod_q(13), 3)
        for q in (3, 5, 7, 11, 13, 17, 31):
            d = ord_2_mod(q)
            for rho in (0.005, 0.05, 0.2, 0.5, 0.9):
                t1 = tri1_bound(q, rho)
                x = -math.log(1.0 - rho)
                exact = (float(q) / float(d)) * (d * math.tanh(0.5 * x) / math.tanh(0.5 * d * x))
                self.assertAlmostEqual(t1, exact, places=12)
                self.assertGreater(t1, float(q) / float(d))
                self.assertGreater(float(q) / float(d), 1.0)

    def test_phi_concavity_on_one_to_lam_crit(self) -> None:
        for q in (5, 7, 11, 13, 17):
            lcrit = critical_lambda_q(float(q))
            aq = math.log2(float(q))
            # Check strict concavity Phi_q''(lam) < 0 on (1, lam_crit] and Phi_q'(lam_crit) > 0
            d1 = float(q) * (lcrit ** (-aq - 1.0)) * (aq - (aq - 1.0) * lcrit)
            self.assertGreater(d1, 0.0)
            for frac in (0.1, 0.5, 0.9, 1.0):
                lam = 1.0 + frac * (lcrit - 1.0)
                d2 = float(q) * aq * (lam ** (-aq - 2.0)) * ((aq - 1.0) * lam - (aq + 1.0))
                self.assertLess(d2, 0.0)
                self.assertGreaterEqual(1.0 - phi_balance(float(q), lam) + 1e-14, d1 * (lcrit - lam))

    def test_golden_bridge_exact_inequality_uniform_and_geometric(self) -> None:
        for q, k in ((5, 4), (7, 3), (11, 3), (13, 2)):
            lcrit = critical_lambda_q(float(q))
            lam = 0.5 * (1.0 + lcrit)
            for geom in (False, True):
                res = verify_golden_bridge_inequality(q, k, lam, geometric=geom)
                self.assertGreaterEqual(res["min_slack"], -1e-13)

    def test_golden_bridge_certifies_true_lambda_k2(self) -> None:
        for q in (5, 7, 11):
            true_lam = solve_kl_prime_f64(q, 2)["lambda_k"]
            res = verify_golden_bridge_inequality(q, 2, true_lam - 1e-7, geometric=False)
            self.assertGreaterEqual(res["min_ratio_F"], 1.0)

    def test_two_step_fermat_quotient_identity_r3_and_r4(self) -> None:
        # For primitive-root primes (q=5 d=4, q=11 d=10), 2^{-i} - 2*w_d hits 0 mod q once => d-1 pairs;
        # for q=7 (d=3, <2>={1,2,4}), only 1 of 9 pairs survives.
        for q, r, expected_surv in ((5, 3, 3), (5, 4, 3), (7, 3, 1), (7, 4, 1), (11, 3, 9)):
            rho = rho_crit_q(float(q))
            row = compute_two_step_shell_row_f64(q, r, rho)
            self.assertLess(row["two_step_identity_err"], 1e-12)
            self.assertLess(row["two_step_2dq_err"], 1e-12)
            self.assertLess(row["diag_leakage_err"], 1e-13)
            self.assertEqual(row["surviving_pair_count"], expected_surv)

    def test_two_step_bound_improves_one_step_yet_stays_above_one(self) -> None:
        for q in (7, 11, 13, 19, 59):
            rho = rho_crit_q(float(q))
            t1 = tri1_bound(q, rho)
            _, x2 = two_step_b2_and_xmax(q, rho)
            self.assertLess(x2, t1)
            self.assertGreater(x2, 1.0)

    def test_atom_floor_series_consistency(self) -> None:
        for q in (5, 7):
            rows = solve_atom_floor_regime_f64(q, 4, critical_lambda_q(float(q)))
            for row in rows:
                self.assertLess(row["mass_err"], 1e-13)
                self.assertGreater(row["min_f"], 0.0)
                if row["r"] >= 2:
                    self.assertGreater(row["max_f"], row["min_f"])
                else:
                    self.assertAlmostEqual(row["max_f"], row["min_f"], places=14)


if __name__ == "__main__":
    unittest.main()
