"""Unit tests for H013 exact Fraction oracles, KL Table 2 parity, T5b identity, and q-dichotomy."""

from __future__ import annotations

from fractions import Fraction
import math
import unittest

import experiment as h013


class TestH013Oracles(unittest.TestCase):
    def test_exact_fraction_oracles_k2_to_k5(self) -> None:
        oracles = h013.verify_exact_oracles(k_max=5)
        self.assertTrue(oracles["witness_k2_four_thirds"]["all_valid"])
        for chk in oracles["k_checks"]:
            self.assertTrue(chk["col_sums_all_one"], f"col_sums failed at k={chk['k']}")
            self.assertTrue(chk["tau2_bijective"], f"tau2_bijective failed at k={chk['k']}")
            self.assertTrue(chk["tau8_bijective"], f"tau8_bijective failed at k={chk['k']}")
            self.assertTrue(chk["sum_vk_one"], f"sum_vk_one failed at k={chk['k']}")
            self.assertTrue(chk["Av_eq_v_exact"], f"Av_eq_v_exact failed at k={chk['k']}")
            self.assertTrue(chk["marginal_exact"], f"marginal_exact failed at k={chk['k']}")

    def test_kl_table2_reproduction_and_t5b(self) -> None:
        results = h013.run_q3_diagnostics(k_max=7)
        prev_lam = 1.0
        for r in results:
            gam_ref, lam_ref, cmax_ref = h013.KL_TABLE2_REF[r.k]
            self.assertAlmostEqual(r.lam_k, lam_ref, places=5)
            self.assertAlmostEqual(r.gamma_k, gam_ref, places=5)
            self.assertAlmostEqual(r.c_max, cmax_ref, places=3)
            self.assertLess(r.t5b_residual, 1e-12)
            self.assertLess(r.eig_gap, 1e-11)
            self.assertGreater(r.lam_k, prev_lam)
            self.assertLess(r.lam_k, 2.0)
            prev_lam = r.lam_k

    def test_h010_float_matches_fraction_oracle(self) -> None:
        pis_frac = h013.solve_h010_pi_exact_fraction(5)
        rhos_flt = h013.solve_h010_pi_float(5)
        for k in range(2, 6):
            N = 3 ** (k - 1)
            for idx in range(N):
                exact = float(Fraction(3, 2) * (3 ** (k - 1)) * pis_frac[k][3 * idx + 2])
                self.assertAlmostEqual(rhos_flt[k][idx], exact, places=12)

    def test_unit_cycles_t5c_dichotomy(self) -> None:
        c3 = h013.analyze_unit_cycles_q(3, 3)
        c5 = h013.analyze_unit_cycles_q(5, 3)
        c7 = h013.analyze_unit_cycles_q(7, 3)
        self.assertEqual(c3["d_q"], 2)
        self.assertEqual(c3["num_unit_cycles"], 2)
        self.assertEqual(c3["dead_unit_mod_q"], [])
        self.assertEqual(c5["d_q"], 4)
        self.assertEqual(c5["num_unit_cycles"], 4)
        self.assertEqual(c5["dead_unit_mod_q"], [])
        self.assertEqual(c7["d_q"], 3)
        self.assertEqual(c7["num_unit_cycles"], 6)
        self.assertEqual(c7["active_unit_mod_q"], [1, 2, 4])
        self.assertEqual(c7["dead_unit_mod_q"], [3, 5, 6])

    def test_3n_minus_1_conjugacy_and_supercritical_ceilings(self) -> None:
        # 3n - 1 must match 3n + 1 identically at every k
        for k in range(2, 6):
            r_plus = h013.solve_general_q_eigen(3, k, 1)
            r_minus = h013.solve_general_q_eigen(3, k, -1)
            self.assertAlmostEqual(r_plus["lam_k"], r_minus["lam_k"], places=10)
            self.assertAlmostEqual(r_plus["c_max"], r_minus["c_max"], places=9)
        # q = 5 and q = 7 strictly below critical ceiling and strictly increasing
        for q in (5, 7):
            prev = 1.0
            for k in range(2, 5):
                res = h013.solve_general_q_eigen(q, k, 1)
                self.assertLess(res["col_sum_max_err"], 1e-13)
                self.assertLess(res["t5b_residual"], 1e-11)
                self.assertGreater(res["lam_k"], prev)
                self.assertLess(res["lam_k"], res["lam_crit"])
                prev = res["lam_k"]
        # Verify critical ceiling solves q*(lam - 1) = lam^(log2 q)
        for q in (5, 7):
            lc = h013.critical_lambda_q(q)
            self.assertLess(lc, 2.0)
            self.assertAlmostEqual(h013.phi_balance(q, lc), 1.0, places=12)
            # Check Galton-Watson branching identity: 2^(-gamma) + (1/q)*(q/2)^gamma = 1
            gam = math.log2(lc)
            gw = (2.0 ** (-gam)) + ((q / 2.0) ** gam) / q
            self.assertAlmostEqual(gw, 1.0, places=12)


if __name__ == "__main__":
    unittest.main()
