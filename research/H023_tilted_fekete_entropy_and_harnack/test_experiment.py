"""Non-circular unit tests for Hypothesis H023 exact oracle and Habit 1 probe."""

from __future__ import annotations

from fractions import Fraction
import math
from pathlib import Path
import sys
import unittest

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import experiment as h023  # noqa: E402


class TestH023Oracle(unittest.TestCase):
    def test_fixed_sum_esc_and_disintegration_exact(self) -> None:
        res = h023.verify_fixed_sum_esc_and_disintegration()
        for row in res["esc_checks"]:
            self.assertEqual(row["word_count"], row["expected_binom"])
            self.assertTrue(row["exact_num_injective"])
            self.assertTrue(row["exact_mod_qK_injective"])
            self.assertTrue(row["max_num_lt_bound"])
        for row in res["disintegration_checks"]:
            self.assertEqual(row["affine_formula_mismatches"], 0)

    def test_exact_harnack_and_corrected_arc_bound(self) -> None:
        res = h023.verify_exact_harnack_and_arc_bound()
        for row in res["harnack_exact_checks"]:
            self.assertEqual(row["max_diff_identity_err"], "0")
            self.assertEqual(row["harnack_violations"], 0)
            self.assertEqual(row["arc_bound_violations"], 0)
            # Exact mod-q consecutive dead-leaf run in expToLift order:
            # lift[w] mod q = w * c mod q; alive residues are <2> mod q.
            q_val = row["q"]
            dq_val = h023.ord_mod(2, q_val)
            c_step = ((pow(2, dq_val, q_val * q_val) - 1) // q_val) % q_val
            alive = {pow(2, e, q_val) for e in range(dq_val)}
            alive_mask = [((w * c_step) % q_val) in alive for w in range(q_val)]
            max_dead_run = h023.max_cyclic_gap(h023.np.array(alive_mask, dtype=bool))
            for chk in row["arc_checks"]:
                if chk["L"] > max_dead_run:
                    self.assertGreater(chk["lb"], 0.0)
                else:
                    self.assertEqual(chk["lb"], 0.0)
                self.assertLessEqual(chk["ratio"], 1.0 + 1e-15)

    def test_fft_vs_exact_fraction_parity(self) -> None:
        pi_frac = h023.direct_pi_exact_fraction(5, Fraction(1, 3), 3)
        tr = h023.run_fft_h023_sweep(5, 1.0 / 3.0, 3)
        pi_fft = tr["_pi_n3"]
        max_err = max(abs(float(pi_frac[i]) - float(pi_fft[i])) for i in range(125))
        self.assertLess(max_err, 1e-14)

    def test_monotone_m1_deficit_and_upper_bound(self) -> None:
        for q, max_n in [(3, 6), (5, 5), (7, 4)]:
            rc, _, _ = h023.rho_crit_info(q) if q >= 5 else (0.5, 1.0, 2.0)
            for rho in (rc, 0.5):
                tr = h023.run_fft_h023_sweep(q, rho, max_n)
                self.assertLess(tr["max_delta_mono_violation"], 1e-13)
                th_lim = max(0.0, math.log(q) - h023.geom_entropy(rho))
                for dn_over_n in tr["Dn_over_n"]:
                    self.assertGreaterEqual(dn_over_n + 1e-12, th_lim)
                for delta_n in tr["deltas"]:
                    self.assertGreaterEqual(delta_n + 1e-12, th_lim)

    def test_prime_digit_conv_strict_gap(self) -> None:
        res = h023.verify_prime_digit_conv_gap()
        for row in res["prime_conv_checks"]:
            self.assertLess(row["H_sigma"], row["log_q"])
            self.assertGreater(row["gain"], 1e-4)

    def test_good_set_binary_kl_lower_bound(self) -> None:
        for q, max_n in [(5, 5), (7, 4)]:
            rc, _, _ = h023.rho_crit_info(q)
            for rho in (rc, 0.5):
                tr = h023.run_fft_h023_sweep(q, rho, max_n, eps_good=0.25)
                for mu_g, lb in zip(tr["good_haar_eps025"], tr["good_lb_kl_eps025"]):
                    self.assertGreaterEqual(mu_g + 1e-12, lb)

    def test_max_cyclic_gap_edge_cases(self) -> None:
        # All cold, all good, singleton, wrap-around gap
        self.assertEqual(h023.max_cyclic_gap(h023.np.array([False, False, False])), 3)
        self.assertEqual(h023.max_cyclic_gap(h023.np.array([True, True, True])), 0)
        self.assertEqual(h023.max_cyclic_gap(h023.np.array([False, True, False, False])), 3)
        # Wrap-around run of 3 falses across index 4, 5, 0
        self.assertEqual(
            h023.max_cyclic_gap(h023.np.array([False, True, False, True, False, False])), 3
        )

    def test_rho_H_and_rho_crit_root_residuals(self) -> None:
        for q in (5, 7, 11):
            rH = h023.rho_H(q)
            self.assertLess(abs(h023.geom_entropy(rH) - math.log(q)), 1e-12)
            rc, gc, lc = h023.rho_crit_info(q)
            self.assertLess(abs((2.0**gc - 1.0) - q ** (gc - 1.0)), 1e-12)
            self.assertLess(abs(rc - (1.0 - 1.0 / lc)), 1e-15)
            self.assertLess(rc, rH)

    def test_arc_bound_full_cycle_L_eq_qn(self) -> None:
        # Verify arc-to-point lower bound at L = q^n (full cycle sum = q^n) for q=5, n=2, rho=1/3
        q, n, rho = 5, 2, Fraction(1, 3)
        dq = h023.ord_mod(2, q)
        qn, qn1 = q**n, q ** (n + 1)
        theta = (Fraction(1, 1) - rho) ** dq
        pi_n = h023.direct_pi_exact_fraction(q, rho, n)
        g = pow(2, dq, qn1)
        lift, cur = [], 1
        for _ in range(qn):
            lift.append(((cur - 1) // q) % qn)
            cur = (cur * g) % qn1
        pW = [pi_n[lift[w]] for w in range(qn)]
        denom = Fraction(1, 1) - theta**qn
        gf = [(Fraction(1, 1) - theta) * (theta**t) / denom for t in range(qn)]
        pZ = [sum((gf[t] * pW[(z + t) % qn] for t in range(qn)), Fraction(0, 1)) for z in range(qn)]
        c_exact = Fraction(q, 1) * rho * ((Fraction(1, 1) - rho) ** (dq - 1))
        cw_min = rho * ((Fraction(1, 1) - rho) ** (dq - 1)) / (Fraction(1, 1) - theta)
        min_active_D = Fraction(qn1, 1) * cw_min * min(pZ)
        full_arc_sum = sum((Fraction(qn, 1) * pW[w] for w in range(qn)), Fraction(0, 1))
        self.assertEqual(full_arc_sum, Fraction(qn, 1))
        lb = c_exact * (theta ** (qn - 1)) * full_arc_sum
        self.assertGreater(lb, Fraction(0, 1))
        self.assertLessEqual(lb, min_active_D)

    def test_word_order_reversal_matches_lean(self) -> None:
        # Left-to-right tuple u matches right-to-left reversed composition
        q, m = 5, 3
        qm = q**m
        inv2 = pow(2, -1, qm)
        u = (2, 0, 1)
        nu, st = h023.syr_word_num_and_sum(q, u)
        lhs = (pow(inv2, st, qm) * nu) % qm
        # Apply stepZMod(u[2]) o stepZMod(u[1]) o stepZMod(u[0]) starting at 0
        y = 0
        for a in u:
            y = (pow(inv2, a + 1, qm) * (1 + q * y)) % qm
        self.assertEqual(lhs, y)


if __name__ == "__main__":
    unittest.main()
