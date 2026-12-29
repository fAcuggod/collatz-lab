"""Unit tests for Hypothesis H021 exact Python oracle and invariants."""

from __future__ import annotations

from fractions import Fraction
import math
from pathlib import Path
import sys
import unittest

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import experiment as h021  # noqa: E402


class TestH021ExactOracle(unittest.TestCase):
    def test_critical_parameters_and_w8_q5_p2(self) -> None:
        rc5 = h021.rho_crit(5.0)
        self.assertAlmostEqual(h021.phi_balance(5.0, h021.lam_crit(5.0)), 1.0, places=12)
        self.assertAlmostEqual(h021.geom_entropy(h021.rho_H(5.0)), math.log(5.0), places=12)
        # H021 Part 1: exact q = 5, p = 2 blowup threshold alpha_2 > 1
        self.assertGreater(h021.alpha_p(5.0, rc5, 2.0), 1.10)
        self.assertLess(h021.alpha_p(7.0, h021.rho_crit(7.0), 2.0), 1.0)
        # W3 fixedSpike base > 1 for q = 5, 7 (5 * rho_crit(5) ~ 1.8156, 7 * rho_crit(7) ~ 1.5967)
        self.assertGreater(5.0 * rc5, 1.81)
        self.assertGreater(7.0 * h021.rho_crit(7.0), 1.59)

    def test_w7_range_subspace_strict_monotonicity_and_fixed_spike(self) -> None:
        p1 = h021.verify_part1_walls_and_collapse()
        for row in p1["w7_range_subspace_and_spike"]:
            self.assertTrue(row["strictly_gt_prev"], f"Range monotonicity failed: {row}")
            self.assertTrue(row["spike_floor_ok"], f"fixedSpike floor failed: {row}")
        # Verify W8-Lp exact-sum AEP slice blowup at q = 5, p = 2
        w8_rows = p1["w8_aep_slice_q5_p2"]
        self.assertGreater(w8_rows[-1]["diag_l2_floor"], 5000.0)
        log_rates = [r["log_diag_l2_per_n"] for r in w8_rows]
        self.assertTrue(all(log_rates[i] < log_rates[i + 1] for i in range(len(log_rates) - 1)))
        self.assertLess(log_rates[-1], w8_rows[-1]["half_log_alpha2"])

    def test_part2_base_transfer_supermul_w4sharp_w10_and_shift(self) -> None:
        p2 = h021.verify_part2_frontier_w4sharp_w10()
        # baseTransferStep preserves Haar mean = 1 identically
        for row in p2["base_transfer_parity"]:
            self.assertLess(row["mean_err"], 1e-12, f"Mean error too large: {row}")
        # Supermultiplicativity of normMinDens, Bellman gamma_L monotonicity/<=1, and W4-Sharp bound
        for row in p2["frontier_and_bellman"]:
            self.assertTrue(row["supermul_ok"], f"Supermultiplicativity failed: {row}")
            self.assertTrue(row["w4_sharp_holds_at_max_n"], f"W4-Sharp failed: {row}")
            bell_vals = [row["bellman_gamma_L"][k] for k in sorted(row["bellman_gamma_L"], key=int)]
            self.assertTrue(all(0.0 < v <= 1.0 + 1e-12 for v in bell_vals), f"Bellman out of range: {row}")
            self.assertTrue(
                all(bell_vals[i] <= bell_vals[i + 1] + 1e-12 for i in range(len(bell_vals) - 1)),
                f"Bellman not nondecreasing: {row}",
            )
            if row["in_subcrit_entropy"]:
                self.assertLess(row["w4_sharp_ceiling"], 0.0)
        # W10 clipped cone mean strictly decreases below 1
        for row in p2["w10_clipped_cone"]:
            self.assertTrue(row["monotone_nonincreasing"], f"W10 monotonicity failed: {row}")
            self.assertLess(row["means_by_k"][-1], 0.99)
        # shiftQ single-cycle transitivity on Fin (q^r)
        for row in p2["shift_transitivity"]:
            self.assertTrue(row["transitive_single_cycle"], f"shiftQ not transitive: {row}")

    def test_part3_exact_fraction_log_fiber_factorization(self) -> None:
        for q, rho_f, n in (
            (5, Fraction(36, 100), 1),
            (5, Fraction(36, 100), 2),
            (7, Fraction(23, 100), 1),
        ):
            res = h021.verify_log_fiber_exact_fraction(q, rho_f, n)
            self.assertTrue(res["exp_to_lift_bijective"])
            self.assertTrue(res["fiber_coord_injective"])
            self.assertTrue(res["product_factorization_exact_ok"])
            self.assertTrue(res["outside_range_zero_exact_ok"])

    def test_part3_m1_identity_and_pinsker_bound(self) -> None:
        p3 = h021.verify_part3_log_fiber_and_m1()
        self.assertLess(p3["max_m1_identity_abs_err"], 1e-12)
        self.assertTrue(p3["all_pinsker_bounds_hold"])
        # Nonnegativity of per-level KL increment (ringKL_mono / condEntropyTGivenZ_ge_excess)
        for key, rows in p3["m1_sweeps"].items():
            for row in rows:
                self.assertGreaterEqual(row["kl_increment"], -1e-14, f"Negative KL increment in {key}: {row}")
                self.assertGreaterEqual(row["m1_rhs"], -1e-14, f"Negative M1 RHS in {key}: {row}")
        # Verify FFT cyclic correlation matches direct matrix sum to machine precision (q=5, n=3 -> qn=125)
        import numpy as np
        q, n, rho = 5, 3, h021.rho_crit(5.0)
        dq = h021.mult_order(2, q)
        qn, qn1 = q ** n, q ** (n + 1)
        g = pow(2, dq, qn1)
        exp_to_lift = np.array([((pow(g, w, qn1) - 1) // q) % qn for w in range(qn)], dtype=np.int64)
        pi_n = h021.exact_pi_fin_numpy(q, rho, n)
        log_base = pi_n[exp_to_lift]
        theta = (1.0 - rho) ** dq
        fg = np.array([(1.0 - theta) * (theta ** t0) / (1.0 - theta ** qn) for t0 in range(qn)], dtype=np.float64)
        idx = (np.arange(qn)[:, None] + np.arange(qn)[None, :]) % qn
        direct_conv = np.sum(log_base[idx] * fg[None, :], axis=1)
        fft_conv = np.fft.ifft(np.fft.fft(log_base) * np.conj(np.fft.fft(fg))).real
        self.assertLess(float(np.max(np.abs(direct_conv - fft_conv))), 1e-14)


if __name__ == "__main__":
    unittest.main()
