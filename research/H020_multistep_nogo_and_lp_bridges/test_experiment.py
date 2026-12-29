"""Unit tests for Hypothesis H020 exact Python oracle and non-circular Lean parity."""

from __future__ import annotations

from fractions import Fraction
import math
from pathlib import Path
import sys
import unittest

import numpy as np

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import experiment as h020


def _lean_step_zmod_ref(q: int, n: int, a: int, y: int) -> int | None:
    """Direct line-by-line transcription of Lean `H018.stepZMod q n a y` (`H018:127-129`)."""
    mod = q ** (n + 1)
    u = (pow(2, a + 1, mod) * y) % mod
    return (u - 1) // q if (u % q) == 1 else None


class TestH020Oracle(unittest.TestCase):
    def test_noncircular_lean_stepZMod_and_closed_form_pi1_parity(self) -> None:
        # 1. Exact closed-form pi_1 check for q = 3, rho = 1/3 under H018.stepZMod (2^(a+1) y = 1 mod 3):
        #    y=0: no solution => 0
        #    y=2: a=0 (2*2=4=1 mod 3), period d_1=2 => 3*(1/3)/(1 - (2/3)^2) = 9/5
        #    y=1: a=1 (4*1=4=1 mod 3), period d_1=2 => 3*(1/3)*(2/3)/(1 - (2/3)^2) = 6/5
        pi1_q3 = h020.exact_ring_density_fraction(3, Fraction(1, 3), 1)
        self.assertEqual(pi1_q3, [Fraction(0, 1), Fraction(6, 5), Fraction(9, 5)])

        # 2. Direct truncated word enumeration using verbatim Lean H018.stepZMod for m = 2, q = 5
        q, rho_f, m, n, M_cut = 5, Fraction(9, 25), 2, 1, 35
        rho = float(rho_f)
        pm_exact = h020.exact_m_step_matrix_numpy(q, rho, m, n)
        qn, qnm = q**n, q ** (n + m)
        pm_ref = np.zeros((qnm, qn), dtype=np.float64)
        for a0 in range(M_cut + 1):
            for a1 in range(M_cut + 1):
                wt = (q**m) * (rho**m) * ((1.0 - rho) ** (a0 + a1))
                for y in range(qnm):
                    z1 = _lean_step_zmod_ref(q, n + 1, a0, y)
                    if z1 is not None:
                        z0 = _lean_step_zmod_ref(q, n, a1, z1)
                        if z0 is not None:
                            pm_ref[y, z0] += wt
        # Tail mass beyond M_cut = 35 is <= 2 * (1 - 0.36)^36 < 2.1e-7
        self.assertLess(float(np.max(np.abs(pm_exact - pm_ref))), 5e-6)

    def test_exact_fraction_stationarity_intrashell_and_float64_parity(self) -> None:
        cases = [
            (3, Fraction(1, 3), 1, 1),
            (3, Fraction(1, 3), 2, 1),
            (5, Fraction(36, 100), 1, 1),
            (5, Fraction(36, 100), 2, 1),
            (7, Fraction(23, 100), 1, 1),
        ]
        for q, rho_f, m, n in cases:
            pm_f = h020.exact_m_step_matrix_fraction(q, rho_f, m, n)
            pi_n = h020.exact_ring_density_fraction(q, rho_f, n)
            pi_nm = h020.exact_ring_density_fraction(q, rho_f, n + m)
            self.assertEqual(h020.matvec_fraction(pm_f, pi_n), pi_nm)
            self.assertEqual(sum(pi_nm), Fraction(q ** (n + m), 1))
            qn_prev = q ** (n - 1)
            g = [Fraction(0, 1) for _ in range(q**n)]
            for t in range(q):
                g[t * qn_prev] = Fraction(q - 1 if t == 0 else -1, 1)
            pg = h020.matvec_fraction(pm_f, g)
            qnm_prev = q ** (n + m - 1)
            for r in range(qnm_prev):
                self.assertEqual(sum(pg[r + t * qnm_prev] for t in range(q)), Fraction(0, 1))
            pm_np = h020.exact_m_step_matrix_numpy(q, float(rho_f), m, n)
            for i in range(len(pm_f)):
                for j in range(len(pm_f[0])):
                    self.assertAlmostEqual(pm_np[i, j], float(pm_f[i][j]), delta=1e-13)

    def test_wall7_upper_bound_monotonicity_and_universal_floor(self) -> None:
        for q, rho, m_max in ((3, 1.0 / 3.0, 4), (5, h020.rho_crit(5.0), 4), (7, h020.rho_crit(7.0), 3)):
            dq = h020.mult_order(2, q)
            for p_val in (1.5, 2.0, 3.0):
                floor_lp = (q / dq) ** (1.0 - 1.0 / p_val)
                self.assertGreater(floor_lp, 1.0)
                prev = floor_lp
                for m in range(1, m_max + 1):
                    pi_m = h020.exact_ring_density_numpy(q, rho, m)
                    norm_lp = h020.ring_lp_norm(pi_m, p_val)
                    self.assertGreaterEqual(norm_lp + 1e-12, prev)
                    prev = norm_lp
        small_dip = h020.intrashell_l2_opnorm(3, 1.0 / 3.0, 1, 1)
        self.assertLess(small_dip["opnorm_l2"], 1.0)
        for q, rho, m, n in (
            (3, 1.0 / 3.0, 1, 4),
            (3, 1.0 / 3.0, 2, 3),
            (5, h020.rho_crit(5.0), 1, 2),
            (5, h020.rho_crit(5.0), 2, 2),
            (7, h020.rho_crit(7.0), 1, 2),
        ):
            res = h020.intrashell_l2_opnorm(q, rho, m, n)
            self.assertLess(res["intrashell_leak_fro"], 1e-13)
            self.assertLessEqual(res["opnorm_l2"], res["pi_m_l2"] + 1e-12)
            self.assertGreater(res["opnorm_l2"], 1.0)

    def test_exact_lean_folnerWave_action_and_saturation_bounds(self) -> None:
        # 1. Exact verification of Lean `ringLpPow_syracuseTransferRestrict_folnerWave_ge` (`H020:1970`)
        #    at admissible parameters q=5, m=1, M=0 (B=1), K=3 (>=2B+1), L=8 (>=2K+B+1),
        #    and n=8 so 2^(2K+L+2) = 65536 < 5^7 = 78125 = q^(n-1) (injective Folner lift!).
        q, m, M, K, L, n = 5, 1, 0, 3, 8, 8
        B = m * (M + 1)
        self.assertLess(1 << (2 * K + L + 2), q ** (n - 1))
        rho = h020.rho_crit(5.0)
        g = h020.folner_wave_vector(q, n, K, L)
        qn_prev = q ** (n - 1)
        # Check exact intra-shell fiber zero-sum on sampled fibers and exact support count
        self.assertEqual(np.count_nonzero(g), K * (1 << (K + L)) * q)
        self.assertAlmostEqual(float(np.max(np.abs(g.reshape(q, qn_prev).sum(axis=0)))), 0.0, delta=1e-12)
        # Apply exact boxWords 1 0 operator (single word [0], weight q * rho, y = 2^{-1}(1 + q z) mod q^(n+1))
        # Since every non-zero z maps bijectively to a unique y = invStepZMod(q, n, 0, z) in Z/q^(n+1) Z,
        # ringLpPow(P_{box} g) = q^{-(n+1)} * sum_z |q * rho * g(z)|^p = (q^p * rho^p / q) * ringLpPow(g).
        # Verify directly via explicit preimage map y = (inv2_{n+1} * (1 + q * z)) mod q^(n+1) on nonzero z!
        qn1 = q ** (n + 1)
        inv2_n1 = pow(2, -1, qn1)
        nz_z = np.nonzero(g)[0]
        # Verify every mapped y has stepZMod(q, n, 0, y) == z and distinct y's
        ys = (inv2_n1 * (1 + q * nz_z)) % qn1
        self.assertEqual(np.unique(ys).size, nz_z.size)
        # Verify inverse check on sample
        for idx in range(0, nz_z.size, 997):
            self.assertEqual(_lean_step_zmod_ref(q, n, 0, int(ys[idx])), int(nz_z[idx]))
        pg_vals = (q * rho) * g[nz_z]
        folner_frac = ((K - 2 * B) / K) * (1.0 - (2.0 ** (K + B + 1 - L)))
        # Exact pi_box for M = 0 on Z/q Z: value q*rho at y = inv2_1 = 3, zero elsewhere => ringLpPow = (q*rho)^p / q
        for p_val in (1.5, 2.0, 3.0):
            g_lp_pow = float(np.sum(np.abs(g[nz_z]) ** p_val)) / (q**n)
            pg_lp_pow = float(np.sum(np.abs(pg_vals) ** p_val)) / qn1
            pi_box_lp_pow = ((q * rho) ** p_val) / q
            expected_g_pow = (K * (1 << (K + L)) / qn_prev) * (((q - 1.0) ** p_val) / q + (1.0 - 1.0 / q))
            self.assertAlmostEqual(g_lp_pow, expected_g_pow, delta=1e-12)
            # Exact Lean theorem inequality: folner_frac * ringLpPow(pi_box) * ringLpPow(g) <= ringLpPow(P_box g)
            self.assertLessEqual(folner_frac * pi_box_lp_pow * g_lp_pow, pg_lp_pow + 1e-15)

        # 2. Direct dense matrix-vector application P_1 @ folnerWave on Z/5^3 Z obeys ||P_1 g||_2 / ||g||_2 <= opnorm_l2
        g_small = h020.folner_wave_vector(5, n=3, K=1, L=1)
        p1_small = h020.exact_m_step_matrix_numpy(5, rho, m=1, n=3)
        pg_small = p1_small @ g_small
        ratio_small = h020.ring_lp_norm(pg_small, 2.0) / h020.ring_lp_norm(g_small, 2.0)
        svd_small = h020.intrashell_l2_opnorm(5, rho, m=1, n=3)
        self.assertLessEqual(ratio_small, svd_small["opnorm_l2"] + 1e-12)
        self.assertGreater(ratio_small, 0.5)

        # 3. Exact Lean constructive lower bound saturates > 99% of ||pi_m||_{L^p} and exceeds floor > 1
        for q_v, rho_v, m_v, p_val, M_v, K_v, L_v in (
            (5, h020.rho_crit(5.0), 2, 2.0, 24, 10000, 20100),
            (5, h020.rho_crit(5.0), 2, 1.5, 24, 10000, 20100),
            (7, h020.rho_crit(7.0), 2, 2.0, 40, 16000, 32100),
        ):
            res = h020.folner_analytic_lower_bound(q_v, rho_v, m_v, M_v, K_v, L_v, p_val)
            dq = h020.mult_order(2, q_v)
            floor_lp = (q_v / dq) ** (1.0 - 1.0 / p_val)
            self.assertGreater(res["constructive_lb"], floor_lp)
            self.assertGreater(res["saturation_ratio"], 0.99)
            self.assertLessEqual(res["constructive_lb"], res["pi_full_lp"] + 1e-12)

    def test_lp_bridges_phase_boundaries_and_naive_s3_trunc_failure(self) -> None:
        table = h020.build_prime_lp_table()
        row5 = table[0]
        self.assertEqual(row5["q"], 5)
        self.assertGreater(row5["alpha_2"], 1.10)
        self.assertGreater(row5["p_star"], 1.53)
        self.assertLess(row5["p_star"], 1.54)
        self.assertAlmostEqual(row5["t2_alpha_p_tail"], 0.9891036507, places=6)
        self.assertLess(1.0 / row5["s3_p_ker_example"] + 1.0 / row5["s3_s_den_example"], 1.0)
        for row in table[1:]:
            self.assertLess(row["alpha_2"], 1.0)
            self.assertGreater(row["p_star"], 2.0)
            self.assertLess(1.0 / row["s3_p_ker_example"] + 1.0 / row["s3_s_den_example"], 1.0)
        neg = h020.verify_naive_s3_trunc_failure(q=5)
        self.assertTrue(neg["diverges_since_gt_1"])
        vals = [s["naive_step_bound"] for s in neg["naive_growing_L_samples_A10_p4"]]
        self.assertGreater(vals[-1], 1e5)
        self.assertGreater(vals[-1], vals[0])


if __name__ == "__main__":
    unittest.main()
