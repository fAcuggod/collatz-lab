"""Unit tests for H005 spectral modular survival, rational PF certificates, and DP."""

from __future__ import annotations

from fractions import Fraction
import math
from pathlib import Path
import sys
import unittest

import numpy as np

_THIS_DIR = Path(__file__).resolve().parent
if str(_THIS_DIR) not in sys.path:
    sys.path.insert(0, str(_THIS_DIR))

from experiment import (  # noqa: E402
    COS_QUANT_DEN,
    TARGET_MODULI,
    build_fourier_v0_matrices,
    check_deterministic_escape_and_contraction,
    count_n0_dp,
    exact_rho_cauchy,
    exact_sqrt_rho_Q_per_orbit,
    explicit_theorem1_constants,
    minimal_upper_pairs_up_to_k,
    propose_pf_vector_per_orbit,
    quadratic_interval_max,
    rational_cos_upper_bound,
    theorem2_ballot_lower_bound,
    verified_density_window,
    verify_pf_certificate_exact,
)


def brute_force_n0(k: int, m: int, d: int, a: int) -> int:
    """Exhaustive bit-subset brute force count for N_0^{(a)}(k, m; d)."""
    from itertools import combinations

    cnt = 0
    for idxs in combinations(range(k), m):
        c_val = sum((a ** (m - 1 - j)) * (1 << pos) for j, pos in enumerate(idxs))
        if c_val % d == 0:
            cnt += 1
    return cnt


class TestH005SpectralSurvival(unittest.TestCase):
    def test_fourier_basis_majorant_and_collisions(self) -> None:
        # Include prime and composite moduli (including a=5, d=3 and composite d=21, d=35, d=295)
        cases = [(3, 5), (3, 13), (3, 35), (3, 295), (5, 3), (5, 21), (7, 15)]
        for a, d in cases:
            th = 1.0 / math.log2(a)
            for phi in (0.0, 0.73, 2.41):
                B, Q = build_fourier_v0_matrices(d, a=a, theta=th, phi=phi)
                B2 = B @ B
                diff = float(np.max(np.abs(B2) - Q.T))
                self.assertLess(diff, 1e-12, f"Majorant violated for a={a}, d={d}, phi={phi}")
                rho_B = float(np.max(np.abs(np.linalg.eigvals(B))))
                rho_Q = float(np.max(np.abs(np.linalg.eigvals(Q))))
                self.assertLessEqual(rho_B * rho_B, rho_Q + 1e-11)

    def test_deterministic_2adic_escape_including_t0_and_composite(self) -> None:
        # d <= a^2 + 4 forces T = 0 and S = empty
        res_t0 = check_deterministic_escape_and_contraction(13, a=3, theta=0.6)
        self.assertEqual(res_t0["T"], 0)
        self.assertEqual(res_t0["S_size"], 0)
        self.assertLessEqual(res_t0["q_T1_inf_norm"], res_t0["upper_bound"] + 1e-12)

        # Composite d > a^2 + 4 with gcd(z, d) > 1 elements inside S (T >= 1)
        for a, d in [(3, 295), (3, 1631), (5, 77), (7, 65)]:
            res = check_deterministic_escape_and_contraction(d, a=a, theta=0.5)
            self.assertGreaterEqual(res["T"], 1)
            self.assertEqual(res["qs_T_max"], 0.0)
            self.assertLessEqual(res["q_T1_inf_norm"], res["upper_bound"] + 1e-12)

    def test_rational_cos_and_concave_quadratic_interval_max(self) -> None:
        for d in (3, 5, 7, 15, 47, 295, 1909):
            for z in range(1, d):
                c_z = rational_cos_upper_bound(z, d, quant_den=COS_QUANT_DEN)
                true_val = abs(math.cos(math.pi * z / d))
                self.assertGreaterEqual(float(c_z), true_val)
                self.assertLess(c_z, Fraction(1))

        # Concave quadratic whose interior vertex lies strictly inside (theta_-, theta_+)
        # q(theta) = -10*(theta - 0.5)^2 + 3 = -10*theta^2 + 10*theta + 0.5, max = 3 at 0.5
        val = quadratic_interval_max(Fraction(-10), Fraction(10), Fraction(1, 2), Fraction(2, 5), Fraction(3, 5))
        self.assertEqual(val, Fraction(3))
        # Boundary case when concave vertex lies outside interval
        val_edge = quadratic_interval_max(Fraction(-10), Fraction(10), Fraction(1, 2), Fraction(3, 5), Fraction(4, 5))
        self.assertEqual(val_edge, Fraction(29, 10))

    def test_dp_vs_bruteforce_and_referee_counterexamples(self) -> None:
        for a, d in [(3, 5), (3, 13), (5, 3), (5, 7), (7, 5)]:
            for k in range(3, 12):
                for m in range(1, k):
                    if ((1 << k) - (a**m)) % d == 0:
                        self.assertEqual(count_n0_dp(k, m, d, a=a), brute_force_n0(k, m, d, a=a))

        # Exact counterexamples showing why compact theta subset (0, 1) and k >= k0 are needed:
        self.assertEqual(count_n0_dp(3, 1, 3, a=5), 0)
        self.assertEqual(count_n0_dp(5, 1, 3, a=5), 0)
        self.assertEqual(count_n0_dp(2, 1, 3, a=7), 0)
        # Confirm they sit outside the k_cut=100 compact density windows:
        th5_lo, _ = verified_density_window(5, 100)
        self.assertLess(Fraction(1, 5), th5_lo)

    def test_all_target_moduli_pass_exact_rational_pf_certification(self) -> None:
        for a, mods in TARGET_MODULI.items():
            th_m, th_p = verified_density_window(a, k_cut=100)
            th_mid = float((th_m + th_p) / 2)
            for d in mods:
                h_int = propose_pf_vector_per_orbit(d, a=a, theta_mid=th_mid, iters=700)
                cert = verify_pf_certificate_exact(d=d, a=a, h_int=h_int, k_cut=100, run_full_dp=True)
                self.assertLess(cert.lambda_max_num, cert.lambda_max_den)
                self.assertGreaterEqual(cert.k0, 100)
                self.assertGreater(cert.dp_pairs_checked, 0)
                if a == 3 and d == 13:
                    self.assertGreater(count_n0_dp(112, 70, 13, a=3), 0)
                    self.assertEqual(cert.obstructions, [[8, 5]])
                    self.assertEqual(cert.window_obstructions, [[8, 5]])
                if a == 5 and d == 21:
                    self.assertGreaterEqual(cert.window_pairs_checked, 3)
                    for k_w, m_w in ((136, 58), (178, 76), (210, 90)):
                        self.assertGreater(count_n0_dp(k_w, m_w, 21, a=5), 0)
                    self.assertEqual(cert.window_obstructions, [])

    def test_theorem1_constants_and_explicit_threshold(self) -> None:
        for a in (3, 5, 7):
            th_m, th_p = verified_density_window(a, k_cut=100)
            info = explicit_theorem1_constants(a, th_m, th_p)
            self.assertGreater(info["C"], 0.0)
            self.assertGreater(info["p_kill"], 0.0)
            self.assertGreater(info["k0"], 0)
            for k_test in (info["k0"], 2 * info["k0"]):
                d_cap = int(math.exp(info["C"] * math.sqrt(k_test)))
                self.assertGreaterEqual(d_cap, 3)
                log_err = math.log(d_cap - 1) + math.log(k_test + 1) + 0.5 * k_test * math.log1p(-info["p_kill"])
                self.assertLess(log_err, 0.0)
            k_dp = 120
            m_dp = int(round(float((th_m + th_p) / 2) * k_dp))
            self.assertGreater(count_n0_dp(k_dp, m_dp, 11, a=a), 0)

    def test_theorem2_ballot_lower_bound_even_and_odd_k(self) -> None:
        even_res = theorem2_ballot_lower_bound(24, 15, a=3)
        odd_res = theorem2_ballot_lower_bound(23, 14, a=3)
        for res in (even_res, odd_res):
            self.assertGreater(res["single_loop_lb"], 0.0)
            self.assertLess(res["single_loop_lb"], 1.0)
            self.assertGreaterEqual(res["R"], 1)
            self.assertGreater(res["max_z_over_d"], 0.0)
            self.assertLess(res["max_z_over_d"], 0.5)

    def test_per_orbit_pf_and_cauchy_grid_resolution(self) -> None:
        orbit_bounds = exact_sqrt_rho_Q_per_orbit(7, a=3, theta=1 / math.log2(3), iters=900)
        self.assertLessEqual(orbit_bounds["lo"], orbit_bounds["rayleigh"] + 1e-12)
        self.assertLessEqual(orbit_bounds["rayleigh"], orbit_bounds["hi"] + 1e-12)
        self.assertLess(orbit_bounds["hi"], 1.0)
        rho_36 = exact_rho_cauchy(7, a=3, theta=1 / math.log2(3), n_phi=36)
        rho_360 = exact_rho_cauchy(7, a=3, theta=1 / math.log2(3), n_phi=360)
        self.assertLess(abs(rho_36 - rho_360), 1e-3)


if __name__ == "__main__":
    unittest.main()
