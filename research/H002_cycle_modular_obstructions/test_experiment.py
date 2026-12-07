"""Unit tests for H002 modular cycle obstructions, exact DP, trace, and CRT helpers."""

from __future__ import annotations

from fractions import Fraction
import math
from pathlib import Path
import sys
import tempfile
import unittest

_THIS_DIR = Path(__file__).resolve().parent
_REPO_ROOT = _THIS_DIR.parents[1]
for path in (_REPO_ROOT / "src", _THIS_DIR):
    if str(path) not in sys.path:
        sys.path.insert(0, str(path))

from collatz_lab.cycles.equation import cycle_solution  # noqa: E402
from experiment import (  # noqa: E402
    _exact_rel_dev,
    brute_force_residues_mod_d,
    count_residues_mod_d,
    is_prime_exact_64,
    minimal_upper_k,
    render_figure,
    run_full_experiment,
    spectral_radii_v0,
    trace_zero_count_mod_d,
    trial_prime_factors,
    upper_cf_pairs,
    verify_coset_invariance,
)


class TestExactPairsAndFactoring(unittest.TestCase):
    """Tests for minimal_upper_k, CF semiconvergents, primality, and trial factoring."""

    def test_minimal_upper_k_exact_integer_inequality(self) -> None:
        for m in range(1, 200):
            k = minimal_upper_k(m)
            self.assertLess(1 << (k - 1), 3**m)
            self.assertGreater(1 << k, 3**m)

    def test_upper_cf_pairs_exact_up_to_65(self) -> None:
        pairs = upper_cf_pairs(65)
        self.assertEqual(
            pairs,
            [
                (2, 1, "convergent"),
                (5, 3, "semiconvergent"),
                (8, 5, "convergent"),
                (27, 17, "semiconvergent"),
                (46, 29, "semiconvergent"),
                (65, 41, "convergent"),
            ],
        )
        self.assertNotIn((13, 8, "semiconvergent"), pairs)
        self.assertNotIn((13, 8, "convergent"), pairs)

    def test_primality_and_factorization(self) -> None:
        self.assertFalse(is_prime_exact_64(561))  # Carmichael number
        self.assertTrue(is_prime_exact_64(13))
        self.assertTrue(is_prime_exact_64(17021))
        self.assertFalse(is_prime_exact_64((1 << 65) - 3**41))

        facs_295, rem_295 = trial_prime_factors(295, 3000)
        self.assertEqual(facs_295, [(5, 1), (59, 1)])
        self.assertEqual(rem_295, 1)

        facs_1631, rem_1631 = trial_prime_factors(1631, 3000)
        self.assertEqual(facs_1631, [(7, 1), (233, 1)])
        self.assertEqual(rem_1631, 1)

        facs_1909, rem_1909 = trial_prime_factors(1909, 3000)
        self.assertEqual(facs_1909, [(23, 1), (83, 1)])
        self.assertEqual(rem_1909, 1)

        facs_65, rem_65 = trial_prime_factors((1 << 65) - 3**41, 3000)
        self.assertEqual(facs_65, [(19, 1), (29, 1)])
        self.assertGreater(rem_65, 1)

        facs_pow, rem_pow = trial_prime_factors(45, 3000)
        self.assertEqual(facs_pow, [(3, 2), (5, 1)])
        self.assertEqual(rem_pow, 1)

        facs_m20, rem_m20 = trial_prime_factors((1 << 20) - 1, 3000)
        self.assertEqual(facs_m20, [(3, 1), (5, 2), (11, 1), (31, 1), (41, 1)])
        self.assertEqual(rem_m20, 1)


class TestTrack1ExactDPAndTrace(unittest.TestCase):
    """Tests for 3-way DP == BF == affine trace equivalence and cycle detection."""

    def test_positive_detection_on_negative_cycle_minus_17(self) -> None:
        # Cycle starting at -17 has parity vector of length 11 with 7 ones, D = -139.
        vec = (1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0)
        self.assertEqual(cycle_solution(vec), Fraction(-17, 1))
        self.assertEqual((1 << 11) - 3**7, -139)

        dp = count_residues_mod_d(11, 7, 139)
        bf = brute_force_residues_mod_d(11, 7, 139)
        self.assertEqual(dp, bf)
        self.assertGreaterEqual(dp[0], 11)
        self.assertEqual(dp[0] % 11, 0)

    def test_trivial_repeated_cycle_4_2_caveat(self) -> None:
        # gcd(4, 2) = 2 > 1, so periodic [1, 0, 1, 0] and [0, 1, 0, 1] give N_0 >= 2
        # without 4 dividing N_0.
        self.assertEqual(cycle_solution((1, 0, 1, 0)), Fraction(1, 1))
        self.assertEqual(cycle_solution((0, 1, 0, 1)), Fraction(2, 1))
        dp = count_residues_mod_d(4, 2, 7)
        bf = brute_force_residues_mod_d(4, 2, 7)
        self.assertEqual(dp, bf)
        self.assertEqual(dp[0], 2)
        self.assertNotEqual(dp[0] % 4, 0)

    def test_three_way_equivalence_bf_dp_trace_and_cosets(self) -> None:
        cases = [(4, 2, 7), (5, 3, 5), (7, 4, 47), (8, 5, 13), (10, 6, 5), (12, 7, 23), (13, 8, 7)]
        for k, m, d in cases:
            dp = count_residues_mod_d(k, m, d)
            bf = brute_force_residues_mod_d(k, m, d)
            tr_n0, all_eq = trace_zero_count_mod_d(k, m, d)
            self.assertEqual(dp, bf)
            self.assertEqual(sum(dp), math.comb(k, m))
            self.assertTrue(all_eq)
            self.assertEqual(tr_n0, dp[0])
            if math.gcd(k, m) == 1:
                self.assertEqual(dp[0] % k, 0)
            self.assertTrue(verify_coset_invariance(k, m, d))

        self.assertEqual(count_residues_mod_d(8, 5, 13)[0], 0)

    def test_trace_distinguishes_non_divisor(self) -> None:
        # 5 does not divide 2^8 - 3^5 = 13, so F_v is not a pure translation mod 5.
        dp = count_residues_mod_d(8, 5, 5)
        tr_sum_div_5, all_eq = trace_zero_count_mod_d(8, 5, 5)
        self.assertFalse(all_eq and tr_sum_div_5 == dp[0] and (dp[0] * 5 == math.comb(8, 5)))
        # In fact, when 3^m != 2^k (mod d), every F_v has 1 unique fixed point so sum(diag) == C(k, m).
        self.assertNotEqual(dp[0], tr_sum_div_5)

    def test_spectral_and_smoke_run_and_validation(self) -> None:
        rho_s, rho_c = spectral_radii_v0(13, 1.0 / math.log2(3.0), cauchy_grid=60)
        self.assertGreater(rho_s, 0.0)
        self.assertLess(rho_s, 1.0)
        self.assertGreaterEqual(rho_c + 1e-12, rho_s)

        out = run_full_experiment(
            max_m=14, max_d=300, fixed_max_k=30, generate_plot=False
        )
        self.assertTrue(out["track1"].all_passed)
        self.assertGreater(len(out["t23"]["single_obs"]), 0)
        self.assertTrue(
            any(
                o.category == "crt_composite_obstruction" and (o.k, o.m, o.d) == (10, 6, 295)
                for o in out["t23"]["crt_obs"]
            )
        )
        self.assertIn(13, out["t23"]["spectral_summary"])

        # Composite coset/orbit invariance (exercises gcd(c_v, d) > 1 branch)
        self.assertTrue(verify_coset_invariance(10, 6, 295))

        # Edge cases m=0, m=k, d=1 in DP and trace
        self.assertEqual(count_residues_mod_d(5, 0, 5), [1, 0, 0, 0, 0])
        self.assertEqual(count_residues_mod_d(5, 5, 5), brute_force_residues_mod_d(5, 5, 5))
        self.assertEqual(count_residues_mod_d(5, 3, 1), [10])
        self.assertEqual(trace_zero_count_mod_d(5, 5, 1), (1, True))

        # Large-int _exact_rel_dev must never raise ZeroDivisionError or OverflowError
        val_giant = _exact_rel_dev(1, (1 << 1200) + 1, 1 << 1300)
        self.assertGreater(val_giant, 0.0)
        # diff = |(1 << 1200) + 1 - (1 << 1200)| = 1 -> 1 / 2^1200 underflows cleanly to 0.0
        val_tiny = _exact_rel_dev(1, (1 << 1200) + 1, 1 << 1200)
        self.assertEqual(val_tiny, 0.0)

        with tempfile.TemporaryDirectory() as tmpdir:
            fig_path = render_figure(out["t23"], Path(tmpdir) / "smoke.png")
            self.assertTrue(fig_path.exists())
            self.assertGreater(fig_path.stat().st_size, 1024)

        with self.assertRaises(ValueError):
            minimal_upper_k(0)
        with self.assertRaises(ValueError):
            count_residues_mod_d(5, 3, 6)  # not coprime to 6
        with self.assertRaises(ValueError):
            count_residues_mod_d(5, 6, 5)  # m > k
        with self.assertRaises(ValueError):
            is_prime_exact_64(1 << 64)


if __name__ == "__main__":
    unittest.main()
