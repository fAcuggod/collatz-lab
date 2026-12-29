"""Unit tests for Hypothesis H019 exact Python oracle, brute-force verification, and Rust parity."""

from __future__ import annotations

from fractions import Fraction
import math
from pathlib import Path
import sys
import unittest

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import experiment as h019


class TestH019Oracle(unittest.TestCase):
    def test_wall6_binary_entropy_gap_and_supercritical_pairs(self) -> None:
        for q, n_max in ((5, 12), (7, 10), (11, 8)):
            rc = h019.rho_crit(float(q))
            for rho in (0.75 * rc, rc):
                self.assertLess(h019.binary_entropy(rho), math.log(2.0))
                self.assertGreater(h019.geom_entropy(rho), math.log(float(q)))
                p = h019.supercritical_p(q, rho, n_max)
                self.assertIsNotNone(p)
                assert p is not None
                self.assertGreater(p * h019.geom_entropy(rho), n_max * math.log(float(q)))
                self.assertLess(p, n_max)
                _, lb_lo = h019.wall6_stopping_diag_lb(q, rho, 4)
                _, lb_hi = h019.wall6_stopping_diag_lb(q, rho, n_max)
                self.assertGreater(lb_hi, lb_lo)

    def test_h019a_dp_matches_fraction_brute_force_including_anchor_and_z_nonzero(self) -> None:
        cases = [
            (5, Fraction(36, 100), 4, 0, "multiA_block_only"),
            (5, Fraction(36, 100), 4, 1, "multiA_block_only"),
            (5, Fraction(36, 100), 4, 1, "multiA_left_ballot"),
            (5, Fraction(27, 100), 5, 0, "multiA_left_ballot"),
            (7, Fraction(23, 100), 4, 0, "multiA_block_only"),
            (7, Fraction(23, 100), 4, 1, "multiA_left_ballot"),
        ]
        for q, rho_f, d, m, mode in cases:
            rho = float(rho_f)
            dp = h019.exact_multia_kernel_dp(q, rho, d, m, mode)
            bf = h019.brute_force_multia_kernel_fraction(q, rho_f, rho, d, m, mode)
            self.assertEqual(dp["total_words_exact"], bf["total_words_exact"])
            self.assertEqual(dp["max_slice_cnt_exact"], bf["max_slice_cnt_exact"])
            self.assertAlmostEqual(dp["kept_mass_W"], float(bf["kept_mass_W"]), delta=1e-13)
            self.assertAlmostEqual(dp["K_multi_max"], float(bf["K_multi_max"]), delta=1e-11)
            self.assertAlmostEqual(dp["K_multi_z0"], float(bf["K_multi_z0"]), delta=1e-11)
            self.assertAlmostEqual(dp["E2_multi_z0"], float(bf["E2_multi_z0"]), delta=1e-11)
            self.assertGreaterEqual(dp["R_z"], 1.0 - 1e-12)
            self.assertGreaterEqual(dp["K_multi_max"], dp["K_multi_z0"] - 1e-12)

    def test_h019b_dp_matches_fraction_brute_force_all_four_modes(self) -> None:
        # Exact rational cases spanning all 4 modes, including supercritical (n=4, p=3)
        # and verifying `S_t = A - R_{p-t}` left-vs.-right orientation difference.
        cases = [
            (5, Fraction(27, 100), 4, 3),
            (5, Fraction(36, 100), 5, 4),
            (7, Fraction(17, 100), 4, 3),
        ]
        for q, rho_f, n, p in cases:
            rho = float(rho_f)
            for mode in ("archimedean_cut", "super_total_only", "super_right_ballot", "super_left_ballot"):
                dp = h019.exact_tail_l2_dp(q, rho, n, p, mode)
                bf = h019.brute_force_tail_l2_fraction(q, rho_f, rho, n, p, mode)
                self.assertEqual(dp["active_residues"], bf["active_residues"])
                self.assertAlmostEqual(dp["kept_mass"], float(bf["kept_mass"]), delta=1e-13)
                self.assertAlmostEqual(dp["E2_tail"], float(bf["E2_tail"]), delta=1e-11)
                self.assertAlmostEqual(dp["E2_diag"], float(bf["E2_diag"]), delta=1e-11)
                self.assertAlmostEqual(dp["max_prob"], float(bf["max_prob"]), delta=1e-13)
                self.assertGreaterEqual(dp["E2_tail"] + 1e-12, dp["E2_diag"])

    def test_rust_parity_if_present(self) -> None:
        if not h019.DEFAULT_NATIVE_JSON.exists():
            self.skipTest("native_results.json not generated yet")
        summary = h019.verify_rust_results(h019.DEFAULT_NATIVE_JSON, h019.DEFAULT_SUMMARY_JSON)
        p = summary["parity"]
        self.assertGreaterEqual(p["h019a_overlaps"], 20)
        self.assertGreaterEqual(p["h019b_overlaps"], 20)
        self.assertEqual(p["h019a_int_mismatches"], 0)
        self.assertEqual(p["h019b_int_mismatches"], 0)
        self.assertLess(p["h019a_max_rel_err"], 1e-12)
        self.assertLess(p["h019b_max_rel_err"], 1e-12)


if __name__ == "__main__":
    unittest.main()
