"""Unit tests for Hypothesis H018 exact Python oracle and Rust parity checks."""

from __future__ import annotations

from fractions import Fraction
import math
from pathlib import Path
import sys
import unittest

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import experiment as h018


class TestH018Oracle(unittest.TestCase):
    def test_d1_four_threshold_chain_and_identity(self) -> None:
        res = h018.verify_d1_identity((5, 7, 11, 13, 17, 101, 1009))
        self.assertLess(res["max_identity_err"], 1e-13)
        self.assertGreater(res["rows"][-1]["H_minus_log_q"], 0.99)
        for row in res["rows"]:
            self.assertGreater(row["H_minus_log_q"], 0.0)
            self.assertGreater(row["dkl_half_at_crit"], 0.0)
            self.assertGreater(row["dark_band_width"], 0.0)

    def test_h018a_dp_matches_brute_force_exact(self) -> None:
        cases = [
            (5, h018.rho_crit(5.0), 4, 0, "fixed_sum"),
            (5, h018.rho_crit(5.0), 4, 1, "fixed_sum"),
            (5, h018.rho_crit(5.0), 4, 0, "prefix_balanced"),
            (7, h018.rho_crit(7.0), 3, 0, "fixed_sum"),
            (7, h018.rho_crit(7.0), 3, 1, "prefix_balanced"),
        ]
        for q, rho, d, m, mode in cases:
            dp = h018.exact_word_kernel_dp(q, rho, d, m, mode)
            bf_tot, bf_max, bf_sq = h018.brute_force_word_kernel(q, rho, d, m, mode)
            self.assertEqual(dp["total_words_exact"], bf_tot)
            self.assertEqual(dp["max_cnt_exact"], bf_max)
            self.assertEqual(dp["sum_sq_cnt_exact"], bf_sq)
            if mode == "fixed_sum":
                self.assertEqual(dp["total_words_exact"], math.comb(dp["A"] - 1, d - 1))

    def test_h018b_exact_fraction_conservation(self) -> None:
        for q, r_max in ((5, 4), (7, 3)):
            rho_f = Fraction(3, 10)
            lvls = h018.exact_dark_band_metrics(q, r_max, rho_f)
            self.assertIsNone(lvls[0]["tv1"])
            self.assertIsNone(lvls[0]["marginal_err"])
            for lvl in lvls:
                self.assertLess(lvl["mass_err"], 1e-15)
                if lvl["r"] >= 2:
                    self.assertLess(lvl["marginal_err"], 1e-15)
                    self.assertGreaterEqual(lvl["tv1"], 0.0)

    def test_d3_concrete_kernel_beats_true_as_d_grows(self) -> None:
        rho7 = h018.rho_crit(7.0)
        r3 = h018.exact_word_kernel_dp(7, rho7, 3, 0, "fixed_sum")
        r5 = h018.exact_word_kernel_dp(7, rho7, 5, 0, "fixed_sum")
        self.assertGreater(r5["K_concrete_B1"], r3["K_concrete_B1"] * 3.0)
        self.assertLess(r5["ratio_true_over_concrete"], r3["ratio_true_over_concrete"])

    def test_rust_parity_if_present(self) -> None:
        if not h018.DEFAULT_NATIVE_JSON.exists():
            self.skipTest("native_results.json not generated yet")
        summary = h018.verify_rust_results(h018.DEFAULT_NATIVE_JSON, h018.DEFAULT_SUMMARY_JSON)
        self.assertGreaterEqual(summary["parity"]["h018a_exact_int_overlaps"], 20)
        self.assertGreaterEqual(summary["parity"]["h018b_float_oracle_levels"], 40)
        self.assertLess(summary["parity"]["h018a_max_rel_err"], 1e-12)
        self.assertLess(summary["parity"]["h018b_max_rel_err"], 1e-11)


if __name__ == "__main__":
    unittest.main()
