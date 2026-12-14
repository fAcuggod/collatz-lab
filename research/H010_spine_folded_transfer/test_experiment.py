"""Unit tests for H010 exact Python oracle, nilpotency, L^2 conservation, Mod-9 law, and Rust parity."""

from __future__ import annotations

from fractions import Fraction
import json
from pathlib import Path
import unittest

import sys

H010_DIR = Path(__file__).resolve().parent
ROOT = H010_DIR.parents[1]
SRC = ROOT / "src"
for p in (str(H010_DIR), str(SRC)):
    if p not in sys.path:
        sys.path.insert(0, p)

import experiment as exp  # noqa: E402


class TestH010Oracle(unittest.TestCase):
    def test_track1_exact_and_nilpotency(self) -> None:
        res = exp.evaluate_track1_exact()
        self.assertEqual(len(res["nilpotency_checks"]), 4)
        self.assertTrue(all(row["exact_nilpotent"] for row in res["nilpotency_checks"]))
        self.assertEqual(res["pi2_times_63"], [0, 8, 16, 0, 11, 4, 0, 2, 22])

    def test_decimal_matches_fraction_r1_to_r6(self) -> None:
        pis_frac = exp.solve_pi_exact_fraction(6)
        h_dec = exp.solve_pi_decimal(6, prec=50)
        for r in range(1, 7):
            pi_d = exp.decimal_pi_full(h_dec[r], r)
            for y in range(3**r):
                diff = abs(float(pis_frac[r][y]) - float(pi_d[y]))
                self.assertLess(diff, 1e-15, f"Mismatch at r={r}, y={y}")

    def test_spine_odometer_period(self) -> None:
        for r in range(1, 5):
            M = 3**r
            cur = 0
            seen = set()
            for _ in range(M):
                seen.add(cur)
                cur = exp.sigma_step(cur) % M
            self.assertEqual(len(seen), M)
            self.assertEqual(cur, 0)
            self.assertEqual(pow(4, 3 ** (r - 1), 3 ** (r + 1)), 1 + 3**r)

    def test_mod9_dead_shadow_exhaustive(self) -> None:
        allowed = {(1, 5), (4, 8), (7, 2)}
        for y in range(1, 90):
            if y % 9 in (5, 7):
                c0 = exp.c0_branch(y)
                self.assertEqual(c0 % 3, 0)
                c1 = exp.sigma_step(c0)
                c2 = exp.sigma_step(c1)
                self.assertIn((c1 % 9, c2 % 9), allowed)
                self.assertFalse(c1 % 9 in (5, 7) and c2 % 9 in (5, 7))

    def test_rust_parity_if_present(self) -> None:
        if exp.NATIVE_RESULTS_PATH.exists():
            native = json.loads(exp.NATIVE_RESULTS_PATH.read_text(encoding="utf-8"))
            parity = exp.verify_rust_parity(native)
            self.assertLess(parity["max_density_rel_err_r1_10"], 1e-12)
            self.assertLess(parity["max_L_err_r1_10"], 1e-12)
            self.assertLess(parity["max_L3_root_err_r1_10"], 1e-12)
            self.assertLess(parity["max_KL_err_r1_10"], 1e-12)
            self.assertEqual(parity["deterministic_parity_count"], 12)
            eval_res = exp.evaluate_hypotheses(native)
            self.assertEqual(eval_res["H010-a"]["verdict"], "SUPPORTED_EMPIRICALLY")
            self.assertEqual(eval_res["H010-b"]["verdict"], "SUPPORTED_EMPIRICALLY")
            self.assertEqual(eval_res["H010-c"]["verdict"], "SUPPORTED_EMPIRICALLY")


if __name__ == "__main__":
    unittest.main()
