"""Unit tests and 3-way exact verification for H004 Meet-in-the-Middle & generalized T_{a,c}."""

from __future__ import annotations

import math
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import experiment as exp  # noqa: E402


class TestH004MitMAndGeneralizedCycles(unittest.TestCase):
    def test_exact_upper_pairs_and_coprimality(self) -> None:
        for a in (3, 5, 7):
            pairs = exp.exact_upper_pairs(a, 35)
            self.assertGreaterEqual(len(pairs), 10)
            for k, m, _, D in pairs:
                self.assertEqual((1 << k) - (a**m), D)
                self.assertGreater(D, 0)
                self.assertEqual(math.gcd(D, 2 * a), 1)

    def test_three_way_equivalence_bf_mitm_pinned_and_unpinned(self) -> None:
        cases = [
            (3, 4, 2),
            (3, 8, 5),
            (3, 10, 6),
            (5, 5, 2),
            (5, 7, 3),
            (5, 10, 4),
            (7, 6, 2),
            (7, 9, 3),
        ]
        for a, k, m in cases:
            D = (1 << k) - (a**m)
            for d in exp.divisors_int(D):
                bf = exp.brute_force_count_zero(k, m, a, d)
                pinned = exp.mitm_count_zero(k, m, a, d, pin_v0=True)
                unpinned = exp.mitm_count_zero(k, m, a, d, pin_v0=False)
                self.assertEqual(pinned, bf, f"a={a} ({k},{m}) mod {d}")
                self.assertEqual(unpinned, bf, f"a={a} ({k},{m}) mod {d}")

    def test_mitm_guards_reject_non_coprime_and_non_divisor(self) -> None:
        with self.assertRaises(ValueError):
            exp.mitm_count_zero(10, 6, 3, 6, pin_v0=False)
        with self.assertRaises(ValueError):
            exp.mitm_count_zero(10, 4, 5, 10, pin_v0=False)
        with self.assertRaises(ValueError):
            exp.mitm_count_zero(10, 6, 3, 7, pin_v0=True)
        with self.assertRaises(ValueError):
            exp.mitm_count_zero(10, 6, 4, 7, pin_v0=False)

    def test_double_primitivity_matches_bruteforce_and_known_mirage(self) -> None:
        # 3n + 5 at (10, 6): N_0 = 10, zero period-10 primitive cycles (2x repetitions of 5-cycles)
        res = exp.double_primitive_count(10, 6, 3, 5)
        self.assertEqual(res["total_n0"], 10)
        self.assertEqual(res["scale_primitive_n0"], 10)
        self.assertEqual(res["period_primitive_n0"], 0)
        self.assertEqual(res["double_primitive_n0"], 0)

        # Verify double_primitive_count vs brute force across:
        # - 7n + 1 at (6, 2) D = 15, c = 15
        # - 3n + 25 at (8, 4) D = 175 = 5^2 * 7, non-squarefree c = 25, 1 < d_eff = 7 < 175
        # - 5n + 21 at (10, 4) D = 399 = 3 * 7 * 19, composite c = 21, 1 < d_eff = 19 < 399
        # - 5n + 11 at (10, 4) D = 399, c = 11 nmid D (double_primitive = 0)
        for a_t, k_t, m_t, c_t, d_t in [
            (7, 6, 2, 15, 15),
            (3, 8, 4, 25, 175),
            (5, 10, 4, 21, 399),
            (5, 10, 4, 11, 399),
        ]:
            dp = exp.double_primitive_count(k_t, m_t, a_t, c_t)
            bf_tot = 0
            bf_dbl = 0
            for mask in range(1 << k_t):
                if mask.bit_count() == m_t:
                    prod = c_t * exp.compute_ca(mask, k_t, m_t, a_t)
                    if prod % d_t == 0:
                        bf_tot += 1
                        n0 = prod // d_t
                        ok, min_p = exp.replay_cycle_witness(n0, mask, k_t, a_t, c_t)
                        # Only count when n0 is min or inspect mask's period directly:
                        is_prim = all(
                            any(((mask >> i) & 1) != ((mask >> ((i + r) % k_t)) & 1) for i in range(k_t))
                            for r in range(1, k_t)
                            if k_t % r == 0
                        )
                        if math.gcd(n0, c_t) == 1 and is_prim:
                            bf_dbl += 1
                        if ok:
                            self.assertGreater(min_p, 0)
            self.assertEqual(dp["total_n0"], bf_tot)
            self.assertEqual(dp["double_primitive_n0"], bf_dbl)

    def test_rust_json_cross_verification_and_figure(self) -> None:
        if not exp.DEFAULT_JSON.exists():
            self.skipTest("native_results.json not generated yet")
        stats = exp.verify_rust_results(exp.DEFAULT_JSON)
        self.assertGreater(stats["checked_mitm"], 10)
        self.assertGreater(stats["replayed_witnesses"], 5)
        with tempfile.TemporaryDirectory() as tmp:
            out = exp.render_figure(exp.DEFAULT_JSON, Path(tmp) / "h004.png")
            self.assertTrue(out.exists())
            self.assertGreater(out.stat().st_size, 10_000)


if __name__ == "__main__":
    unittest.main()
