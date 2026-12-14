"""Exact-arithmetic unittest suite for H011 Track 1 and Track 2 oracles."""

from __future__ import annotations

from fractions import Fraction
import math
from pathlib import Path
import sys
import unittest

H011_DIR = Path(__file__).resolve().parent
if str(H011_DIR) not in sys.path:
    sys.path.insert(0, str(H011_DIR))

from experiment import (  # noqa: E402
    analytic_root_conditioned_mod2k,
    exact_2d_bruteforce,
    exact_2d_disjoint_dp,
    exact_unconditioned_mod2k,
    forward_sweep_a1,
    h010_pi_exact_fraction,
    h010_shell_delta_l_float,
    horner_1d_counts,
    inv_word_d,
    inv_word_leaf_mod2k,
    inv_word_root_mod,
    mitm_root_count,
    parseval_shell_metrics,
    pruned_dfs_root_count,
    sample_uniform_units_seeded,
)


def _all_compositions(s: int, v_total: int):
    if s == 1:
        if v_total >= 1:
            yield (v_total,)
        return
    for first in range(1, v_total - s + 2):
        for rest in _all_compositions(s - 1, v_total - first):
            yield (first,) + rest


class TestH011Track1Algebra(unittest.TestCase):
    def test_split_positivity_duality_and_primitivity(self) -> None:
        """Verify Track 1 Theorems 1-3 across all words with s <= 5, V <= 11."""
        for s in range(1, 6):
            mod3 = 3**s
            for v_total in range(s, min(2 * s + 2, 12)):
                for u in _all_compositions(s, v_total):
                    d_u = inv_word_d(u)
                    self.assertEqual(d_u % 2, 1)
                    if s >= 2:
                        s_l = s // 2
                        u_l, u_r = u[:s_l], u[s_l:]
                        self.assertEqual(
                            d_u,
                            (inv_word_d(u_l) << sum(u_r)) + (3**s_l) * inv_word_d(u_r),
                        )
                    a_u = inv_word_root_mod(u)
                    self.assertNotEqual(a_u % 3, 0)
                    for a in (a_u if a_u >= 1 else 1, a_u + mod3):
                        if a % mod3 != a_u:
                            continue
                        # Automatic prefix positivity
                        u_sum = 0
                        for k in range(1, s + 1):
                            u_sum += u[k - 1]
                            d_pref = inv_word_d(u[:k])
                            num_k = (a << u_sum) - d_pref
                            self.assertGreater(num_k, 0)
                            self.assertEqual(num_k % (3**k), 0)
                            y_k = num_k // (3**k)
                            self.assertEqual(y_k % 2, 1)
                    if a_u == 1:
                        m_u = ((1 << v_total) - d_u) // mod3
                        self.assertGreaterEqual(m_u, 1)
                        self.assertEqual(m_u % (1 << (v_total + 1)), inv_word_leaf_mod2k(u, v_total + 1))
                        # Primitivity iff u_1 != 2, and mod-6 guard for s >= 2
                        cur = m_u
                        hit_early = cur == 1
                        for step in range(1, s):
                            z = 3 * cur + 1
                            cur = z >> ((z & -z).bit_length() - 1)
                            if cur == 1:
                                hit_early = True
                        self.assertEqual(hit_early, u[0] == 2)
                        if s >= 2 and u[0] != 2:
                            self.assertNotEqual(u[0] % 6, 0)

    def test_h010_generating_function_bridge(self) -> None:
        """Verify sum_{V>=s} N_mod(s, V; a) 2^{-V} == pi_s(a) in exact Fraction for s = 1, 2."""
        for s in (1, 2):
            pi_s = h010_pi_exact_fraction(s)
            v_max = 26
            acc = [Fraction(0)] * (3**s)
            for v_total in range(s, v_max + 1):
                counts = horner_1d_counts(s, v_total)
                weight = Fraction(1, 1 << v_total)
                for a, c in enumerate(counts):
                    if c:
                        acc[a] += c * weight
            for a in range(3**s):
                self.assertLess(abs(acc[a] - pi_s[a]), Fraction(1, 1 << 18))


class TestH011Track2Oracles(unittest.TestCase):
    def test_horner_1d_matches_bruteforce(self) -> None:
        for s, v_total in [(4, 8), (5, 10), (6, 12)]:
            counts = horner_1d_counts(s, v_total)
            brute = [0] * (3**s)
            for u in _all_compositions(s, v_total):
                brute[inv_word_root_mod(u)] += 1
            self.assertEqual(counts, brute)
            metrics = parseval_shell_metrics(s, v_total, counts)
            self.assertEqual(metrics["total_words"], math.comb(v_total - 1, s - 1))
            self.assertGreater(metrics["E_shells"][-1], metrics["E_shells"][-2])

    def test_2d_disjoint_matches_bruteforce(self) -> None:
        for r, k_bits, s in [(2, 3, 4), (3, 4, 6), (3, 4, 7)]:
            v_total = 2 * s
            bf = exact_2d_bruteforce(s, v_total, r, k_bits)
            dj = exact_2d_disjoint_dp(s, v_total, r, k_bits)
            self.assertEqual(bf["total_words"], dj["total_words"])
            self.assertAlmostEqual(bf["TV_indep"], dj["TV_indep"], places=13)
            self.assertAlmostEqual(bf["C_L2"], dj["C_L2"], places=13)

    def test_three_way_parity_dfs_mitm_sweep(self) -> None:
        sweep = forward_sweep_a1(2000, [(10, 20), (14, 28), (16, 32)], k_bits=5)
        for s in (10, 14, 16):
            v_total = 2 * s
            n1_sweep = sweep[(s, v_total)]["N_mod"]
            n1_dfs = pruned_dfs_root_count(s, v_total, 1)
            n1_mitm = mitm_root_count(s, v_total, 1)
            self.assertEqual(n1_sweep, n1_dfs)
            self.assertEqual(n1_dfs, n1_mitm)

        # Also test a = -1 and seeded random units for s = 12
        s = 12
        v_total = 24
        mod3 = 3**s
        for a in [mod3 - 1] + sample_uniform_units_seeded(s, 5):
            self.assertEqual(
                pruned_dfs_root_count(s, v_total, a),
                mitm_root_count(s, v_total, a),
            )

    def test_analytic_priors_and_h010_delta_l_vs_bruteforce(self) -> None:
        p_unc = exact_unconditioned_mod2k(20, 50, 5)
        p_d1 = analytic_root_conditioned_mod2k(20, 50, 1, 5)
        p_d2 = analytic_root_conditioned_mod2k(20, 50, 2, 5)
        self.assertEqual(len(p_unc), 16)
        self.assertAlmostEqual(sum(p_unc), 1.0, places=12)
        self.assertAlmostEqual(sum(p_d1), 1.0, places=12)
        self.assertAlmostEqual(sum(p_d2), 1.0, places=12)

        # Cross-check against direct brute-force enumeration at (s=6, V=13)
        s, v_total = 6, 13
        brute_unc = [0] * 16
        brute_d1 = [0] * 16
        brute_d2 = [0] * 16
        for u in _all_compositions(s, v_total):
            idx = inv_word_leaf_mod2k(u, 5) >> 1
            brute_unc[idx] += 1
            u1 = u[0]
            if u1 >= 4 and u1 % 2 == 0:
                y1 = ((1 << u1) - 1) // 3
                if y1 % 3 != 0:
                    brute_d1[idx] += 1
                    u2 = u[1]
                    v0_2 = 2 if (y1 % 3 == 1) else 1
                    if u2 >= v0_2 and (u2 - v0_2) % 2 == 0:
                        y2 = ((y1 << u2) - 1) // 3
                        if y2 % 3 != 0:
                            brute_d2[idx] += 1

        q_unc6 = exact_unconditioned_mod2k(s, v_total, 5)
        q_d1_6 = analytic_root_conditioned_mod2k(s, v_total, 1, 5)
        q_d2_6 = analytic_root_conditioned_mod2k(s, v_total, 2, 5)
        for j in range(16):
            self.assertAlmostEqual(brute_unc[j] / sum(brute_unc), q_unc6[j], places=12)
            self.assertAlmostEqual(brute_d1[j] / sum(brute_d1), q_d1_6[j], places=12)
            self.assertAlmostEqual(brute_d2[j] / sum(brute_d2), q_d2_6[j], places=12)

        # Validate h010_shell_delta_l_float against exact Fraction h010_pi_exact_fraction for r = 1..3
        dl_float = h010_shell_delta_l_float(3)
        l_prev = Fraction(1)
        for r in range(1, 4):
            pi_r = h010_pi_exact_fraction(r)
            l_r = (3**r) * sum(p * p for p in pi_r)
            self.assertAlmostEqual(dl_float[r - 1], float(l_r - l_prev), places=13)
            l_prev = l_r


if __name__ == "__main__":
    unittest.main()
