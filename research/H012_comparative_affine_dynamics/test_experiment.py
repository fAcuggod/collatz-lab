"""Independent unittest cross-checks for H012 exact Stage 3 Python oracle."""

from __future__ import annotations

from collections import Counter
from fractions import Fraction
import math
from pathlib import Path
import sys
import unittest

H012_DIR = Path(__file__).resolve().parent
if str(H012_DIR) not in sys.path:
    sys.path.insert(0, str(H012_DIR))

import experiment as exp  # noqa: E402


def _compositions(s: int, v_total: int):
    """Brute-force generator for all compositions u in C(s, V) with u_i >= 1."""
    if s == 1:
        yield (v_total,)
        return
    for u1 in range(1, v_total - s + 2):
        for rest in _compositions(s - 1, v_total - u1):
            yield (u1,) + rest


def _brute_joint_2d(q: int, c: int, r: int, k_bits: int, s: int, v_total: int) -> tuple[float, float]:
    """Brute-force 2D (TV_indep, C_L2) over all compositions C(s, V)."""
    mod_q = q**r
    mod_2 = 1 << k_bits
    joint: Counter[tuple[int, int]] = Counter()
    pa: Counter[int] = Counter()
    pm: Counter[int] = Counter()
    total = 0
    for u in _compositions(s, v_total):
        a = exp.inv_word_root_mod(u, q, c) % mod_q
        m = exp.inv_word_leaf_mod2k(u, q, c, k_bits)
        joint[(a, m)] += 1
        pa[a] += 1
        pm[m] += 1
        total += 1
    assert total == math.comb(v_total - 1, s - 1)
    tv = 0.0
    l2 = 0.0
    for a, ca in pa.items():
        for m, cm in pm.items():
            diff = joint[(a, m)] / total - (ca / total) * (cm / total)
            tv += 0.5 * abs(diff)
            l2 += diff * diff
    return tv, l2 * mod_q * (mod_2 // 2)


class TestH012Oracle(unittest.TestCase):
    def test_lifting_and_orders(self) -> None:
        self.assertEqual(exp.ord_mod(2, 3), 2)
        self.assertEqual(exp.ord_mod(2, 5), 4)
        self.assertEqual(exp.ord_mod(2, 7), 3)
        for q in (3, 5, 7):
            self.assertEqual(exp.lifting_val(q, exp.ord_mod(2, q)), 1)

    def test_transfer_fraction_vs_single_coset_and_identities(self) -> None:
        for q, c, max_r in ((3, 1, 3), (3, -1, 2), (3, 5, 2), (3, 7, 2), (5, 1, 2), (7, 1, 2)):
            rows = exp.solve_single_coset_transfer(q, c, max_r)
            d_q = exp.ord_mod(2, q)
            for row in rows:
                r = row["r"]
                pi_exact = exp.exact_stationary_fraction(q, c, r)
                self.assertEqual(sum(pi_exact), Fraction(1))
                mod = q**r
                # Verify exact doubling symmetry pi_r(2^j y) = 2^j pi_r(y) for y == c (mod q)
                for y in range(mod):
                    if y % q == c % q:
                        for j in range(1, d_q):
                            self.assertEqual(pi_exact[(y << j) % mod], (1 << j) * pi_exact[y])
                # Compare L_r, m_r, M_r against single-coset solver
                l_exact = float(mod * sum(p * p for p in pi_exact))
                self.assertAlmostEqual(row["L_r"], l_exact, places=11)
                self.assertLess(row["mass_err"], 1e-12)
                self.assertLess(row["L_cross_diff"], 1e-11)
                self.assertTrue(row["kl_strict_ok"])
                if q >= 5:
                    self.assertGreater(row["delta_D_KL_q"], 1.0 - 2.0 / math.log2(q))

    def test_exact_c_conjugacy_and_scaled_controls(self) -> None:
        conj = exp.verify_c_conjugacy_exact()
        self.assertEqual(conj["fraction_exact_diff"], 0.0)
        self.assertLess(conj["overall_max_diff"], 1e-12)

        # Trivial c-scaled controls (3n+5 a=5 and 3n+7 a=7) must match 3n+1 a=1 identically
        for s in (6, 10, 14):
            v_total = 2 * s
            base = exp.enum_integer_root_dfs(3, 1, 1, s, v_total, {1})
            for c in (5, 7):
                ctrl = exp.enum_integer_root_dfs(3, c, c, s, v_total, {c})
                for fld in ("N_mod", "N_pos", "N_prim"):
                    self.assertEqual(base[fld], ctrl[fld])
                self.assertEqual(base["mod32_all"], [ctrl["mod32_all"][((c * (2 * j + 1)) & 31) >> 1] for j in range(16)])

    def test_mod_q2_dead_shadow_witnesses(self) -> None:
        s3 = exp.classify_mod_q2_shadows(3, 1)
        self.assertEqual(s3["D0"], [0])
        self.assertEqual(s3["d1_count"], 2)
        self.assertEqual(len(s3["d1_d1_pairs"]), 0)
        self.assertEqual(len(s3["c1_in_d0"]), 0)
        self.assertEqual(len(s3["b2_b2_pairs"]), 0)

        s5 = exp.classify_mod_q2_shadows(5, 1)
        self.assertEqual(s5["D0"], [0])
        self.assertEqual(s5["d1_count"], 4)
        self.assertEqual([p[0] for p in s5["d1_d1_pairs"]], [11, 22])
        self.assertEqual(len(s5["c1_in_d0"]), 0)
        self.assertEqual(len(s5["b2_b2_pairs"]), 2)

        s7 = exp.classify_mod_q2_shadows(7, 1)
        self.assertEqual(s7["D0"], [0, 3, 5, 6])
        self.assertEqual(s7["d1_count"], 12)
        self.assertEqual(len(s7["d1_d1_pairs"]), 0)
        self.assertEqual(len(s7["c1_in_d0"]), 6)
        self.assertEqual([p[0] for p in s7["b2_b2_pairs"]], [9, 11, 18, 29, 36])
        self.assertEqual([p[0] for p in s7["triple_dead_chains"]], [9, 11, 18, 29])
        # y = 9, 18, 29 have c1, c2 both in D0 (depth-0 dead leaves) and c3 in D1
        for y, c1, c2, c3 in s7["triple_dead_chains"]:
            if y in (9, 18, 29):
                self.assertIn(c1 % 7, s7["D0"])
                self.assertIn(c2 % 7, s7["D0"])
                self.assertIn(c3, s7["D1"])

    def test_horner_dp_and_2d_vs_bruteforce(self) -> None:
        for q, c, s, v_total in ((3, 1, 5, 9), (3, 5, 4, 8), (5, 1, 4, 8), (7, 1, 3, 8)):
            counts = exp.horner_1d_counts_gen(q, c, s, v_total)
            brute: Counter[int] = Counter()
            mod = q**s
            for u in _compositions(s, v_total):
                brute[exp.inv_word_d_gen(u, q) % mod] += 1
            self.assertEqual(counts, dict(brute))

            # Verify modular root DFS agrees with Horner DP on m_* and a=1
            for a in (1, exp.m_star_mod(q, c, mod)):
                req_d = (pow(2, v_total, mod) * a * pow(c % mod, -1, mod)) % mod
                dfs_cnt = exp.enum_modular_root_dfs(q, c, a, s, v_total)
                self.assertEqual(dfs_cnt, brute[req_d])

        # Verify 2D disjoint DP == overlap DP == brute force
        for q, c in ((3, 1), (3, -1), (3, 5), (5, 1), (7, 1)):
            r, k_bits, s, v_total = 2, 3, 5, 9
            tv_b, l2_b = _brute_joint_2d(q, c, r, k_bits, s, v_total)
            dis = exp.exact_2d_disjoint_dp_gen(q, c, r, k_bits, s, v_total)
            ov = exp.exact_2d_overlap_dp_gen(q, c, r, k_bits, s, v_total)
            self.assertAlmostEqual(dis["TV_indep"], tv_b, places=13)
            self.assertAlmostEqual(dis["C_L2"], l2_b, places=13)
            self.assertAlmostEqual(ov["TV_indep"], tv_b, places=13)
            self.assertAlmostEqual(ov["C_L2"], l2_b, places=13)

    def test_integer_dfs_vs_bruteforce(self) -> None:
        cases = [
            (3, 1, 1, {1}, 5, 10),
            (3, -1, 5, {5, 7}, 5, 10),
            (3, 5, 19, {19, 31, 49}, 5, 10),
            (3, 5, 1, {1}, 5, 10),
            (5, 1, 1, {1, 3}, 4, 10),
        ]
        for q, c, root, cset, s, v_total in cases:
            got = exp.enum_integer_root_dfs(q, c, root, s, v_total, cset)
            n_mod = n_pos = n_prim = 0
            bins_all = [0] * 16
            bins_prim = [0] * 16
            for u in _compositions(s, v_total):
                y = root
                ok = True
                all_pos = root > 0
                is_prim = True
                for uk in u:
                    num = (y << uk) - c
                    if num % q != 0:
                        ok = False
                        break
                    y = num // q
                    if y <= 0:
                        all_pos = False
                    if y in cset:
                        is_prim = False
                if ok:
                    n_mod += 1
                    bins_all[(y & 31) >> 1] += 1
                    if all_pos:
                        n_pos += 1
                        if is_prim:
                            n_prim += 1
                            bins_prim[(y & 31) >> 1] += 1
            self.assertEqual(got["N_mod"], n_mod)
            self.assertEqual(got["N_pos"], n_pos)
            self.assertEqual(got["N_prim"], n_prim)
            self.assertEqual(got["mod32_all"], bins_all)
            self.assertEqual(got["mod32_prim"], bins_prim)

    def test_sharp_positivity_boundary_c_le_q_minus_2(self) -> None:
        # Automatic positivity holds for c <= q - 2
        for q, c in ((3, 1), (3, -1), (5, 3), (7, 5)):
            for a in range(1, 40, 2):
                for u in range(1, 12):
                    num = (a << u) - c
                    if num % q == 0:
                        self.assertGreaterEqual(num // q, 1)

        # Universal counterexample for c = q + 2 gives y_1 = -1
        for q in (3, 5, 7):
            c = q + 2
            val = c - q
            u = 0
            while val % 2 == 0:
                val //= 2
                u += 1
            a = val
            self.assertGreaterEqual(a, 1)
            self.assertEqual(a % 2, 1)
            self.assertEqual(((a << u) - c) // q, -1)

    def test_v2_profile_mod32(self) -> None:
        # Uniform histogram yields ratio=1.0, z=0.0, tv=0.0 and exact v>=5 residue mapping.
        for c, expected_res in ((1, [21]), (5, [9]), (-1, [11])):
            prof = exp.v2_profile_mod32([16] * 16, c)
            self.assertEqual(prof["total"], 256)
            self.assertAlmostEqual(prof["tv"], 0.0, places=15)
            self.assertAlmostEqual(prof["chi2"], 0.0, places=15)
            self.assertEqual(prof["residues_v_ge5"], expected_res)
            self.assertEqual(sum(entry["count"] for entry in prof["profile"].values()), 256)
            for key in ("v1", "v2", "v3", "v4", "v>=5"):
                entry = prof["profile"][key]
                self.assertAlmostEqual(entry["ratio"], 1.0, places=15)
                self.assertAlmostEqual(entry["z_score"], 0.0, places=15)
                self.assertLess(entry["ci95_low_ratio"], 1.0)
                self.assertGreater(entry["ci95_high_ratio"], 1.0)

        # Skewed histogram: all mass on m = 21 (index 10, v_2(3*21+1) >= 5).
        bins_skew = [0] * 16
        bins_skew[10] = 100
        skew = exp.v2_profile_mod32(bins_skew, 1)
        self.assertEqual(skew["total"], 100)
        self.assertAlmostEqual(skew["tv"], 15.0 / 16.0, places=15)
        self.assertAlmostEqual(skew["profile"]["v>=5"]["ratio"], 16.0, places=15)
        self.assertAlmostEqual(skew["profile"]["v>=5"]["z_score"], (100 - 6.25) / (100 * 0.0625 * 0.9375) ** 0.5, places=12)
        self.assertLessEqual(skew["profile"]["v>=5"]["ci95_high_ratio"], 16.0)
        self.assertAlmostEqual(skew["profile"]["v1"]["ratio"], 0.0, places=15)

        # Empty histogram and invalid input guards.
        empty = exp.v2_profile_mod32([0] * 16, 1)
        self.assertEqual(empty["total"], 0)
        self.assertIsNone(empty["chi2"])
        self.assertIsNone(empty["min_residue_mod32"])
        with self.assertRaises(ValueError):
            exp.v2_profile_mod32([1] * 15, 1)
        with self.assertRaises(ValueError):
            exp.v2_profile_mod32([1] * 16, 2)


if __name__ == "__main__":
    unittest.main()
