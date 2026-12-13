"""Unit tests for H009 exact Python oracle, Theorem 1-2 invariants, and Rust parity."""

from __future__ import annotations

import cmath
import json
import math
from pathlib import Path
import sys
import unittest

import numpy as np

_THIS_DIR = Path(__file__).resolve().parent
if str(_THIS_DIR) not in sys.path:
    sys.path.insert(0, str(_THIS_DIR))

from experiment import (  # noqa: E402
    DEFAULT_NATIVE_JSON,
    DEFAULT_SUMMARY_JSON,
    THETA_3,
    build_canonical_s_multi,
    build_collatz_dense,
    cross_check_rust_parity,
    factor_and_ord_py,
    loose_m,
    principal_coset,
    verify_theorem1_tent_quasimode,
    verify_theorem2_algebra_and_injectivity,
)


class TestH009MultiBridge(unittest.TestCase):
    def test_theorem1_exact_norm_and_dense_quasimode(self) -> None:
        res = verify_theorem1_tent_quasimode()
        self.assertGreaterEqual(len(res["dense_checks"]), 3)
        for row in res["dense_checks"]:
            self.assertLessEqual(row["rel_res"], row["proved_bound"] + 1e-12)
            # Generic primes lock near r_HS = 0.7309 even while admitting O(1/log d) quasimodes
            self.assertLess(row["rho_generic"], 0.77)
        # Asymptotic decay to < 0.25 at L = 16
        self.assertLess(res["asymptotic_checks"][-1]["rel_res"], 0.25)

    def test_theorem2_algebra_mirror_phi_and_injectivity(self) -> None:
        res = verify_theorem2_algebra_and_injectivity()
        self.assertGreater(res["shadow_checks"], 50)
        self.assertGreater(res["pi_flip_checks"], 50000)
        self.assertLess(res["max_mirror_conjugate_diff"], 1e-13)
        self.assertLess(res["max_phi_dispersion_s_multi_k12_24"], 1e-13)
        self.assertGreaterEqual(res["injectivity_pairs_checked"], 1516)

    def test_canonical_s_multi_zero_h_breaks_up_to_k100(self) -> None:
        for k in (12, 16, 20, 24, 36, 48, 60, 72, 84, 100):
            sm = build_canonical_s_multi(k)
            self.assertEqual(sm["h_breaks"], 0)
            self.assertGreaterEqual(sm["c_k"], sm["c_min"])
            self.assertLessEqual(sm["c_k"], sm["m"])

    def test_mirror_removal_coset_distinction_k12_k13(self) -> None:
        # k=12: -1 not in H_3367 -> S_pm cap H == S_multi
        d12 = (1 << 12) - (3 ** loose_m(12))
        h12 = set(principal_coset(d12))
        self.assertNotIn(d12 - 1, h12)
        # k=13: -1 in H_6005 -> S_pm doubles removed vertices inside H
        d13 = (1 << 13) - (3 ** loose_m(13))
        h13 = set(principal_coset(d13))
        self.assertIn(d13 - 1, h13)
        sm13 = build_canonical_s_multi(13)
        s_pm13 = sm13["node_set"] | {d13 - z for z in sm13["node_set"]}
        self.assertEqual(len(s_pm13 & h13), 2 * len(sm13["nodes"]))

    def test_exact_injectivity_edge_bound(self) -> None:
        # Verify Theorem 2(e) for tight boundary |a| + |b| = m_k on k = 12..16
        for k in range(12, 17):
            m = loose_m(k)
            d = (1 << k) - (3 ** m)
            inv2 = pow(2, -1, d)
            inv3 = pow(3, -1, d)
            for a in range(-m, m + 1):
                b = m - abs(a)
                for sb in (-b, b):
                    if a == 0 and sb == 0:
                        continue
                    p2 = pow(2, a, d) if a >= 0 else pow(inv2, -a, d)
                    p3 = pow(3, sb, d) if sb >= 0 else pow(inv3, -sb, d)
                    self.assertNotEqual((p2 * p3) % d, 1)

    def test_factorization_and_artin_ord_python_check(self) -> None:
        # k=60 must detect algebraic divisor 7 with ord_7(2) = 3
        d60 = (1 << 60) - (3 ** loose_m(60))
        self.assertEqual(d60 % 7, 0)
        # On k=12..16 verify factor_and_ord_py matches naive brute-force min ord_p(2)
        for k in range(12, 17):
            d = (1 << k) - (3 ** loose_m(k))
            facs, min_o2 = factor_and_ord_py(d)
            prod = 1
            for p, e in facs:
                prod *= p ** e
                o = 1
                cur = 2 % p
                while cur != 1:
                    cur = (cur * 2) % p
                    o += 1
                self.assertGreaterEqual(o, min_o2)
            self.assertEqual(prod, d)

    def test_rust_parity_if_present(self) -> None:
        if not DEFAULT_NATIVE_JSON.exists():
            self.skipTest("native_results.json not generated yet")
        native = json.loads(DEFAULT_NATIVE_JSON.read_text(encoding="utf-8"))
        parity = cross_check_rust_parity(native)
        self.assertLess(parity["max_comp_a_h_diff"], 1e-6)
        self.assertLess(parity["max_comp_a_sm_diff"], 1e-7)
        self.assertLess(parity["max_comp_a_rem_diff"], 1e-7)
        self.assertLess(parity["k24_rho_diff"], 1e-7)
        self.assertLess(parity["k24_r_leak_diff"], 1e-6)
        self.assertLess(parity["k24_l_leak_diff"], 1e-6)
        self.assertLess(parity["k24_kappa_diff"], 1e-5)
        self.assertGreaterEqual(parity["comp_c_verified_k12_30"], 18)

    def test_unitary_bath_never_exceeds_one(self) -> None:
        if not DEFAULT_NATIVE_JSON.exists():
            self.skipTest("native_results.json not generated yet")
        native = json.loads(DEFAULT_NATIVE_JSON.read_text(encoding="utf-8"))
        for row in native["component_b_shells"]:
            self.assertLessEqual(row["rho_rand_bath_max"], 1.0 + 1e-6)
            self.assertEqual(row["h_breaks"], 0)
            self.assertGreater(row["in_rim_size"], 0)
            self.assertGreater(row["out_rim_size"], 0)

    def test_summary_and_figure_artifacts_exist(self) -> None:
        if not DEFAULT_SUMMARY_JSON.exists():
            self.skipTest("results_summary.json not generated yet")
        summary = json.loads(DEFAULT_SUMMARY_JSON.read_text(encoding="utf-8"))
        self.assertIn("stats_and_scoreboard", summary)
        self.assertEqual(summary["stats_and_scoreboard"]["comp_c_factored"], 67)


if __name__ == "__main__":
    unittest.main()
