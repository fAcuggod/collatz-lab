"""Unit tests for H008 single-bridge ballot spectrum, diagonal Lyapunov no-go, Feshbach-Schur & Griffiths checks."""

from __future__ import annotations

import json
import math
from pathlib import Path
import sys
import tempfile
import unittest

import numpy as np

_THIS_DIR = Path(__file__).resolve().parent
if str(_THIS_DIR) not in sys.path:
    sys.path.insert(0, str(_THIS_DIR))

from experiment import (  # noqa: E402
    DEFAULT_NATIVE_JSON,
    bridge_len_loose,
    build_abb_dense_from_set,
    build_sink_free_ballot_set,
    dense_feshbach_check,
    loose_m,
    python_abb_exact_dp,
    python_synthetic_cylinder_check,
    run_experiment,
    verify_theorem2_diagonal_lyapunov,
    verify_theorem3_annealed_second_moment,
)


class TestH008BallotBridgeLyapunovNoGo(unittest.TestCase):
    def test_loose_bounds_and_sink_free_disjointness(self) -> None:
        for k in range(12, 25):
            m = loose_m(k)
            c = bridge_len_loose(k)
            d = (1 << k) - (3**m)
            self.assertGreater(d, 1 << (k - 1))
            self.assertEqual(math.gcd(d, 6), 1)
            info = build_sink_free_ballot_set(k, m, c, d)
            self.assertTrue(info["disjoint"])
            self.assertTrue(info["closes"])
            self.assertTrue(info["zero_bridge_back"])
            self.assertEqual(info["odd_in_b0"], [info["v_star"]])
            inv2 = pow(2, -1, d)
            self.assertNotIn((inv2 * info["v_star"]) % d, set(info["b_all"]))
            for z in info["b0_vals"]:
                self.assertLess(5 * z, d)
                if z != info["v_star"]:
                    self.assertEqual(z % 2, 0)
                    self.assertLessEqual(6 * k * (z // 2), d)

    def test_abb_characteristic_poly_and_phi_bridge_invariance(self) -> None:
        rng = np.random.default_rng(101)
        for k in (12, 14, 16, 18):
            m = loose_m(k)
            c = bridge_len_loose(k)
            d = (1 << k) - (3**m)
            info = build_sink_free_ballot_set(k, m, c, d)
            dp_res = python_abb_exact_dp(k)

            mat0 = build_abb_dense_from_set(d, info, phi=0.0, rand_bridge_phases=None)
            # Verify det(lam I - A_BB) = lam^(|B|-k) (lam^k - mu_k) via exact matrix traces (immune to Jordan zeros)
            pwr = np.eye(mat0.shape[0], dtype=np.complex128)
            for j in range(1, mat0.shape[0] + 1):
                pwr = pwr @ mat0
                tr = abs(np.trace(pwr))
                if j % k != 0:
                    self.assertLess(tr, 1e-11)
                elif j == k:
                    self.assertLess(abs((tr / k) ** (1.0 / k) - dp_res["rho_abb"]), 1e-12)
            rho0 = float(np.max(np.abs(np.linalg.eigvals(mat0))))
            self.assertLess(abs(rho0 - dp_res["rho_abb"]), 1e-12)

            rand_ph = [complex(np.exp(2j * np.pi * rng.random())) for _ in range(c + 2)]
            mat1 = build_abb_dense_from_set(d, info, phi=2.17, rand_bridge_phases=rand_ph)
            rho1 = float(np.max(np.abs(np.linalg.eigvals(mat1))))
            self.assertLess(abs(rho1 - dp_res["rho_abb"]), 1e-12)
            self.assertGreater(dp_res["rho_abb"], dp_res["raney_lb_rho"])

    def test_raney_scaling_to_k200_exceeds_094(self) -> None:
        prev = 0.0
        for k in (20, 50, 100, 200):
            res = python_abb_exact_dp(k)
            self.assertGreaterEqual(res["ballot_over_raney"], 1.0)
            self.assertGreater(res["rho_abb"], res["raney_lb_rho"])
            self.assertGreater(res["rho_abb"], prev)
            prev = res["rho_abb"]
        self.assertGreater(prev, 0.94)

    def test_theorem2_diagonal_lyapunov_nogo(self) -> None:
        res = verify_theorem2_diagonal_lyapunov()
        for row in res["checks"]:
            self.assertGreaterEqual(row["norm_a_w"] + 1e-12, row["norm_bb_w"])
            self.assertGreaterEqual(row["norm_bb_w"] + 1e-12, row["rho_bb"])

    def test_theorem3_exact_annealed_second_moment(self) -> None:
        res = verify_theorem3_annealed_second_moment()
        self.assertLess(res["exact_err"], 1e-13)
        self.assertLess(res["mc_rel_err"], 0.015)

    def test_dense_feshbach_schur_kb_on_781_and_3367(self) -> None:
        for k, m, c in [(10, 5, 5), (12, 6, 6)]:
            res = dense_feshbach_check(k, m, c, phi=0.0, hd_only=True)
            self.assertGreater(res["abs_lambda"], res["rho_bb"])
            self.assertGreater(res["rr_lam_dist"], 1e-3)
            self.assertGreater(res["mass_b"], 0.05)
            self.assertLess(res["min_schur_eig_dist"], 1e-10)

    def test_tight_295_feshbach_check(self) -> None:
        # Tight D3(10,6)=295 with c=6 gives z_*=16 < 295/5=59 and v_*=1; check general bridge Feshbach identity
        d, inv2 = 295, pow(2, -1, 295)
        res = dense_feshbach_check(10, 6, 6, phi=0.0)
        self.assertLess(res["min_schur_eig_dist"], 1e-10)
        self.assertGreater(res["abs_lambda"], 0.70)
        self.assertEqual((inv2 * 2) % d, 1)

    def test_loose_hypothesis_guards_k4_m0_vs_m1(self) -> None:
        # Verify why m >= 1 and 3^(m+1) <= 2^k are required for Theorem 1
        d_m0 = (1 << 4) - 1
        self.assertEqual(d_m0 % 3, 0)
        m4 = loose_m(14)
        self.assertEqual(m4, 7)
        self.assertLessEqual(3 ** (m4 + 1), 1 << 14)

    def test_dense_synthetic_n1009_matches_rust_seed_mean(self) -> None:
        py_res = python_synthetic_cylinder_check(16, 9, 1009, steps=480)
        self.assertEqual(py_res["shortest_relation_len"], 16)
        self.assertLess(max(abs(a - b) for a, b in zip(py_res["power_rhos"], py_res["eig_rhos"])), 5e-3)
        if not DEFAULT_NATIVE_JSON.exists():
            self.skipTest("native_results.json not generated yet")
        data = json.loads(DEFAULT_NATIVE_JSON.read_text())
        s1009 = next(r for r in data["component_b_fixed_k"] if int(r["k"]) == 16 and int(r["n"]) == 1009)
        self.assertEqual(len(s1009["rho_seeds"]), 3)
        self.assertLess(max(abs(a - float(b)) for a, b in zip(py_res["power_rhos"], s1009["rho_seeds"])), 1e-8)

    def test_coset_decoupled_3367_emits_null_cos_alpha(self) -> None:
        if not DEFAULT_NATIVE_JSON.exists():
            self.skipTest("native_results.json not generated yet")
        data = json.loads(DEFAULT_NATIVE_JSON.read_text())
        r3367 = next(r for r in data["component_a"] if int(r["d"]) == 3367)
        self.assertIsNone(r3367["cos_alpha_r"])

    def test_native_results_invariants(self) -> None:
        if not DEFAULT_NATIVE_JSON.exists():
            self.skipTest("native_results.json not generated yet")
        data = json.loads(DEFAULT_NATIVE_JSON.read_text())
        loose = [r for r in data["component_a"] if r["family"] == "loose"]
        self.assertGreaterEqual(len(loose), 12)
        for r in loose:
            self.assertTrue(r["bk_valid"])
            self.assertTrue(r["disjoint_and_clean"])
            self.assertGreater(r["rho_full"], r["rho_abb"] + 0.05)

        bf = data["component_b_fixed_k"]
        f16 = sorted([r for r in bf if int(r["k"]) == 16], key=lambda x: int(x["n"]))
        self.assertGreater(f16[-1]["rho_mean"] - f16[0]["rho_mean"], 0.05)
        for r in bf:
            self.assertEqual(r["shortest_relation_len"], r["k"])

        bo = data["component_b_orbit_matched"]
        bo_cyl = [r for r in bo if int(r["k"]) > 0]
        bo_ctrl = [r for r in bo if int(r["k"]) == 0]
        self.assertEqual(len(bo_ctrl), 3)
        for r in bo_cyl:
            self.assertEqual(r["shortest_relation_len"], r["k"])
            self.assertLess(r["rho_mean"], 0.82)
        for r in bo_ctrl:
            self.assertGreaterEqual(r["shortest_relation_len"], 60)
            self.assertLess(r["rho_mean"], 0.74)

    def test_run_experiment_and_figure_generation(self) -> None:
        if not DEFAULT_NATIVE_JSON.exists():
            self.skipTest("native_results.json not generated yet")
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = Path(tmpdir)
            sum_path = tmp / "summary.json"
            fig_path = tmp / "h008_fig.png"
            res = run_experiment(DEFAULT_NATIVE_JSON, sum_path, fig_path)
            cc = res["cross_check"]
            self.assertGreaterEqual(cc["checked_loose_abb"], 12)
            self.assertLess(cc["max_abb_diff"], 1e-10)
            self.assertLess(cc["diff_3367_full"], 5e-3)
            self.assertLess(cc["diff_3367_arr"], 5e-3)
            self.assertLess(cc["diff_45853_full"], 5e-3)
            self.assertTrue(sum_path.exists())
            self.assertTrue(fig_path.exists())
            self.assertGreater(fig_path.stat().st_size, 10_000)


if __name__ == "__main__":
    unittest.main()
