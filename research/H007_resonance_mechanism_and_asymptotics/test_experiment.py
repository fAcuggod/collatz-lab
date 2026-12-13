"""Unit tests for H007 resonance mechanism, A_SS nilpotency, Parseval/Schur, and Bluestein cross-checks."""

from __future__ import annotations

import json
import math
from pathlib import Path
import random
import sys
import tempfile
import unittest

import numpy as np

_THIS_DIR = Path(__file__).resolve().parent
if str(_THIS_DIR) not in sys.path:
    sys.path.insert(0, str(_THIS_DIR))

from experiment import (  # noqa: E402
    DEFAULT_NATIVE_JSON,
    bal_lift,
    build_prim_op_dense,
    ca_word,
    cross_check_schur_records,
    dense_max_phi_rho,
    feshbach_schur_check,
    python_dag_and_sharpness_check,
    python_exact_dp_dft,
    run_experiment,
    sparse_power_check_6487,
)


class TestH007ResonanceMechanism(unittest.TestCase):
    def test_theorem1_ass_nilpotency_and_d5_p19_sharpness(self) -> None:
        th3 = 1.0 / math.log2(3)
        for d in (13, 47, 175, 295, 431):
            mat_ss, zs_ss, _ = build_prim_op_dense(d, 3, th3, 0.7, delta_split=0.2, mode="ss")
            if mat_ss.shape[0] > 0:
                rho_ss = float(np.max(np.abs(np.linalg.eigvals(mat_ss))))
                self.assertLess(rho_ss, 1e-12)
                l_bound = int(math.floor(math.log2(d / 5.0))) + 1
                self.assertLess(float(np.max(np.abs(np.linalg.matrix_power(mat_ss, l_bound)))), 1e-12)
            # Check odd exits inside S(1/5)
            inv2 = pow(2, -1, d)
            for z in zs_ss:
                r = bal_lift(d, int(z))
                self.assertLess(5 * r, d)
                if r % 2 == 1:
                    self.assertGreaterEqual(5 * bal_lift(d, (inv2 * int(z)) % d), d)
                    self.assertGreaterEqual(5 * bal_lift(d, (inv2 * 3 * int(z)) % d), d)

        # Universal sharpness threshold 1/(a+2) = 0.20 for a=3: d=5 at delta=0.201 admits 1 <-> 4
        mat_d5_ss, zs_d5, _ = build_prim_op_dense(5, 3, th3, 0.0, delta_split=0.201, mode="ss")
        self.assertEqual(set(int(z) for z in zs_d5), {1, 4})
        rho_d5_ss = float(np.max(np.abs(np.linalg.eigvals(mat_d5_ss))))
        self.assertGreater(rho_d5_ss, 0.40)

        # Sharpness on larger prime: p=19 at delta=0.27 admits 5 -> 17 -> 16 -> 5 inside S(0.27)
        mat_19_ss, zs_19, _ = build_prim_op_dense(19, 3, th3, 0.0, delta_split=0.27, mode="ss")
        self.assertEqual(set(int(z) for z in zs_19), {1, 2, 3, 4, 5, 14, 15, 16, 17, 18})
        rho_19_ss = float(np.max(np.abs(np.linalg.eigvals(mat_19_ss))))
        self.assertGreater(rho_19_ss, 0.45)

        dag_res = python_dag_and_sharpness_check()
        self.assertFalse(dag_res["d6487_has_cycle"])
        self.assertTrue(dag_res["d5_has_cycle"])
        self.assertTrue(dag_res["p19_has_cycle"])
        self.assertGreater(dag_res["d5_rho_ss"], 0.40)
        self.assertGreater(dag_res["p19_rho_ss"], 0.45)

    def test_theorem1_feshbach_schur_identity_on_295(self) -> None:
        res = feshbach_schur_check(295, 3, 0.2)
        self.assertLess(res["rho_ss"], 1e-12)
        self.assertGreater(res["abs_lambda"], res["rho_mm"] + 0.10)
        self.assertLess(res["min_schur_eig_dist"], 1e-10)

    def test_theorem2_parseval_and_mobius_schur_bottleneck(self) -> None:
        from itertools import combinations

        k, m, d = 10, 6, 295
        th3 = 1.0 / math.log2(3)
        inv2k = pow(pow(2, -1, d), k, d)
        c_list = []
        for ones in combinations(range(k), m):
            v = [1 if idx in ones else 0 for idx in range(k)]
            c_list.append(ca_word(3, v) % d)

        n0_exact = sum(1 for c in c_list if c == 0)
        # Exact Parseval identities directly from exponential sums S(z0)
        s_vals = []
        for z0 in range(d):
            val = sum(np.exp(2j * np.pi * ((z0 * inv2k * c) % d) / d) for c in c_list)
            s_vals.append(val)
        sum_nonzero = sum(s_vals[1:])
        self.assertLess(abs(sum_nonzero - (d * n0_exact - math.comb(k, m))), 1e-9)

        e_coll = sum(1 for c1 in c_list for c2 in c_list if c1 == c2)
        sum_sq = sum(abs(v) ** 2 for v in s_vals)
        self.assertLess(abs(sum_sq - d * e_coll), 1e-8)

        # Match DP + FFT oracle
        dp_res = python_exact_dp_dft(d, 3, k, m)
        self.assertEqual(dp_res["n0"], n0_exact)

        # Check Schur 2^{-1/n} ceiling on n = 1, 2 on D3(8,5)=13
        for n in (1, 2):
            nk, nm = 8 * n, 5 * n
            d13 = python_exact_dp_dft(13, 3, nk, nm)
            tr_wprim = 13 * d13["n0"] - math.comb(nk, nm)
            schur_lb = (((1.0 - th3) ** (nk - nm)) * (th3**nm) * abs(tr_wprim) / 12.0) ** (1.0 / nk)
            self.assertLess(schur_lb, 0.72)

    def test_theorem3_split_word_and_smooth_anchor_243(self) -> None:
        k1, k2, d = 8, 8, 6487
        inv2 = pow(2, -1, d)
        inv2k = pow(inv2, k1 + k2, d)
        v1 = [1, 0, 1, 1, 0, 1, 0, 1]
        v2 = [0, 1, 1, 0, 1, 1, 0, 1]
        m1, m2 = sum(v1), sum(v2)
        c1, c2 = ca_word(3, v1), ca_word(3, v2)
        c_full = ca_word(3, v1 + v2)
        self.assertEqual(c_full, (3**m2) * c1 + (1 << k1) * c2)
        # Smooth anchor z0 = 3^{m1} cancels a^{m1} from first half!
        z0 = (3**m1) % d
        lhs = (z0 * inv2k * c_full) % d
        inv3m2 = pow(3**m2, -1, d)
        rhs_general = (c1 + pow(inv2, k2, d) * pow(3, m1, d) * c2) % d
        rhs_half = (c1 + pow(2, k1, d) * inv3m2 * c2) % d
        self.assertEqual(lhs, rhs_general)
        self.assertEqual(lhs, rhs_half)

    def test_causal_rand_m_ablation_preserves_near_full_rho_on_295(self) -> None:
        th3 = 1.0 / math.log2(3)
        r_full, _ = dense_max_phi_rho(295, 3, th3, n_phi=16, mode="full")
        r_mm, _ = dense_max_phi_rho(295, 3, th3, n_phi=16, mode="mm")
        rng = random.Random(2026)
        prim_n = len([z for z in range(1, 295) if math.gcd(z, 295) == 1])
        rand_phases = np.array([np.exp(2j * np.pi * rng.random()) for _ in range(prim_n)], dtype=np.complex128)
        best_rand = 0.0
        for idx in range(16):
            phi = 2.0 * math.pi * idx / 16
            mat, _, _ = build_prim_op_dense(295, 3, th3, phi, delta_split=0.2, mode="rand_m", custom_m_phases=rand_phases)
            best_rand = max(best_rand, float(np.max(np.abs(np.linalg.eigvals(mat)))))
        self.assertGreater(r_full, r_mm + 0.12)
        self.assertLess(abs(best_rand - r_full), 0.05)

    def test_causal_rand_all_and_rand_s_modes(self) -> None:
        th3 = 1.0 / math.log2(3)
        prim_n = len([z for z in range(1, 295) if math.gcd(z, 295) == 1])
        rng = random.Random(77)
        rand_phases = np.array([np.exp(2j * np.pi * rng.random()) for _ in range(prim_n)], dtype=np.complex128)
        m_all, zs_a, _ = build_prim_op_dense(295, 3, th3, 0.0, delta_split=0.2, mode="rand_all", custom_m_phases=rand_phases)
        m_s, zs_s, _ = build_prim_op_dense(295, 3, th3, 0.0, delta_split=0.2, mode="rand_s", custom_m_phases=rand_phases)
        self.assertEqual(len(zs_a), prim_n)
        self.assertEqual(len(zs_s), prim_n)
        rho_all = float(np.max(np.abs(np.linalg.eigvals(m_all))))
        rho_s = float(np.max(np.abs(np.linalg.eigvals(m_s))))
        self.assertGreater(rho_all, 0.65)
        self.assertGreater(rho_s, 0.65)

    def test_sparse_power_cross_check_on_6487(self) -> None:
        if not DEFAULT_NATIVE_JSON.exists():
            self.skipTest("native_results.json not generated yet")
        data = json.loads(DEFAULT_NATIVE_JSON.read_text())
        rec = next(r for r in data["gamma_ablation_records"] if int(r["d"]) == 6487)
        py_res = sparse_power_check_6487(float(rec["best_phi"]), steps=480)
        self.assertLess(abs(py_res["rho_full"] - float(rec["rho_full"])), 5e-3)
        self.assertLess(abs(py_res["rho_mm"] - float(rec["rho_mm"])), 5e-3)
        self.assertLess(abs(py_res["rho_omega1_s"] - float(rec["rho_omega1_s"])), 5e-3)
        self.assertLess(abs(py_res["rho_rand_all"] - float(rec["rho_rand_all_mean"])), 0.025)

    def test_schur_ceiling_records_exact_cross_check(self) -> None:
        if not DEFAULT_NATIVE_JSON.exists():
            self.skipTest("native_results.json not generated yet")
        data = json.loads(DEFAULT_NATIVE_JSON.read_text())
        sc = cross_check_schur_records(data)
        self.assertGreaterEqual(sc["checked"], 5)
        self.assertEqual(sc["max_mobius_diff"], 0)
        self.assertLess(sc["max_schur_lb_diff"], 1e-10)

    def test_native_results_two_stage_causal_and_controls(self) -> None:
        if not DEFAULT_NATIVE_JSON.exists():
            self.skipTest("native_results.json not generated yet")
        data = json.loads(DEFAULT_NATIVE_JSON.read_text())
        self.assertTrue(data["d5_cycle_check"]["has_cycle"])
        self.assertTrue(data["p19_cycle_check"]["has_cycle"])
        ga = data["gamma_ablation_records"]
        ctrl_mean = float(np.mean([r["rho_full"] for r in ga if r["family"] == "control"]))
        for rec in ga:
            self.assertFalse(rec["ass_dag_check"]["has_cycle"])
            self.assertTrue(rec["ass_dag_check"]["within_bound"])
            # M(1/5) only strictly collapses far below rho_full
            self.assertLess(rec["rho_mm"], rec["rho_full"] - 0.10)
            if rec["family"] in ("tight", "loose", "cofactor") and int(rec["k"]) >= 18:
                self.assertLess(rec["rho_rand_all_mean"], rec["rho_full"])
                self.assertLess(rec["rho_rand_s_mean"], rec["rho_full"])
                self.assertGreater(rec["rho_rand_all_mean"], ctrl_mean + 0.03)
                self.assertGreater(rec["rho_rand_s_mean"], ctrl_mean + 0.03)

    def test_exp_sum_parseval_hd_and_control_non_smooth(self) -> None:
        if not DEFAULT_NATIVE_JSON.exists():
            self.skipTest("native_results.json not generated yet")
        data = json.loads(DEFAULT_NATIVE_JSON.read_text())
        ctrls = [r for r in data["exp_sum_records"] if r["family"] == "control"]
        self.assertEqual(len(ctrls), 3)
        for rec in data["exp_sum_records"]:
            self.assertLess(rec["parseval_err1"], 1e-6)
            self.assertLess(rec["parseval_err2"], 1e-6)
            if rec["family"] in ("tight", "loose", "cofactor"):
                self.assertTrue(rec["argmax_in_hd"])
                self.assertEqual(rec["m_k_prim"], rec["m_k_hd"])
                self.assertIsNotNone(rec["argmax_smooth_rep"])
            else:
                self.assertIsNone(rec["argmax_smooth_rep"])

    def test_run_experiment_and_figure_generation(self) -> None:
        if not DEFAULT_NATIVE_JSON.exists():
            self.skipTest("native_results.json not generated yet")
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = Path(tmpdir)
            sum_path = tmp / "summary.json"
            fig_path = tmp / "h007_fig.png"
            res = run_experiment(DEFAULT_NATIVE_JSON, sum_path, fig_path)
            cc = res["cross_check"]
            self.assertGreaterEqual(cc["dense_checked"], 4)
            self.assertLess(cc["max_full_diff"], 1e-6)
            self.assertLess(cc["max_mm_diff"], 1e-6)
            self.assertLess(cc["max_w1s_diff"], 1e-6)
            self.assertLess(cc["sparse_6487_check"]["diff_full"], 5e-3)
            self.assertEqual(cc["schur_cross_check"]["max_mobius_diff"], 0)
            self.assertGreaterEqual(cc["dp_dft_checked"], 15)
            self.assertEqual(cc["max_n0_diff"], 0)
            self.assertLess(cc["max_mk_diff"], 1e-6)
            ms = res["mechanism_stats"]
            self.assertTrue(math.isfinite(ms["partial_corr_rho_gamma_given_k"]))
            self.assertTrue(math.isfinite(ms["partial_corr_rho_tuned_gamma_given_k"]))
            self.assertLess(abs(ms["partial_corr_rho_gamma_given_k"]), 0.25)
            self.assertGreater(ms["corr_rho_k"], 0.85)
            self.assertEqual(ms["total_d3_hd_hits"], ms["total_d3_count"])
            self.assertEqual(ms["total_d3_smooth_hits"], ms["total_d3_count"])
            self.assertEqual(ms["ctrl_smooth_hits"], 0)
            self.assertTrue(sum_path.exists())
            self.assertTrue(fig_path.exists())
            self.assertGreater(fig_path.stat().st_size, 10_000)


if __name__ == "__main__":
    unittest.main()
