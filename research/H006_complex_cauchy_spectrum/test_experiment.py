"""Unit tests for H006 complex Cauchy spectrum, Theorems 1-4, and hostile-family sweeps."""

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
    build_fourier_op_dense,
    ca_word,
    coset_partition,
    dense_rho_prim,
    hs_bulk_radius,
    kl_ballot_curve,
    run_experiment,
    theorem1_l2_curve,
)


class TestH006ComplexCauchySpectrum(unittest.TestCase):
    def test_dense_fourier_spectrum_matches_canonical_values(self) -> None:
        th3 = 1.0 / math.log2(3)
        # Canonical checks from H005: d=5 (0.835897), d=13 (0.770186), M7=127 (~0.714)
        r5, _ = dense_rho_prim(5, 3, th3, n_phi=12, primitive_only=True)
        r13, _ = dense_rho_prim(13, 3, th3, n_phi=12, primitive_only=True)
        r127, _ = dense_rho_prim(127, 3, th3, n_phi=12, primitive_only=True)
        self.assertAlmostEqual(r5, 0.835897, places=4)
        self.assertAlmostEqual(r13, 0.770186, places=4)
        self.assertLess(r127, 0.75)

    def test_theorem1_universal_l2_wavepacket_barrier(self) -> None:
        rows = theorem1_l2_curve(d=10007, a=3, max_n=12)
        self.assertGreater(len(rows), 0)
        for row in rows:
            n_step = int(row["n"])
            self.assertGreaterEqual(float(row["op2_root"]) + 1e-12, float(row["rho_exact"]))
            if (row["thm1_lb_root"] or 0.0) > 0.0:
                self.assertGreaterEqual(float(row["op2_root"]) + 1e-12, float(row["thm1_lb_root"]))
            if (3**n_step) <= 10007:
                self.assertIsNotNone(row["hs_root"])
            else:
                self.assertIsNone(row["hs_root"])
        # Exact transient non-normality gap at n=3 vs asymptotic rho
        self.assertGreater(float(rows[2]["op2_root"]), float(rows[2]["rho_exact"]) + 0.15)

        # Direct complex wavepacket v_0 checks for phi = 0 and phi != 0, both a = 3 and a = 5
        for a, d, n, K in ((3, 1009, 1, 3), (5, 1009, 1, 2), (3, 2503, 2, 2)):
            R = K * n
            delta = (n * (1 << n) * (a**R)) / d
            self.assertLess(delta, 1.0 / math.pi)
            lb = math.sqrt(1.0 - 1.0 / K) * (1.0 - math.pi * delta)
            theta = 1.0 / math.log2(a)
            for phi in (0.0, 1.0, 2.3):
                mat = build_fourier_op_dense(d, a, theta, phi)
                v0 = np.zeros(d - 1, dtype=np.complex128)
                for r in range(R):
                    z = pow(a, r, d)
                    v0[z - 1] += np.exp(1j * r * phi) / math.sqrt(R)
                self.assertAlmostEqual(float(np.linalg.norm(v0)), 1.0, places=12)
                vn = v0
                for _ in range(n):
                    vn = mat @ vn
                self.assertGreaterEqual(float(np.linalg.norm(vn)) + 1e-12, lb)

    def test_theorem2_exact_phase_sum_identity_python(self) -> None:
        from itertools import combinations

        k, m, a, d, z0 = 8, 5, 3, 13, 7
        inv2 = pow(2, -1, d)
        inv2k = pow(inv2, k, d)
        c_vals = []
        for ones in combinations(range(k), m):
            w = [1 if t in ones else 0 for t in range(k)]
            rev = list(reversed(w))
            s_t = 0
            p_sum_nat = 0
            p_sum_mod = 0
            for t, bit in enumerate(w):
                if bit == 1:
                    zt = (z0 * pow(inv2, t, d) * pow(a, s_t, d)) % d
                    p_sum_nat += (1 << (k - 1 - t)) * (a**s_t)
                    p_sum_mod = (p_sum_mod + inv2 * zt) % d
                    s_t += 1
            c_val = ca_word(a, rev)
            self.assertEqual(p_sum_nat, c_val)
            self.assertEqual(p_sum_mod, (z0 * inv2k * c_val) % d)
            self.assertLess(c_val, a**k)
            c_vals.append(c_val)

        # Exact Fourier-integral matrix identity: (1/(k+1)) sum_r e^{i m phi_r} (A^k)_{z0, z0}
        # On (k=8, m=5, d=13), D3(8, 5) = 13 divides 2^k - 3^m identically.
        th3 = 1.0 / math.log2(3)
        n_pts = k + 1
        diag_avg = 0.0j
        for r in range(n_pts):
            phi = 2.0 * math.pi * r / n_pts
            mat_k = np.linalg.matrix_power(build_fourier_op_dense(d, a, th3, phi), k)
            diag_avg += np.exp(1j * m * phi) * mat_k[z0 - 1, z0 - 1]
        diag_avg /= n_pts
        rhs = ((1.0 - th3) ** (k - m)) * (th3**m) * sum(
            np.exp(2j * math.pi * ((z0 * inv2k * c_val) % d) / d) for c_val in c_vals
        )
        self.assertLess(abs(diag_avg - rhs), 1e-10)

    def test_theorem3_hs_bulk_phi_independence_and_injectivity(self) -> None:
        th3 = 1.0 / math.log2(3)
        # 1-step exact bulk identity at d = 47: ||A||_HS^2 / (d-1) == (1-th)^2 + th^2
        for phi in (0.0, 0.9, math.pi):
            mat47 = build_fourier_op_dense(47, 3, th3, phi)
            rms_sq = float(np.linalg.norm(mat47, "fro") ** 2) / 46.0
            self.assertAlmostEqual(rms_sq, (1.0 - th3) ** 2 + th3**2, places=11)

        # At p = 83 (3^4 = 81 <= 83, ord_83(3) = 41), t=4 has exact zero off-diagonal collisions,
        # no phi-dependence, and matches the exact Theorem 3(3) closed HS formula!
        m0 = build_fourier_op_dense(83, 3, th3, 0.0)
        m1 = build_fourier_op_dense(83, 3, th3, 1.8)
        hs0 = float(np.linalg.norm(np.linalg.matrix_power(m0, 4), "fro") ** 2)
        hs1 = float(np.linalg.norm(np.linalg.matrix_power(m1, 4), "fro") ** 2)
        self.assertAlmostEqual(hs0, hs1, places=10)
        closed_hs_4 = 83.0 * (((1.0 - th3) ** 2 + th3**2) ** 4) - sum(
            ((1.0 - th3) ** (8 - 2 * j)) * (th3 ** (2 * j)) * (math.comb(4, j) ** 2) for j in range(5)
        )
        self.assertAlmostEqual(hs0, closed_hs_4, places=10)
        self.assertLess(hs0, 83.0 * (((1.0 - th3) ** 2 + th3**2) ** 4))

        # At p = 13 (ord_13(3) = 3): phi-independent at t = 1, 2, then strictly phi-dependent at t = 3
        p13_0 = build_fourier_op_dense(13, 3, th3, 0.0)
        p13_1 = build_fourier_op_dense(13, 3, th3, 1.4)
        for t in (1, 2):
            h0 = float(np.linalg.norm(np.linalg.matrix_power(p13_0, t), "fro") ** 2)
            h1 = float(np.linalg.norm(np.linalg.matrix_power(p13_1, t), "fro") ** 2)
            self.assertAlmostEqual(h0, h1, places=10)
        h0_t3 = float(np.linalg.norm(np.linalg.matrix_power(p13_0, 3), "fro") ** 2)
        h1_t3 = float(np.linalg.norm(np.linalg.matrix_power(p13_1, 3), "fro") ** 2)
        self.assertGreater(abs(h0_t3 - h1_t3), 1e-2)

    def test_theorem4_prime_power_and_coset_block_decomposition(self) -> None:
        th3 = 1.0 / math.log2(3)
        # d = 5^2 = 25: max(rho(5), rho_prim(25)) == rho_full(25) + exact zero off-block coupling
        r_full, _ = dense_rho_prim(25, 3, th3, n_phi=12, primitive_only=False)
        r_5, _ = dense_rho_prim(5, 3, th3, n_phi=12, primitive_only=True)
        r_25p, _ = dense_rho_prim(25, 3, th3, n_phi=12, primitive_only=True)
        self.assertAlmostEqual(r_full, max(r_5, r_25p), places=10)

        mat25 = build_fourier_op_dense(25, 3, th3, 0.7, mask=None)
        zs25 = np.arange(1, 25, dtype=np.int64)
        idx_p5 = np.flatnonzero(np.gcd(zs25, 25) == 5)
        idx_p25 = np.flatnonzero(np.gcd(zs25, 25) == 1)
        self.assertLess(float(np.max(np.abs(mat25[np.ix_(idx_p5, idx_p25)]))), 1e-15)
        self.assertLess(float(np.max(np.abs(mat25[np.ix_(idx_p25, idx_p5)]))), 1e-15)

        # Coset invariance and block-zeroing on D3(13, 8) = 1631 (2 cosets of H_d)
        _, cosets = coset_partition(1631, 3)
        self.assertEqual(len(cosets), 2)
        inv2 = pow(2, -1, 1631)
        inv2a = (inv2 * 3) % 1631
        for cls in cosets:
            cls_set = set(cls)
            for z in cls:
                self.assertIn((inv2 * z) % 1631, cls_set)
                self.assertIn((inv2a * z) % 1631, cls_set)

        zs1631 = np.arange(1, 1631, dtype=np.int64)
        prim_mask = np.gcd(zs1631, 1631) == 1
        prim_mat = build_fourier_op_dense(1631, 3, th3, 0.7, mask=prim_mask)
        prim_zs = list(zs1631[prim_mask])
        pos_map = {int(z): i for i, z in enumerate(prim_zs)}
        coset_idx = [[pos_map[z] for z in cls] for cls in cosets]
        for i in range(len(coset_idx)):
            for j in range(i + 1, len(coset_idx)):
                self.assertLess(float(np.max(np.abs(prim_mat[np.ix_(coset_idx[i], coset_idx[j])]))), 1e-15)
        rho_whole = float(np.max(np.abs(np.linalg.eigvals(prim_mat))))
        rho_coset_max = max(
            float(np.max(np.abs(np.linalg.eigvals(prim_mat[np.ix_(c_idx, c_idx)]))))
            for c_idx in coset_idx
        )
        self.assertAlmostEqual(rho_whole, rho_coset_max, places=10)

    def test_native_results_cross_check_and_hostile_separation(self) -> None:
        if not DEFAULT_NATIVE_JSON.exists():
            self.skipTest("native_results.json not generated yet")
        data = json.loads(DEFAULT_NATIVE_JSON.read_text())
        self.assertEqual(data["theorem2_phase_sum"]["mismatches"], 0)

        dense_checked = 0
        for rec in data["spectrum_records"]:
            d = int(rec["d"])
            if d <= 350:
                n_phi = 12 if d <= 3000 else 8
                r_py, _ = dense_rho_prim(d, int(rec["a"]), 1.0 / math.log2(int(rec["a"])), n_phi=n_phi, primitive_only=bool(rec["primitive_only"]))
                self.assertAlmostEqual(r_py, float(rec["rho_prim"]), places=4)
                dense_checked += 1
        self.assertEqual(dense_checked, 22)

        # Theorem 1 & 3 & Coset JSON validation
        for t1 in data["theorem1_checks"]:
            self.assertLess(t1["delta"], 1.0 / math.pi)
            self.assertGreaterEqual(t1["actual_l2_norm"], t1["analytic_lb"])
        c6487 = next(c for c in data["coset_records"] if c["d"] == 6487)
        self.assertGreater(c6487["h_coset_rho"], c6487["max_non_h_coset_rho"] + 0.04)
        p13_t2 = next(r for r in data["theorem3_hs_checks"] if r["p"] == 13 and r["t"] == 2)
        p13_t3 = next(r for r in data["theorem3_hs_checks"] if r["p"] == 13 and r["t"] == 3)
        self.assertAlmostEqual(p13_t2["hs_sq_phi0"], p13_t2["hs_sq_phi14"], places=8)
        self.assertGreater(abs(p13_t3["hs_sq_phi0"] - p13_t3["hs_sq_phi14"]), 1e-2)
        p83_t5 = next(r for r in data["theorem3_hs_checks"] if r["p"] == 83 and r["t"] == 5)
        self.assertAlmostEqual(p83_t5["hs_sq_phi0"], p83_t5["formula_hs_sq"], places=8)

        # Check prime controls + Mersenne + prime powers stay near bulk while D3 climbs
        mersenne = [r["rho_prim"] for r in data["spectrum_records"] if r["family"] == "mersenne_small_ord" and r["a"] == 3]
        self.assertTrue(all(x < 0.78 for x in mersenne))
        p_powers = [r["rho_prim"] for r in data["spectrum_records"] if r["family"] == "prime_power"]
        self.assertTrue(all(x < 0.75 for x in p_powers))
        d3_big = [r["rho_prim"] for r in data["spectrum_records"] if r["label"] in ("D3(20,12)=517135", "D3(21,13)=502829", "D3(24,15)=2428309", "D3(23,14)=3605639", "D3(27,17)/5=1015513")]
        self.assertTrue(all(x > 0.80 for x in d3_big))
        d3_27 = next(r["rho_prim"] for r in data["spectrum_records"] if r["label"] == "D3(27,17)=5077565")
        self.assertGreater(d3_27, 0.79)

        # Check KL ballot resonance curve beats bulk near 13/21 and crosses over by theta=0.85
        sw = data["theta_sweep_d502829"]
        peak_row = min(sw, key=lambda row: abs(row["theta"] - 13.0 / 21.0))
        self.assertGreater(peak_row["power_rate"], 0.80)
        high_th = max(sw, key=lambda row: row["theta"])
        self.assertAlmostEqual(high_th["power_rate"], hs_bulk_radius(high_th["theta"]), delta=0.03)
        self.assertLessEqual(kl_ballot_curve(high_th["theta"], 13.0 / 21.0), high_th["power_rate"])

    def test_run_experiment_and_figure_generation(self) -> None:
        if not DEFAULT_NATIVE_JSON.exists():
            self.skipTest("native_results.json not generated yet")
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp_dir = Path(tmpdir)
            sum_path = tmp_dir / "summary.json"
            fig_path = tmp_dir / "fig.png"
            res = run_experiment(DEFAULT_NATIVE_JSON, sum_path, fig_path)
            self.assertEqual(res["cross_check_dense"]["dense_checked"], 22)
            self.assertLess(res["cross_check_dense"]["max_abs_diff"], 1e-6)
            self.assertTrue(sum_path.exists())
            self.assertTrue(fig_path.exists())
            self.assertGreater(fig_path.stat().st_size, 10_000)


if __name__ == "__main__":
    unittest.main()
