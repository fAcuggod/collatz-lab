"""Non-circular unit tests for the H022 exact oracle (`experiment.py`)."""

from __future__ import annotations

from fractions import Fraction
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import experiment as h022  # noqa: E402


class TestH022Oracle(unittest.TestCase):
    def test_exact_word_law_fraction_zero_error(self) -> None:
        res = h022.verify_exact_word_law_fraction(5, Fraction(1, 3))
        for row in res["exact_fraction_checks"]:
            self.assertEqual(row["marginal_err"], "0")
            self.assertEqual(row["coupling_err"], "0")

    def test_zero_wrapping_fraction_identity(self) -> None:
        res = h022.verify_zero_wrapping_fraction(5, Fraction(1, 3))
        for row in res["zero_wrapping_checks"]:
            self.assertEqual(row["max_err"], "0")

    def test_fft_parity_and_fekete_subadditivity(self) -> None:
        pi3_frac = h022.direct_pi_exact_fraction(5, Fraction(1, 3), 3)
        tr_par = h022.run_fft_trajectory(5, 1.0 / 3.0, 3)
        max_err = max(abs(float(pi3_frac[i]) - float(tr_par["_pi_n3"][i])) for i in range(125))
        self.assertLess(max_err, 1e-14)

        rc5, _, _ = h022.rho_crit_info(5)
        tr5 = h022.run_fft_trajectory(5, rc5, 7)
        self.assertLess(tr5["max_subadd_gap"], 0.0)
        for d in tr5["delta"]:
            self.assertGreater(d, 0.0)
        for dbl in tr5["doubling"]:
            self.assertLess(dbl["doubling_err"], 1e-13)
            self.assertGreater(dbl["delta_mix_kk"], 0.0)
        for pr in tr5["pinsker_step_ratio"]:
            self.assertLessEqual(pr, 1.0 + 1e-12)

    def test_wall11b_barrier68_fourier_and_periodic_lift(self) -> None:
        rc5, _, _ = h022.rho_crit_info(5)
        res = h022.verify_wall11b_barrier68(5, rc5, max_n=5)
        self.assertLess(res["max_dft_err"], 1e-13)
        self.assertLess(res["max_periodic_lift_err"], 1e-13)
        for row in res["fourier_gap_rows"]:
            self.assertLessEqual(row["gap_xi1"], row["ub_xi1"] + 1e-15)
        # Macro-interval deficit converges up toward D1
        d_ints = [r["delta_interval"] for r in res["periodic_lift_rows"]]
        self.assertLess(d_ints[0], d_ints[-1])
        self.assertLess(abs(d_ints[-1] - res["D1"]), 1e-3)
        # Non-circular direct-sum (no FFT) check of periodicLiftDist invariance at q=5, k=1, n=2
        q = 5
        rho_f = Fraction(1, 3)
        pi1_f = h022.direct_pi_exact_fraction(q, rho_f, 1)
        pi2_f = h022.direct_pi_exact_fraction(q, rho_f, 2)
        theta_f = (Fraction(1, 1) - rho_f) ** 4
        g1 = [(Fraction(1, 1) - theta_f) * (theta_f ** t) / (Fraction(1, 1) - theta_f ** q) for t in range(q)]
        g2 = [(Fraction(1, 1) - theta_f) * (theta_f ** t) / (Fraction(1, 1) - theta_f ** (q * q)) for t in range(q * q)]
        # Build log-base distribution at k=1 directly from exact Fraction pi1_f via base coset
        inv2 = pow(2, -1, q)
        p1 = [pi1_f[(pow(2, 4 * t, q) * inv2) % q] for t in range(q)]
        s1 = sum(p1)
        p1 = [x / s1 for x in p1]
        p2_lift = [p1[w % q] / q for w in range(q * q)]
        self.assertEqual(sum(p2_lift), Fraction(1, 1))
        # Direct cyclic convolution without FFT
        conv1 = [sum(p1[(z + t0) % q] * g1[t0] for t0 in range(q)) for z in range(q)]
        conv2 = [sum(p2_lift[(z + t0) % (q * q)] * g2[t0] for t0 in range(q * q)) for z in range(q * q)]
        for z in range(q * q):
            self.assertEqual(conv2[z], conv1[z % q] / q)
        self.assertEqual(sum(pi2_f), Fraction(1, 1))

    def test_kakutani_counterexample_exact(self) -> None:
        rows = h022.verify_kakutani_counterexample()
        for row in rows:
            M = float(row["M"])
            mu = [0.5, 1.0 / (2.0 * M), 1.0 / (2.0 * M), 0.5 - 1.0 / M]
            f_m = [1.0, M / 2.0, M / 2.0, 0.0]
            f_n = [1.0, M, 0.0, 0.0]
            self.assertTrue(all(x >= 0.0 for x in mu))
            self.assertAlmostEqual(sum(mu), 1.0, places=15)
            self.assertAlmostEqual(sum(m * f for m, f in zip(mu, f_m)), 1.0, places=15)
            self.assertAlmostEqual(sum(m * f for m, f in zip(mu, f_n)), 1.0, places=15)
            # Exact martingale conditional expectation on coarse block {1, 2}
            self.assertAlmostEqual(mu[1] * f_n[1] + mu[2] * f_n[2], (mu[1] + mu[2]) * f_m[1], places=15)
            a_m = sum(m * (f ** 0.5) for m, f in zip(mu, f_m))
            a_n = sum(m * (f ** 0.5) for m, f in zip(mu, f_n))
            tv = 0.5 * sum(m * abs(fn - fm) for m, fm, fn in zip(mu, f_m, f_n))
            self.assertAlmostEqual(a_m - a_n, row["drop"], places=15)
            self.assertAlmostEqual(tv, 0.25, places=15)
            self.assertLess(row["err"], 1e-15)
            self.assertAlmostEqual(row["tv_jump"], 0.25, places=15)
            self.assertGreater(a_n, 0.5)
        self.assertLess(rows[-1]["drop"], 1e-3)

    def test_cofinal_sequence_q5_summary(self) -> None:
        import json, math
        summary = json.loads((Path(__file__).resolve().parent / "results_summary.json").read_text())
        rows = summary["cofinal_sequence_q5"]
        self.assertGreaterEqual(len(rows), 5)
        _, _, lc5 = h022.rho_crit_info(5)
        lams = [r["lam_j"] for r in rows]
        self.assertTrue(all(1.0 < l < lc5 for l in lams))
        self.assertEqual(lams, sorted(lams))
        for r in rows:
            phi_check = 5.0 * (r["lam_j"] - 1.0) * (r["lam_j"] ** (-math.log(5.0) / math.log(2.0)))
            self.assertAlmostEqual(r["phiBalance"], phi_check, places=12)
            self.assertTrue(r["phiBalance_lt_1"])
            self.assertTrue(r["rho_j_lt_rhoH"])


if __name__ == "__main__":
    unittest.main()
