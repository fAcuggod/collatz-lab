"""Unit tests for the H017 exact Python oracle, rational Track 1 invariants, and verdicts."""

from __future__ import annotations

import math
import unittest
from fractions import Fraction

from research.H017_spine_spreading_and_core_witness.experiment import (
    c1_fraction,
    evaluate_sweep_verdicts,
    regime_lambdas,
    solve_h017_sweep_f64,
    solve_tilted_density_exact_fraction,
    verify_exact_rational_track1,
)


class TestH017Oracle(unittest.TestCase):
    def test_exact_rational_track1_q5_and_q7(self) -> None:
        """Verify S1 (all e in Fin d_q), marginal consistency, M1, and M2 in exact Fraction arithmetic."""
        for q, r_max, lam in (
            (5, 4, Fraction(5, 4)),
            (5, 4, Fraction(3, 2)),
            (7, 3, Fraction(9, 8)),
            (7, 3, Fraction(5, 4)),
        ):
            res = verify_exact_rational_track1(q, r_max, lam)
            self.assertTrue(res["c1_lt_one"])
            self.assertGreater(res["delta0"], 0.0)
            self.assertGreater(res["s1_checks"], 0)

    def test_exact_linf_telescope_identity(self) -> None:
        """Verify exact telescoping |f_k(z) - f_m(proj z)| <= sum_{j=m}^{k-1} TV_1^(inf)(j) in Fraction."""
        q, r_max, lam = 5, 4, Fraction(5, 4)
        dens = solve_tilted_density_exact_fraction(q, r_max, lam)
        tv_inf: list[Fraction] = []
        for r in range(2, r_max + 1):
            prev_len = q ** (r - 2)
            step = max(abs(dens[r - 1][i] - dens[r - 2][i % prev_len]) for i in range(q ** (r - 1)))
            tv_inf.append(step)

        # Check m = 1 (f_1 = C1) to r = 4
        total_tv = sum(tv_inf, Fraction(0, 1))
        c1 = c1_fraction(q, lam)
        for val in dens[r_max - 1]:
            self.assertLessEqual(abs(val - c1), total_tv)

    def test_f64_vs_exact_fraction_parity(self) -> None:
        """Check that solve_h017_sweep_f64 matches exact Fraction densities to < 1e-13."""
        q, r_max, lam_frac = 5, 4, Fraction(5, 4)
        dens_exact = solve_tilted_density_exact_fraction(q, r_max, lam_frac)
        sw = solve_h017_sweep_f64(q, r_max, "custom", float(lam_frac))
        for r in range(1, r_max + 1):
            lv = sw["levels"][r - 1]
            exact_min = float(min(dens_exact[r - 1]))
            exact_max = float(max(dens_exact[r - 1]))
            self.assertAlmostEqual(lv["min_f"], exact_min, places=13)
            self.assertAlmostEqual(lv["max_f"], exact_max, places=13)
            self.assertLess(lv["mass_err"], 1e-13)
            if r == 1:
                self.assertIsNone(lv["marginal_err"])
            else:
                self.assertLess(lv["marginal_err"], 1e-13)
            for cyl in lv["cylinders"]:
                self.assertTrue(cyl["spreading_ok"])

    def test_fekete_c1_obstruction_strictly_below_one(self) -> None:
        """M2: For q in {5, 7, 11, 13} across all regimes, C1_q < 1 strictly and delta0 > 0."""
        for q in (5, 7, 11, 13):
            for regime, lam in regime_lambdas(q):
                sw = solve_h017_sweep_f64(q, 3, regime, lam)
                self.assertLess(sw["c1"], 1.0)
                delta0 = -math.log(sw["c1"])
                self.assertGreater(delta0, 0.0)
                # Pure Fekete bound C1^k decays exponentially faster than exp(-(delta0/2)*k)
                for k in range(1, 6):
                    self.assertLess(sw["c1"] ** k, math.exp(-0.5 * delta0 * k))

    def test_small_sweep_invariants_and_verdict_engine(self) -> None:
        """Exercise verdict evaluation and invariant checks on q=5 r=6."""
        for regime, lam in regime_lambdas(5):
            sw = solve_h017_sweep_f64(5, 6, regime, lam)
            prev_min = sw["c1"]
            for lv in sw["levels"]:
                self.assertLessEqual(lv["min_f"], prev_min + 1e-13)
                prev_min = lv["min_f"]
                for cyl in lv["cylinders"]:
                    self.assertTrue(cyl["spreading_ok"])
            v = evaluate_sweep_verdicts(sw)
            self.assertIn(
                v["linf_verdict"],
                ("Linf_SHORTCUT_SUPPORTED", "Linf_SHORTCUT_REFUTED", "INCONCLUSIVE"),
            )
            self.assertIn(
                v["l1_verdict"], ("L1_MIXING_SUPPORTED", "REFUTED", "INCONCLUSIVE")
            )
            self.assertIn("1", v["cylinders"])
            self.assertIn("2", v["cylinders"])

    def test_exact_linf_spike_exponential_blowup_fraction(self) -> None:
        """Verify Theorem E1-NoGo exact Fraction blowup at fixedSpike_q whenever q*(1 - 1/lam) > 1."""
        for q, r_max, lam in ((5, 4, Fraction(3, 2)), (7, 3, Fraction(5, 4))):
            # q*(1 - 1/lam): q=5 -> 5/3 > 1; q=7 -> 7/5 > 1
            q_rho = Fraction(q, 1) * (Fraction(1, 1) - Fraction(1, 1) / lam)
            self.assertGreater(q_rho, Fraction(1, 1))
            c1 = c1_fraction(q, lam)
            dens = solve_tilted_density_exact_fraction(q, r_max, lam)
            for k in range(1, r_max + 1):
                mod = q ** (k - 1)
                if mod == 1:
                    i_star = 0
                else:
                    inv = pow(2 * (q - 2), -1, mod)
                    i_star = (inv * (1 - q)) % mod
                self.assertGreaterEqual(dens[k - 1][i_star], (q_rho ** (k - 1)) * c1)


if __name__ == "__main__":
    unittest.main()
