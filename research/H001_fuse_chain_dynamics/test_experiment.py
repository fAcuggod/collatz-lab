"""Unit tests for H001 fuse-chain algebra, glide decomposition, and statistical helpers."""

from __future__ import annotations

from collections import Counter
from fractions import Fraction
import math
from pathlib import Path
import sys
import unittest

_THIS_DIR = Path(__file__).resolve().parent
_REPO_ROOT = _THIS_DIR.parents[1]
for path in (_REPO_ROOT / "src", _THIS_DIR):
    if str(path) not in sys.path:
        sys.path.insert(0, str(path))

from collatz_lab.core.orbits import stopping_time  # noqa: E402
from collatz_lab.parity.vectors import residue_for_parity_vector  # noqa: E402
from experiment import (  # noqa: E402
    ALPHA,
    FuseChain,
    analyze_slice,
    chi2_sf,
    compute_correlations,
    cramer_params,
    decompose_glide_cycles,
    deduplicate_regenerated_interior,
    fuse_chain_to_parity_vector,
    geometric_gof,
    iter_fuse_chains_up_to_bits,
    minimal_witness,
    parity_vector_to_fuse_chain,
    run_full_experiment,
    run_mc_barrier_control,
    run_track1_verification,
    solve_cramer_lambda,
    two_sample_chi2,
    verify_chain_on_start,
)


class TestTrack1FuseChains(unittest.TestCase):
    """Tests for the bijective fuse-chain <-> Terras parity-vector lemma."""

    def test_classic_27_double_fuse_witness_and_mod3(self) -> None:
        chain = FuseChain(fuses=(2, 5), drops=(2,))
        vec = fuse_chain_to_parity_vector(chain)
        self.assertEqual(vec, (1, 1, 0, 1, 1, 1, 1, 1, 0))
        self.assertEqual(len(vec), 9)
        self.assertEqual(chain.bit_length, 9)
        self.assertEqual(parity_vector_to_fuse_chain(vec), chain)

        residue, modulus, non_mult3 = minimal_witness(chain)
        self.assertEqual((residue, modulus, non_mult3), (27, 512, 539))
        self.assertTrue(verify_chain_on_start(27, chain))
        self.assertTrue(verify_chain_on_start(539, chain))
        self.assertNotEqual(non_mult3 % 3, 0)

    def test_omitting_trailing_zero_allows_longer_final_fuse(self) -> None:
        # Without the final 0, 11011111 (mod 256) admits 27 + 256 = 283 with t_2 = 6.
        truncated = (1, 1, 0, 1, 1, 1, 1, 1)
        r_trunc = residue_for_parity_vector(truncated)
        self.assertEqual(r_trunc, 27)
        longer_chain = FuseChain(fuses=(2, 6), drops=(2,))
        self.assertTrue(verify_chain_on_start(27 + 256, longer_chain))
        self.assertFalse(verify_chain_on_start(27 + 256, FuseChain(fuses=(2, 5), drops=(2,))))

    def test_exact_enumeration_counts_and_exhaustive_verification(self) -> None:
        for max_bits in (2, 3, 4, 8):
            chains = list(iter_fuse_chains_up_to_bits(max_bits))
            self.assertEqual(len(chains), 1 << (max_bits - 2))

        summary = run_track1_verification(max_bits=10)
        self.assertEqual(summary.total_chains, 256)
        self.assertEqual(summary.verified_chains, 256)
        self.assertEqual(summary.failures, 0)
        self.assertEqual(sum(summary.mod3_residue_counts.values()), 256)

    def test_invalid_fuse_chains_raise(self) -> None:
        with self.assertRaises(ValueError):
            FuseChain(fuses=(), drops=())
        with self.assertRaises(ValueError):
            FuseChain(fuses=(2, 2), drops=())
        with self.assertRaises(ValueError):
            FuseChain(fuses=(0,), drops=())
        with self.assertRaises(ValueError):
            FuseChain(fuses=(2, 2), drops=(1,))


class TestTrack2GlideAndStats(unittest.TestCase):
    """Tests for exact glide decomposition, Fraction peak ordering, Cramer, and chi2."""

    def test_decompose_known_glides_matches_stopping_time(self) -> None:
        rec5 = decompose_glide_cycles(5)
        self.assertEqual(rec5.syracuse_steps, 1)
        self.assertEqual(rec5.cycles, ((1, 4),))
        self.assertEqual(rec5.glide_peak, 5)
        self.assertEqual(rec5.peak_ratio, Fraction(1, 1))

        rec3 = decompose_glide_cycles(3)
        self.assertEqual(rec3.syracuse_steps, 2)
        self.assertEqual(rec3.cycles, ((2, 4),))
        self.assertEqual(rec3.glide_peak, 5)

        rec27 = decompose_glide_cycles(27)
        self.assertEqual(rec27.syracuse_steps, stopping_time(27, map_kind="syracuse"))
        self.assertEqual(rec27.cycles[:2], ((2, 2), (5, 2)))
        # Peak odd Syracuse step before 9232 is 3077 (3 * 3077 + 1 = 9232).
        self.assertEqual(rec27.glide_peak, 3077)
        self.assertEqual(sum(t for t, _ in rec27.cycles), rec27.syracuse_steps)

    def test_decompose_rejects_invalid_starts(self) -> None:
        for bad in (-3, 0, 1, 2, 4, 100):
            with self.assertRaises(ValueError):
                decompose_glide_cycles(bad)

    def test_exact_fraction_peak_ratio_beyond_float_precision(self) -> None:
        a = Fraction(10**20 + 3, 10**20 + 1)
        b = Fraction(10**20 + 4, 10**20 + 2)
        # In IEEE-754 float64 both round to 1.0, yet Fraction distinguishes them.
        self.assertEqual(float(a), float(b))
        self.assertGreater(a, b)

    def test_cramer_solver_identity_and_monotonicity(self) -> None:
        lam0 = solve_cramer_lambda(2.0 * ALPHA - 2.0)
        self.assertAlmostEqual(lam0, 0.0, places=11)

        prev_lam = -10.0
        for mu in (-3.0, -0.83, 0.0, 0.5, 2.0, 5.0):
            lam = solve_cramer_lambda(mu)
            _, _, recovered_mu = cramer_params(lam)
            self.assertAlmostEqual(recovered_mu, mu, places=10)
            self.assertGreater(lam, prev_lam)
            prev_lam = lam

        with self.assertRaises(ValueError):
            cramer_params(-math.log(2.0))
        with self.assertRaises(ValueError):
            cramer_params(math.log(2.0) / ALPHA)

    def test_chi2_sf_matches_exact_closed_forms(self) -> None:
        for x in (0.0, 0.5, 2.0, 5.0, 15.0, 40.0):
            self.assertAlmostEqual(chi2_sf(x, 2), math.exp(-0.5 * x), places=12)

        for x in (0.2, 1.0, 3.841458820694124, 10.827566170662733, 25.0):
            self.assertAlmostEqual(chi2_sf(x, 1), math.erfc(math.sqrt(0.5 * x)), places=12)

        self.assertEqual(chi2_sf(5000.0, 5), 0.0)

    def test_lag1_correlation_does_not_bridge_across_orbits(self) -> None:
        # Two 1-cycle slices: bridging would create a fake pair (1, 10) -> n_pairs must be 0.
        one_each = [((1, 2),), ((10, 2),)]
        corr_empty = compute_correlations(one_each)
        self.assertEqual(corr_empty.n_pairs, 0)

        # Two 2-cycle slices with identical ascending pairs (1->2 and 3->4):
        # within-orbit r = +1.0, whereas cross-orbit bridge (2->3) would differ.
        two_each = [((1, 2), (2, 2)), ((3, 2), (4, 2))]
        corr_within = compute_correlations(two_each)
        self.assertEqual(corr_within.n_pairs, 2)
        self.assertAlmostEqual(corr_within.pearson_tt, 1.0, places=12)

    def test_geometric_gof_tail_binning_respects_min_expected(self) -> None:
        counts = Counter({1: 50, 2: 25, 3: 13, 4: 6, 5: 4, 8: 2})
        gof = geometric_gof(counts, 0.5, fitted_params=0)
        self.assertGreaterEqual(gof.num_bins, 3)
        # Expected tail count = 100 * 0.5^(tail_start - 1) >= 5.0
        self.assertGreaterEqual(100.0 * (0.5 ** (gof.tail_start - 1)), 5.0)

    def test_truncated_to_half_bits_filters_large_fuses(self) -> None:
        slices = [((2, 2), (6, 2), (1, 2))]
        bits = [(10, 10, 10)]  # half bits = 5 -> (6, 2) excluded
        corr = compute_correlations(slices, orbit_bit_slices=bits, truncate_to_half_bits=True)
        self.assertEqual(corr.n_pairs, 0)
        self.assertEqual(corr.n_within, 2)

    def test_analyze_slice_and_two_sample_chi2_and_dedup(self) -> None:
        rec_a = decompose_glide_cycles(27)
        rec_b = decompose_glide_cycles(41)  # 41 is in 27's glide? Wait 27->41->31, 41 drops immediately
        rec_c = decompose_glide_cycles(31)  # 31 merges into 27's glide at 31 -> identical interior!
        st = analyze_slice(
            "test",
            "regenerated_interior",
            [rec_a.cycles[1:-1], rec_b.cycles[1:-1], rec_c.cycles[1:-1]],
        )
        self.assertEqual(st.total_cohort_orbits, 3)
        self.assertEqual(st.n_orbits, 2)  # rec_b has 1 cycle so empty interior

        dd = deduplicate_regenerated_interior([rec_a, rec_c])
        self.assertGreater(dd["raw_cycles"], dd["unique_cycles"])
        self.assertGreater(dd["shared_fraction"], 0.0)

        chi2_stat, df, p_val = two_sample_chi2(
            Counter({1: 50, 2: 25, 3: 15}), Counter({1: 48, 2: 27, 3: 15})
        )
        self.assertIsNotNone(df)
        self.assertIsNotNone(p_val)
        self.assertGreater(p_val, 0.5)
        self.assertGreaterEqual(chi2_stat, 0.0)

    def test_mc_barrier_control_and_full_smoke_run(self) -> None:
        walks, cap_hits = run_mc_barrier_control(num_walks=250, seed=1234)
        self.assertEqual(len(walks), 250)
        self.assertEqual(cap_hits, 0)
        self.assertTrue(all(w.cycles[0][0] >= 2 for w in walks))

        out = run_full_experiment(
            max_odd=199,
            max_bits_track1=8,
            mc_walks=200,
            generate_plot=False,
        )
        self.assertEqual(out["track1"].total_chains, 64)
        self.assertEqual(out["track1"].failures, 0)
        self.assertEqual(out["counts"]["total_odd"], 99)


if __name__ == "__main__":
    unittest.main()
