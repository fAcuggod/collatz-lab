"""Unit tests and exact completeness checks for H003 joint modular sieving."""

from __future__ import annotations

from collections import deque
from fractions import Fraction
from pathlib import Path
import sys
import unittest

_THIS_DIR = Path(__file__).resolve().parent
_REPO_ROOT = _THIS_DIR.parents[1]
_SRC_DIR = _REPO_ROOT / "src"
for _p in (str(_THIS_DIR), str(_SRC_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from collatz_lab.core.maps import step_terras
from collatz_lab.parity.sieve import sieve_mod_2k
from collatz_lab.parity.vectors import affine_form, parity_vector, residue_for_parity_vector
from experiment import (
    ParetoPoint,
    coalescence_sieve_mod_2k,
    compute_pareto_frontier,
    crt_combine,
    find_coalescence_certificate,
    joint_sieve_mod_2k_3r,
    preimage_sieve_mod_3r,
    run_full_experiment,
    verify_certificate_on_integer,
)


def _unpruned_bruteforce_certificate(y_mod: int, j: int, m: int, constant_c: int, r: int) -> bool:
    """Independent unpruned BFS (b_min=1, forbid_first=None, no double-U0 skip)."""
    b_max = m + r
    if b_max == 0 or y_mod % 3 == 0:
        return False
    p3_r = 3**r
    p3_m = 3**m
    rhs = p3_r << j
    if (1 << (m + r)) > rhs:
        return False

    mod_init = 3**b_max
    queue: deque[tuple[int, int, int, int, int, int]] = deque(
        [(y_mod % mod_init, mod_init, 0, 0, 1, 0)]
    )
    while queue:
        rem, mod_cur, b, a, p3_b, const_d = queue.popleft()
        if b < b_max and rem % 3 == 2:
            nb = b + 1
            nl = a + nb
            np3_b = p3_b * 3
            nd = 2 * const_d + p3_b
            raw_a = p3_m << nl
            raw_q = np3_b << j
            raw_b = (constant_c << nl) - (nd << j)
            if raw_a < raw_q or (raw_a == raw_q and raw_b < 0):
                return True
            if nb < b_max:
                nmod = mod_cur // 3
                nrem = ((2 * rem - 1) // 3) % nmod
                if nrem % 3 != 0:
                    queue.append((nrem, nmod, nb, a, np3_b, nd))
        na = a + 1
        if (1 << (na + m + r)) <= rhs:
            queue.append(((2 * rem) % mod_cur, mod_cur, b, na, p3_b, 2 * const_d))
    return False


def _unpruned_joint_survivors(k: int, r: int) -> set[tuple[int, int]]:
    """Independent unpruned brute-force classification over all (res_2, res_3) in Z/(2^k*3^r)Z."""
    pre = preimage_sieve_mod_3r(r)
    mod2 = 1 << k
    p3_r = 3**r
    survivors: set[tuple[int, int]] = set()
    for r2 in range(mod2):
        # Compute forward Terras prefixes j = 1..k for residue r2 mod 2^k
        for s in pre.surviving_residues:
            eliminated = False
            x = r2
            m = 0
            c = 0
            for j in range(1, k + 1):
                if x & 1 == 0:
                    x >>= 1
                else:
                    x = (3 * x + 1) >> 1
                    m += 1
                    c = 3 * c + (1 << (j - 1))
                # Update modular residual value mod 2^j -> already exact for n mod 2^j:
                # Recompute affine constants cleanly on r2 & ((1 << j) - 1)
                p3_m = 3**m
                if p3_m < (1 << j):
                    eliminated = True
                    break
                if m + r >= 1:
                    e_tot = m + r
                    mod_tot = p3_m * p3_r
                    inv2 = pow(1 << j, -1, mod_tot)
                    y_mod = ((p3_m * s + c) * inv2) % mod_tot
                    if _unpruned_bruteforce_certificate(y_mod, j, m, c, r):
                        eliminated = True
                        break
            if not eliminated:
                survivors.add((r2, s))
    return survivors


class TestH003JointModularSieve(unittest.TestCase):
    def test_baseline_sieve_mod_2k_consistency_and_k0_equivalence(self) -> None:
        for k in range(1, 13):
            a_res = sieve_mod_2k(k)
            b_res = coalescence_sieve_mod_2k(k)
            d_k0 = joint_sieve_mod_2k_3r(k, 0, store_survivors=True)
            # In BFS, shallow B-contractions prune subtrees before deeper A-descents are visited,
            # so tree-attributed descent_count <= total a_res.eliminated_count.
            self.assertLessEqual(b_res.descent_count, a_res.eliminated_count)
            self.assertEqual(
                b_res.descent_count + b_res.contraction_count + b_res.slope1_count,
                b_res.eliminated_count,
            )
            self.assertTrue(set(b_res.surviving_residues).issubset(set(a_res.surviving_residues)))
            self.assertEqual(d_k0.surviving_count, len(b_res.surviving_residues))
            self.assertEqual(
                {pair[0] for pair in (d_k0.surviving_pairs or ())},
                set(b_res.surviving_residues),
            )
            self.assertEqual(d_k0.coupled_extra_vs_bc, 0)

    def test_canonical_positive_controls(self) -> None:
        pre1 = preimage_sieve_mod_3r(1, store_certificates=True)
        self.assertEqual(pre1.surviving_residues, (0, 1))
        cert2 = pre1.certificates[2]
        self.assertEqual((cert2.coeff_a, cert2.coeff_b, cert2.coeff_q, cert2.cutoff), (2, -1, 3, 0))
        ok, n_prime = verify_certificate_on_integer(5, cert2)
        self.assertTrue(ok)
        self.assertEqual(n_prime, 3)

        pre2 = preimage_sieve_mod_3r(2, store_certificates=True)
        self.assertEqual(pre2.surviving_residues, (0, 1, 3, 6, 7))
        cert4 = pre2.certificates[4]
        self.assertEqual((cert4.coeff_a, cert4.coeff_b, cert4.coeff_q, cert4.cutoff), (8, -5, 9, 0))
        ok, n_prime = verify_certificate_on_integer(13, cert4)
        self.assertTrue(ok)
        self.assertEqual(n_prime, 11)

        b6 = coalescence_sieve_mod_2k(6, store_certificates=True)
        self.assertIn(15, b6.certificates)
        cert15 = b6.certificates[15]
        self.assertEqual((cert15.coeff_a, cert15.coeff_b, cert15.coeff_q, cert15.cutoff), (27, 11, 32, 2))
        ok15, np15 = verify_certificate_on_integer(15, cert15)
        self.assertTrue(ok15)
        self.assertEqual(np15, 13)
        ok79, np79 = verify_certificate_on_integer(79, cert15)
        self.assertTrue(ok79)
        self.assertEqual(np79, 67)

    def test_slope1_positive_and_backtracking_rejection(self) -> None:
        # Trivial self-loop (n -> T^j(n) -> n): e.g., j=1, m=1, C=1 gives T(n) = (3n+1)/2.
        # Backtracking U_1(T(n)) = n has A=Q=6, B=0 and MUST be rejected (return None).
        y_trivial = (1 * pow(2, -1, 3)) % 3
        self.assertIsNone(find_coalescence_certificate(y_trivial, j=1, m=1, constant_c=1, r=0))

        # Genuine slope-1 translation (A == Q, B < 0) produced directly by find_coalescence_certificate:
        # v_bits=(0, 1, 4, 5, 6, 7, 8) at j=11, m=7 gives C=4591, which merges with the backward word of
        # w_target=(0, 2, 5, 6, 7, 8, 10) (D=8965, length 11), yielding n' = n + (4591 - 8965) / 3^7 = n - 2.
        v_bits = [1 if i in (0, 1, 4, 5, 6, 7, 8) else 0 for i in range(11)]
        form = affine_form(v_bits)
        c_val = form.constant
        p3_m = form.multiplier
        self.assertEqual(c_val, 4591)
        y_mod = (c_val * pow(1 << 11, -1, p3_m)) % p3_m
        slope1_cert = find_coalescence_certificate(
            y_mod, j=11, m=7, constant_c=c_val, r=0, forbid_first=0, b_min=7
        )
        self.assertIsNotNone(slope1_cert)
        assert slope1_cert is not None
        self.assertEqual(slope1_cert.kind, "slope1")
        self.assertEqual((slope1_cert.coeff_a, slope1_cert.coeff_b, slope1_cert.coeff_q, slope1_cert.cutoff), (1, -2, 1, 0))
        n_witness = residue_for_parity_vector(v_bits)
        if n_witness <= 2:
            n_witness += 1 << 11
        self.assertEqual(parity_vector(n_witness, 11), tuple(v_bits))
        ok, n_prime = verify_certificate_on_integer(n_witness, slope1_cert)
        self.assertTrue(ok)
        self.assertEqual(n_prime, n_witness - 2)

    def test_exhaustive_certificate_replay_via_step_terras(self) -> None:
        for k, r in ((6, 0), (8, 0), (6, 1), (6, 2), (5, 3), (4, 4), (6, 4)):
            res = joint_sieve_mod_2k_3r(k, r, store_survivors=True, store_certificates=True)
            assert res.certificates is not None
            assert res.surviving_pairs is not None
            surv_set = set(res.surviving_pairs)
            checked = 0
            for r2 in range(1 << k):
                for s in range(3**r):
                    if (r2, s) in surv_set:
                        continue
                    cert = res.certificates[(r2, s)]
                    base_res = crt_combine(r2, k, s, r)
                    first_n = base_res
                    if first_n <= cert.cutoff:
                        step = ((cert.cutoff - first_n) // res.modulus) + 1
                        first_n += step * res.modulus
                    for mult in range(3):
                        n = first_n + mult * res.modulus
                        ok, n_prime = verify_certificate_on_integer(n, cert)
                        self.assertTrue(ok, f"Failed replay at ({k},{r}) class=({r2},{s}) n={n}")
                        self.assertLess(n_prime, n)
                        checked += 1
            self.assertEqual(checked, 3 * res.eliminated_count)

    def test_inductive_convergence_sweep_1_to_2000(self) -> None:
        res = joint_sieve_mod_2k_3r(6, 2, store_survivors=True, store_certificates=True)
        assert res.surviving_pairs is not None
        assert res.certificates is not None
        surv_set = set(res.surviving_pairs)
        converged: dict[int, bool] = {1: True}

        def direct_converges(x: int) -> bool:
            cur = x
            while cur not in converged:
                cur = step_terras(cur)
            return converged[cur]

        for n in range(1, 2001):
            pair = (n % 64, n % 9)
            if n <= res.threshold or pair in surv_set:
                converged[n] = direct_converges(n)
            else:
                cert = res.certificates[pair]
                ok, n_prime = verify_certificate_on_integer(n, cert)
                self.assertTrue(ok, f"Certificate failed on n={n}")
                self.assertTrue(1 <= n_prime < n and converged[n_prime])
                converged[n] = True
            self.assertTrue(converged[n])

    def test_completeness_against_unpruned_bruteforce_bfs(self) -> None:
        for k in range(1, 8):
            fast_b = coalescence_sieve_mod_2k(k, use_non_backtrack=True, use_double_u0_skip=True)
            raw_b = coalescence_sieve_mod_2k(k, use_non_backtrack=False, use_double_u0_skip=False)
            self.assertEqual(fast_b.surviving_residues, raw_b.surviving_residues)
            expected_b = {pair[0] for pair in _unpruned_joint_survivors(k, 0)}
            self.assertEqual(set(fast_b.surviving_residues), expected_b)

        for k in range(1, 7):
            for r in (1, 2):
                fast_d = joint_sieve_mod_2k_3r(
                    k, r, store_survivors=True, use_non_backtrack=True, use_double_u0_skip=True
                )
                expected_d = _unpruned_joint_survivors(k, r)
                self.assertEqual(set(fast_d.surviving_pairs or ()), expected_d)

        # Include r=4 where genuine coupled D certificates and dead-leaf rescues (3 | n) activate.
        for k in range(1, 5):
            fast_d4 = joint_sieve_mod_2k_3r(
                k, 4, store_survivors=True, use_non_backtrack=True, use_double_u0_skip=True
            )
            expected_d4 = _unpruned_joint_survivors(k, 4)
            self.assertEqual(set(fast_d4.surviving_pairs or ()), expected_d4)
        self.assertGreater(joint_sieve_mod_2k_3r(4, 4).coupled_extra_vs_bc, 0)

    def test_dead_leaf_invariant_and_27_persistence(self) -> None:
        for r in range(1, 9):
            pre = preimage_sieve_mod_3r(r)
            for s in range(0, pre.modulus, 3):
                self.assertIn(s, pre.surviving_residues)
            self.assertGreaterEqual(pre.surviving_fraction_exact, Fraction(1, 3))
            self.assertIn(27 % pre.modulus, pre.surviving_residues)

        for k in range(1, 13):
            a_res = sieve_mod_2k(k)
            self.assertIn(27 % a_res.modulus, a_res.surviving_residues)

    def test_crt_bijection_inclusion_chain_and_exact_accounting(self) -> None:
        for k, r in ((6, 1), (6, 2), (5, 3), (4, 4), (6, 4)):
            a_set = set(sieve_mod_2k(k).surviving_residues)
            b_set = set(coalescence_sieve_mod_2k(k).surviving_residues)
            pre_set = set(preimage_sieve_mod_3r(r).surviving_residues)
            d_res = joint_sieve_mod_2k_3r(k, r, store_survivors=True)
            assert d_res.surviving_pairs is not None
            d_set = set(d_res.surviving_pairs)

            c_set = {(r2, s) for r2 in a_set for s in pre_set}
            bc_set = {(r2, s) for r2 in b_set for s in pre_set}
            self.assertTrue(d_set.issubset(bc_set))
            self.assertTrue(bc_set.issubset(c_set))
            self.assertEqual(len(bc_set) - len(d_set), d_res.coupled_extra_vs_bc)
            if r >= 4 and k >= 4:
                self.assertGreater(d_res.coupled_extra_vs_bc, 0)
                self.assertGreater(d_res.rescued_dead_leaves_vs_bc, 0)

            # Check CRT residues are all distinct and span Z/(2^k * 3^r)Z bijectively
            combined = {
                crt_combine(r2, k, s, r)
                for r2 in range(1 << k)
                for s in range(3**r)
            }
            self.assertEqual(len(combined), d_res.modulus)
            self.assertEqual(min(combined), 0)
            self.assertEqual(max(combined), d_res.modulus - 1)

            # Exact disjoint tree accounting identity
            accounted = (
                d_res.preimage_j0_classes
                + d_res.descent_classes
                + d_res.free_mod2k_contraction_classes
                + d_res.free_mod2k_slope1_classes
                + d_res.tree_coupled_classes
            )
            self.assertEqual(accounted, d_res.eliminated_count)
            self.assertEqual(d_res.eliminated_count + d_res.surviving_count, d_res.modulus)

    def test_pareto_frontier_exact_fraction_and_ties(self) -> None:
        pts = [
            ParetoPoint("A", 4, 0, 16, Fraction(3, 16), 1),
            ParetoPoint("B", 4, 0, 16, Fraction(3, 16), 1),  # tie: higher rank/same frac
            ParetoPoint("D", 3, 1, 24, Fraction(1, 4), 2),   # dominated by B(4,0)
            ParetoPoint("D", 4, 1, 48, Fraction(1, 8), 2),   # new Pareto step
            ParetoPoint("C", 4, 1, 48, Fraction(5, 32), 1),  # dominated at same budget
            ParetoPoint("A", 6, 0, 64, Fraction(1, 8), 4),   # dominated by D(4,1) with equal frac at larger budget
        ]
        frontier = compute_pareto_frontier(pts)
        self.assertEqual([(p.regime, p.budget, p.surviving_fraction) for p in frontier], [
            ("A", 16, Fraction(3, 16)),
            ("D", 48, Fraction(1, 8)),
        ])

    def test_input_validation_and_fast_smoke_run(self) -> None:
        with self.assertRaises(ValueError):
            preimage_sieve_mod_3r(-1)
        with self.assertRaises(ValueError):
            coalescence_sieve_mod_2k(0)
        with self.assertRaises(ValueError):
            joint_sieve_mod_2k_3r(-1, 1)
        with self.assertRaises(ValueError):
            crt_combine(0, 1, 0, -1)
        with self.assertRaises(ValueError):
            joint_sieve_mod_2k_3r(6, 2, b_res=coalescence_sieve_mod_2k(5))
        with self.assertRaises(ValueError):
            joint_sieve_mod_2k_3r(6, 2, pre_res=preimage_sieve_mod_3r(1))

        summary = run_full_experiment(
            max_k=6,
            max_r_pre=3,
            max_joint_modulus=144,
            output_fig=None,
            print_summary=False,
        )
        self.assertGreater(len(summary["single_frontier"]), 0)
        self.assertGreater(len(summary["factored_frontier"]), 0)
        self.assertEqual(len(summary["pre_results"]), 4)


if __name__ == "__main__":
    unittest.main(verbosity=2)
