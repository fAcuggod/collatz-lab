"""Reproduce foundational pen-and-paper Collatz derivations using collatz_lab.

Run from the repository root:
    PYTHONPATH=src python3 experiments/01_verify_notes.py
"""

from __future__ import annotations

from collatz_lab.binary import (
    classify_ending,
    is_single_step_extinguisher,
    predicted_climb_length,
    syracuse_bit_trace,
    to_binary,
)
from collatz_lab.core import analyze_orbit, step_syracuse
from collatz_lab.cycles import (
    cycle_solution,
    cycle_window_bounds,
    one_cycle_solution,
    upper_convergents_log2_3,
    verify_rational_cycle,
)
from collatz_lab.parity import (
    affine_form,
    residue_for_parity_vector,
    sieve_mod_2k,
)
from collatz_lab.tree import is_dead_leaf, syracuse_children


def main() -> None:
    print("=== 1. Binary Anatomy & Trailing-Ones Fuse (m = 31) ===")
    print(f"19 in binary: {to_binary(19)} -> class = {classify_ending(19)}")
    print(f"31 in binary: {to_binary(31)} -> predicted climbs = {predicted_climb_length(31)}")
    for snap in syracuse_bit_trace(31)[:5]:
        print(
            f"  step {snap.step}: {snap.value:>3} = {snap.binary:>8}  "
            f"(trailing 1s = {snap.trailing_ones}, class = {snap.ending_class})"
        )

    print("\n=== 2. Single-Step Extinguishers (4m + 1 Rule) ===")
    ext = [1, *syracuse_children(1, 5)]
    for val in ext:
        print(
            f"  {val:>4} = {to_binary(val):>11}  -> S(m) = {step_syracuse(val)}, "
            f"extinguisher = {is_single_step_extinguisher(val)}"
        )

    print("\n=== 3. Parity Vectors & Iterated Affine Form ===")
    vec = [1, 1, 0]
    form = affine_form(vec)
    res = residue_for_parity_vector(vec)
    print(f"v = {vec}: T^(3)(n) = ({form.multiplier}n + {form.constant}) / {form.denominator}")
    print(f"Unique residue mod {form.denominator}: r = {res} -> T^(3)({res}) = {form.evaluate_int(res)}")

    print("\n=== 4. Exact Rational & Integer Cycles ===")
    for label, cvec in [
        ("Trivial (+)", [1, 0]),
        ("Negative -1", [1]),
        ("Negative -5", [1, 1, 0]),
        ("Negative -17", [1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0]),
        ("Rational 1/5", [1, 0, 0]),
    ]:
        rep = verify_rational_cycle(cvec)
        print(
            f"  {label:<13}: n = {str(rep.start):<4}  "
            f"integer={str(rep.is_integer):<5}  closes={rep.closes_exact_cycle}"
        )
    print(f"  Steiner 1-cycle (m=3, k=5): n = {one_cycle_solution(3, 5)} (not an integer)")
    print(f"  Check cycle_solution([1,0,1,0,1]) = {cycle_solution([1, 0, 1, 0, 1])}")

    print("\n=== 5. Upper Convergents of log2(3) & Barina's 2^71 Window ===")
    uppers = [(c.k, c.m) for c in upper_convergents_log2_3(5)]
    print(f"  First 5 upper convergents (k, m): {uppers}")
    lo, hi = cycle_window_bounds(1 << 71)
    print(f"  Window width at n_min = 2^71: {hi - lo:.3e}")

    print("\n=== 6. Inverse Syracuse Tree & Dead Leaves (Multiples of 3) ===")
    print(f"  First 4 Syracuse predecessors of y = 11: {syracuse_children(11, 4)}")
    print(f"  Predecessors of y = 15 (dead leaf={is_dead_leaf(15)}): {syracuse_children(15, 4)}")
    s27 = analyze_orbit(27, map_kind="standard")
    div3_after_start = sum(1 for x in s27.trajectory[1:] if x % 3 == 0)
    print(f"  Orbit of 27: {s27.total_steps} steps, peak = {s27.peak}, multiples of 3 after start = {div3_after_start}")

    print("\n=== 7. Modular Sieve Elimination Rates mod 2^k ===")
    for k in (1, 2, 4, 8, 12, 16):
        sieve = sieve_mod_2k(k)
        print(
            f"  k = {k:>2} (mod {sieve.modulus:>5}): "
            f"{len(sieve.surviving_residues):>4} survive | "
            f"{sieve.eliminated_fraction * 100:6.2f}% eliminated | "
            f"threshold = {sieve.threshold}"
        )


if __name__ == "__main__":
    main()
