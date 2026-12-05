"""Unit tests for collatz_lab.cycles equation and log2(3) convergents."""

from __future__ import annotations

import itertools
import unittest
from decimal import Decimal
from fractions import Fraction

from collatz_lab.cycles import (
    continued_fraction_log2_3,
    convergents_log2_3,
    cycle_solution,
    cycle_window_bounds,
    in_cycle_window,
    one_cycle_solution,
    step_terras_rational,
    upper_convergents_log2_3,
    verify_rational_cycle,
)


class TestCycleEquation(unittest.TestCase):
    def test_known_integer_cycles(self) -> None:
        # Trivial positive cycle: 1 -> 2 -> 1
        r_pos = verify_rational_cycle([1, 0])
        self.assertEqual(r_pos.start, Fraction(1, 1))
        self.assertTrue(r_pos.is_integer and r_pos.is_positive and r_pos.closes_exact_cycle)

        # Negative cycle: -1 -> -1
        r_neg1 = verify_rational_cycle([1])
        self.assertEqual(r_neg1.start, Fraction(-1, 1))
        self.assertTrue(r_neg1.is_integer and not r_neg1.is_positive and r_neg1.closes_exact_cycle)

        # Negative cycle: -5 -> -7 -> -10 -> -5
        r_neg5 = verify_rational_cycle([1, 1, 0])
        self.assertEqual(r_neg5.start, Fraction(-5, 1))
        self.assertEqual(
            r_neg5.trajectory,
            (Fraction(-5), Fraction(-7), Fraction(-10), Fraction(-5)),
        )
        self.assertTrue(r_neg5.closes_exact_cycle)

        # Negative cycle: -17 (length 11, 7 odd steps, denominator -139)
        vec_17 = [1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0]
        r_neg17 = verify_rational_cycle(vec_17)
        self.assertEqual(r_neg17.start, Fraction(-17, 1))
        self.assertTrue(r_neg17.is_integer and r_neg17.closes_exact_cycle)

    def test_rational_cycle_one_fifth(self) -> None:
        report = verify_rational_cycle([1, 0, 0])
        self.assertEqual(report.start, Fraction(1, 5))
        self.assertEqual(
            report.trajectory,
            (Fraction(1, 5), Fraction(4, 5), Fraction(2, 5), Fraction(1, 5)),
        )
        self.assertFalse(report.is_integer)
        self.assertTrue(report.is_positive and report.closes_exact_cycle)

    def test_every_short_parity_vector_yields_valid_rational_cycle(self) -> None:
        for k in range(1, 6):
            for vec in itertools.product((0, 1), repeat=k):
                report = verify_rational_cycle(vec)
                self.assertTrue(report.closes_exact_cycle, f"Failed for vector {vec}")

    def test_one_cycle_steiner_formula(self) -> None:
        self.assertEqual(one_cycle_solution(3, 5), Fraction(19, 5))
        for k in range(1, 9):
            for m in range(1, k + 1):
                vec = [1] * m + [0] * (k - m)
                self.assertEqual(one_cycle_solution(m, k), cycle_solution(vec))

    def test_errors_on_invalid_inputs(self) -> None:
        with self.assertRaises(ValueError):
            cycle_solution([])
        with self.assertRaises(ValueError):
            step_terras_rational(Fraction(1, 2))
        with self.assertRaises(ValueError):
            one_cycle_solution(4, 3)


class TestConvergentsAndWindow(unittest.TestCase):
    def test_continued_fraction_matches_oeis_a028507(self) -> None:
        expected = [1, 1, 1, 2, 2, 3, 1, 5, 2, 23, 2, 2]
        self.assertEqual(continued_fraction_log2_3(12), expected)

    def test_convergent_sides_exact_integer_inequalities(self) -> None:
        convs = convergents_log2_3(9)
        for conv in convs:
            two_k = 1 << conv.k
            three_m = 3**conv.m
            if conv.side == "lower":
                self.assertLess(two_k, three_m)
            else:
                self.assertGreater(two_k, three_m)

    def test_upper_convergents(self) -> None:
        uppers = upper_convergents_log2_3(4)
        self.assertEqual([(c.k, c.m) for c in uppers], [(2, 1), (8, 5), (65, 41), (485, 306)])

    def test_exact_cycle_window(self) -> None:
        self.assertTrue(in_cycle_window(2, 1, n_min=1))    # trivial cycle at n=1
        self.assertFalse(in_cycle_window(2, 1, n_min=2))   # impossible for n_min >= 2
        self.assertFalse(in_cycle_window(3, 1, n_min=1))   # 1/5 < 1
        self.assertFalse(in_cycle_window(3, 2, n_min=1))   # negative cycle (-5)
        self.assertTrue(in_cycle_window(8, 5, n_min=3))
        self.assertFalse(in_cycle_window(8, 5, n_min=100))

    def test_barina_bound_window_width(self) -> None:
        lower, upper = cycle_window_bounds(1 << 71)
        width = upper - lower
        self.assertGreater(width, Decimal("2e-22"))
        self.assertLess(width, Decimal("2.1e-22"))


if __name__ == "__main__":
    unittest.main()
