"""Unit tests for collatz_lab.core maps and orbit metrics."""

from __future__ import annotations

import unittest

from collatz_lab.core import (
    analyze_orbit,
    orbit,
    step_standard,
    step_syracuse,
    step_terras,
    stopping_time,
    syracuse_transition,
    total_stopping_time,
    v2,
)


class TestMaps(unittest.TestCase):
    def test_v2_positive_and_negative(self) -> None:
        self.assertEqual(v2(1), 0)
        self.assertEqual(v2(2), 1)
        self.assertEqual(v2(12), 2)
        self.assertEqual(v2(16), 4)
        self.assertEqual(v2(1024), 10)
        self.assertEqual(v2(-24), 3)
        self.assertEqual(v2(-1), 0)
        self.assertEqual(v2(1 << 100), 100)

    def test_v2_zero_raises(self) -> None:
        with self.assertRaises(ValueError):
            v2(0)

    def test_step_standard(self) -> None:
        self.assertEqual(step_standard(6), 3)
        self.assertEqual(step_standard(7), 22)
        self.assertEqual(step_standard(1), 4)
        self.assertEqual(step_standard(-5), -14)

    def test_step_terras(self) -> None:
        self.assertEqual(step_terras(7), 11)
        self.assertEqual(step_terras(26), 13)
        self.assertEqual(step_terras(-5), -7)
        self.assertEqual(step_terras(-7), -10)
        self.assertEqual(step_terras(-10), -5)

    def test_step_syracuse_and_transition(self) -> None:
        t7 = syracuse_transition(7)
        self.assertEqual((t7.value, t7.next_value, t7.valuation), (7, 11, 1))
        self.assertEqual(step_syracuse(17), 13)
        self.assertEqual(step_syracuse(13), 5)
        self.assertEqual(step_syracuse(5), 1)
        self.assertEqual(step_syracuse(341), 1)

    def test_step_syracuse_rejects_even(self) -> None:
        with self.assertRaises(ValueError):
            step_syracuse(10)

    def test_sibling_identity_4m_plus_1(self) -> None:
        for m in range(1, 200, 2):
            self.assertEqual(step_syracuse(4 * m + 1), step_syracuse(m))


class TestOrbits(unittest.TestCase):
    def test_orbit_7_syracuse(self) -> None:
        self.assertEqual(orbit(7, map_kind="syracuse"), [7, 11, 17, 13, 5, 1])

    def test_orbit_27_classic_metrics_and_no_return_to_multiples_of_3(self) -> None:
        summary = analyze_orbit(27, map_kind="standard")
        self.assertEqual(summary.total_steps, 111)
        self.assertEqual(summary.peak, 9232)
        self.assertTrue(summary.terminated_at_cycle)
        self.assertEqual(summary.cycle_entry, 1)
        # Theorem: starting from an odd multiple of 3, no subsequent term is divisible by 3.
        self.assertEqual(summary.trajectory[0] % 3, 0)
        for value in summary.trajectory[1:]:
            self.assertNotEqual(value % 3, 0)

    def test_negative_cycles_detected(self) -> None:
        s1 = analyze_orbit(-1, map_kind="terras")
        self.assertEqual(s1.trajectory, (-1, -1))
        self.assertEqual(s1.cycle_entry, -1)

        s5 = analyze_orbit(-5, map_kind="terras")
        self.assertEqual(s5.trajectory, (-5, -7, -10, -5))
        self.assertEqual(s5.total_steps, 3)
        self.assertEqual(s5.cycle_entry, -5)

        s17 = analyze_orbit(-17, map_kind="terras")
        self.assertEqual(s17.total_steps, 11)
        self.assertEqual(s17.cycle_entry, -17)

    def test_stopping_time_and_total_stopping_time(self) -> None:
        # Every n == 1 (mod 4) > 1 drops below n in 2 Terras steps.
        for n in (5, 9, 13, 17, 21, 101):
            self.assertEqual(stopping_time(n, map_kind="terras"), 2)

        self.assertEqual(stopping_time(7, map_kind="syracuse"), 4)
        self.assertIsNone(stopping_time(1, map_kind="terras"))
        self.assertEqual(total_stopping_time(27, map_kind="standard"), 111)

    def test_arbitrary_precision_beyond_int64(self) -> None:
        huge = (1 << 100) + 1  # == 1 (mod 4), drops in 2 Terras steps
        self.assertEqual(stopping_time(huge, map_kind="terras"), 2)
        nxt = step_terras(step_terras(huge))
        self.assertEqual(nxt, (3 * huge + 1) // 4)
        self.assertLess(nxt, huge)


if __name__ == "__main__":
    unittest.main()
