"""Unit tests for collatz_lab.binary bit-level anatomy."""

from __future__ import annotations

import unittest

from collatz_lab.binary import (
    classify_ending,
    is_single_step_extinguisher,
    predicted_climb_length,
    syracuse_bit_trace,
    to_binary,
    trailing_ones,
    trailing_zeros,
)


class TestBinaryPrimitives(unittest.TestCase):
    def test_to_binary(self) -> None:
        self.assertEqual(to_binary(5), "101")
        self.assertEqual(to_binary(19), "10011")
        self.assertEqual(to_binary(31), "11111")
        self.assertEqual(to_binary(0), "0")

    def test_trailing_ones_and_zeros(self) -> None:
        self.assertEqual(trailing_ones(0), 0)
        self.assertEqual(trailing_ones(10), 0)
        self.assertEqual(trailing_ones(17), 1)
        self.assertEqual(trailing_ones(27), 2)
        self.assertEqual(trailing_ones(7), 3)
        self.assertEqual(trailing_ones(31), 5)
        self.assertEqual(trailing_zeros(16), 4)

        with self.assertRaises(ValueError):
            trailing_ones(-1)

    def test_classify_ending(self) -> None:
        self.assertEqual(classify_ending(14), "even")
        self.assertEqual(classify_ending(19), "climb")       # 10011
        self.assertEqual(classify_ending(31), "climb")       # 11111
        self.assertEqual(classify_ending(9), "drop_4")       # 1001
        self.assertEqual(classify_ending(161), "drop_4")     # 10100001
        self.assertEqual(classify_ending(5), "collapse_8_plus")   # 101
        self.assertEqual(classify_ending(13), "collapse_8_plus")  # 1101
        self.assertEqual(classify_ending(21), "collapse_8_plus")  # 10101

    def test_fuse_law_on_31(self) -> None:
        # m = 31 (11111, k = 5) must climb exactly 4 times: 31 -> 47 -> 71 -> 107 -> 161.
        self.assertEqual(predicted_climb_length(31), 4)
        trace = syracuse_bit_trace(31)
        first_five_values = [snap.value for snap in trace[:5]]
        self.assertEqual(first_five_values, [31, 47, 71, 107, 161])
        self.assertEqual([snap.trailing_ones for snap in trace[:5]], [5, 4, 3, 2, 1])
        self.assertEqual(trace[4].binary, "10100001")
        self.assertTrue(trace[4].binary.endswith("01"))
        self.assertEqual(trace[4].ending_class, "drop_4")

    def test_27_discovers_31_after_drop(self) -> None:
        trace = syracuse_bit_trace(27)
        self.assertEqual([snap.value for snap in trace[:3]], [27, 41, 31])
        self.assertEqual(trace[2].binary, "11111")
        self.assertEqual(trace[2].trailing_ones, 5)

    def test_single_step_extinguishers(self) -> None:
        extinguishers = [1, 5, 21, 85, 341, 1365]
        for value in extinguishers:
            self.assertTrue(is_single_step_extinguisher(value))

        for non_ext in (0, 2, 3, 7, 19, 27, 31):
            self.assertFalse(is_single_step_extinguisher(non_ext))


if __name__ == "__main__":
    unittest.main()
