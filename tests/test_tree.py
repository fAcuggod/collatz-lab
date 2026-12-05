"""Unit tests for collatz_lab.tree inverse trees and optional viz smoke checks."""

from __future__ import annotations

import importlib.util
import tempfile
import unittest
from pathlib import Path

from collatz_lab.core import step_standard, step_syracuse
from collatz_lab.tree import (
    build_inverse_standard_tree,
    first_syracuse_child,
    is_dead_leaf,
    iter_syracuse_children,
    standard_predecessors,
    syracuse_children,
)

HAS_MATPLOTLIB = importlib.util.find_spec("matplotlib") is not None


class TestInverseTree(unittest.TestCase):
    def test_is_dead_leaf(self) -> None:
        for val in (0, 3, 6, 9, 15, 27, 99):
            self.assertTrue(is_dead_leaf(val))
        for val in (1, 2, 5, 7, 11, 13, 29):
            self.assertFalse(is_dead_leaf(val))

    def test_standard_predecessors(self) -> None:
        self.assertEqual(standard_predecessors(1), (2,))
        self.assertEqual(standard_predecessors(4), (8,))
        self.assertEqual(standard_predecessors(4, exclude_trivial_loop=False), (8, 1))
        self.assertEqual(standard_predecessors(10), (20, 3))
        self.assertEqual(standard_predecessors(16), (32, 5))
        # Multiples of 3 never produce an odd predecessor.
        for mult3 in (3, 6, 12, 18, 24, 27):
            self.assertEqual(standard_predecessors(mult3), (2 * mult3,))

    def test_syracuse_children_known_families(self) -> None:
        # y == 1 (mod 3): even v
        self.assertEqual(syracuse_children(1, 5), [5, 21, 85, 341, 1365])
        self.assertEqual(syracuse_children(1, 3, exclude_self_loop=False), [1, 5, 21])
        self.assertEqual(syracuse_children(7, 3), [9, 37, 149])

        # y == 2 (mod 3): odd v
        self.assertEqual(syracuse_children(5, 4), [3, 13, 53, 213])
        self.assertEqual(syracuse_children(11, 3), [7, 29, 117])

        # y == 0 (mod 3): dead leaves
        self.assertIsNone(first_syracuse_child(15))
        self.assertEqual(syracuse_children(15, 5), [])
        self.assertEqual(list(iter_syracuse_children(27)), [])

    def test_every_generated_child_maps_back_to_parent(self) -> None:
        for y in range(1, 60, 2):
            children = syracuse_children(y, 6)
            if y % 3 == 0:
                self.assertEqual(children, [])
            else:
                self.assertEqual(len(children), 6)
                for m in children:
                    self.assertEqual(m & 1, 1)
                    self.assertEqual(step_syracuse(m), y)
                # Verify consecutive siblings satisfy m_{i+1} == 4 * m_i + 1.
                for a, b in zip(children, children[1:]):
                    self.assertEqual(b, 4 * a + 1)

    def test_build_inverse_standard_tree_integrity(self) -> None:
        adj = build_inverse_standard_tree(max_depth=10, root=1)
        self.assertIn(1, adj)
        self.assertEqual(adj[16], (32, 5))
        self.assertEqual(adj[10], (20, 3))

        for parent, children in adj.items():
            for child in children:
                self.assertEqual(step_standard(child), parent)
            if is_dead_leaf(parent) and children:
                self.assertEqual(children, (2 * parent,))

    def test_invalid_inputs_raise(self) -> None:
        with self.assertRaises(ValueError):
            first_syracuse_child(10)
        with self.assertRaises(ValueError):
            syracuse_children(11, -1)
        with self.assertRaises(ValueError):
            standard_predecessors(0)
        with self.assertRaises(ValueError):
            build_inverse_standard_tree(-1)


@unittest.skipUnless(HAS_MATPLOTLIB, "matplotlib not installed")
class TestVizSmoke(unittest.TestCase):
    def test_visualizers_write_nonempty_pngs(self) -> None:
        from collatz_lab.viz import (
            plot_bit_evolution,
            plot_collatz_seaweed,
            plot_stopping_times_and_sieve,
        )

        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = Path(tmpdir)
            files = [
                plot_bit_evolution(27, tmp / "bits.png", dpi=72),
                plot_collatz_seaweed(max_n=120, output_path=tmp / "seaweed.png", dpi=72),
                plot_stopping_times_and_sieve(
                    max_n=200, max_k=6, output_path=tmp / "stopping.png", dpi=72
                ),
            ]
            for file_path in files:
                self.assertTrue(file_path.exists())
                self.assertGreater(file_path.stat().st_size, 1_000)


if __name__ == "__main__":
    unittest.main()
