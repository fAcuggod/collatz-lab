"""Inverse Collatz and Syracuse tree exploration utilities."""

from collatz_lab.tree.inverse import (
    build_inverse_standard_tree,
    first_syracuse_child,
    is_dead_leaf,
    iter_syracuse_children,
    standard_predecessors,
    syracuse_children,
)

__all__ = [
    "build_inverse_standard_tree",
    "first_syracuse_child",
    "is_dead_leaf",
    "iter_syracuse_children",
    "standard_predecessors",
    "syracuse_children",
]
