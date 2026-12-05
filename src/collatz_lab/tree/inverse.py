"""Inverse Collatz and Syracuse trees, sibling generators, and dead-leaf multiples of 3."""

from __future__ import annotations

from collections import deque
from collections.abc import Iterator
from itertools import islice


def is_dead_leaf(n: int) -> bool:
    """Return True if n is a multiple of 3 (unreachable via 3m + 1).

    In the inverse Syracuse tree, multiples of 3 have zero odd predecessors.
    In the inverse standard Collatz tree, they can only extend via even doubling
    (n -> 2n -> 4n -> ...) and never branch toward another odd integer.
    """
    return n % 3 == 0


def standard_predecessors(
    x: int,
    *,
    exclude_trivial_loop: bool = True,
) -> tuple[int, ...]:
    """Return the immediate predecessors of a positive integer x under C(n).

    - Even parent ``2x`` always exists.
    - Odd parent ``(x - 1) // 3`` exists if and only if ``x == 4 (mod 6)``.
      When ``exclude_trivial_loop`` is True, the back-edge ``4 -> 1`` is omitted.
    """
    if x < 1:
        raise ValueError(f"Expected a positive integer x, got {x}.")

    parents: list[int] = [2 * x]
    if x % 6 == 4:
        if not (exclude_trivial_loop and x == 4):
            parents.append((x - 1) // 3)
    return tuple(parents)


def first_syracuse_child(
    y: int,
    *,
    exclude_self_loop: bool = True,
) -> int | None:
    """Return the smallest positive odd m such that S(m) = y, or None if 3 | y.

    Predecessors satisfy m = (2^v * y - 1) / 3:
    - If y == 0 (mod 3): no odd predecessor exists (dead leaf).
    - If y == 1 (mod 3): v must be even (smallest v = 2, or v = 4 when y = 1
      and ``exclude_self_loop`` is True).
    - If y == 2 (mod 3): v must be odd (smallest v = 1).
    """
    if y < 1 or (y & 1 == 0):
        raise ValueError(f"Expected a positive odd integer y, got {y}.")

    rem = y % 3
    if rem == 0:
        return None
    if rem == 1:
        if exclude_self_loop and y == 1:
            return 5  # (2^4 * 1 - 1) // 3
        return (4 * y - 1) // 3
    return (2 * y - 1) // 3


def iter_syracuse_children(
    y: int,
    *,
    exclude_self_loop: bool = True,
) -> Iterator[int]:
    """Lazily yield all positive odd integers m satisfying S(m) = y in ascending order.

    Starts from ``first_syracuse_child(y)`` and applies the exact sibling rule
    ``m -> 4m + 1`` (appending binary bits ``01``), which increments v2 by 2 each step.
    """
    current = first_syracuse_child(y, exclude_self_loop=exclude_self_loop)
    if current is None:
        return
    while True:
        yield current
        current = 4 * current + 1


def syracuse_children(
    y: int,
    count: int,
    *,
    exclude_self_loop: bool = True,
) -> list[int]:
    """Return the first ``count`` positive odd predecessors of y under Syracuse."""
    if count < 0:
        raise ValueError(f"count must be non-negative, got {count}.")
    return list(islice(iter_syracuse_children(y, exclude_self_loop=exclude_self_loop), count))


def build_inverse_standard_tree(
    max_depth: int,
    *,
    root: int = 1,
) -> dict[int, tuple[int, ...]]:
    """Build the inverse standard Collatz tree up to ``max_depth`` via breadth-first search.

    Returns an adjacency mapping ``node -> tuple_of_inverse_children`` where every
    child satisfies ``step_standard(child) == node``. Nodes at ``max_depth`` map
    to an empty tuple.
    """
    if max_depth < 0:
        raise ValueError(f"max_depth must be non-negative, got {max_depth}.")
    if root < 1:
        raise ValueError(f"root must be a positive integer, got {root}.")

    adjacency: dict[int, tuple[int, ...]] = {}
    visited: set[int] = {root}
    queue: deque[tuple[int, int]] = deque([(root, 0)])

    while queue:
        node, depth = queue.popleft()
        if depth == max_depth:
            adjacency[node] = ()
            continue

        children: list[int] = []
        for pred in standard_predecessors(node, exclude_trivial_loop=True):
            if pred not in visited:
                visited.add(pred)
                children.append(pred)
                queue.append((pred, depth + 1))
        adjacency[node] = tuple(children)

    return adjacency
