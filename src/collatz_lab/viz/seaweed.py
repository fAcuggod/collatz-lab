"""Organic inverse-tree ('Collatz Seaweed') visualization using reversed trajectories."""

from __future__ import annotations

import math
from pathlib import Path

from collatz_lab.core.maps import step_standard
from collatz_lab.viz._style import (
    BG_DARK,
    TEXT_MUTED,
    TEXT_PRIMARY,
    create_figure,
    save_figure,
)


def plot_collatz_seaweed(
    max_n: int = 2_500,
    output_path: str | Path = "assets/collatz_seaweed.png",
    *,
    even_angle_deg: float = 8.2,
    odd_angle_deg: float = -16.8,
    dpi: int = 200,
) -> Path:
    """Render the iconic 'Collatz Seaweed' visualization for integers 2..max_n.

    Each integer's standard trajectory is reversed so it grows outward from the
    root ``1``: stepping to an even node turns left by ``even_angle_deg``, while
    stepping to an odd node turns right by ``odd_angle_deg``. Shared trunks glow
    brightly via additive-feeling translucent layering.
    """
    import numpy as np
    from matplotlib.collections import LineCollection
    from matplotlib.colors import LinearSegmentedColormap

    if max_n < 2:
        raise ValueError(f"max_n must be at least 2, got {max_n}.")

    even_rad = math.radians(even_angle_deg)
    odd_rad = math.radians(odd_angle_deg)

    # Memoize node positions (x, y, heading_angle, depth) rooted at 1.
    coords: dict[int, tuple[float, float, float, int]] = {
        1: (0.0, 0.0, math.pi / 2.0, 0)
    }
    edge_counts: dict[tuple[int, int], int] = {}

    for start in range(2, max_n + 1):
        if start in coords:
            continue
        chain: list[int] = []
        cur = start
        while cur not in coords:
            chain.append(cur)
            cur = step_standard(cur)

        # Walk back from the known ancestor `cur` toward `start`.
        parent = cur
        px, py, p_angle, p_depth = coords[parent]
        for child in reversed(chain):
            turn = even_rad if (child & 1 == 0) else odd_rad
            angle = p_angle + turn
            step_len = 1.0
            cx = px + step_len * math.cos(angle)
            cy = py + step_len * math.sin(angle)
            c_depth = p_depth + 1
            coords[child] = (cx, cy, angle, c_depth)
            edge_counts[(parent, child)] = edge_counts.get((parent, child), 0) + 1
            parent, px, py, p_angle, p_depth = child, cx, cy, angle, c_depth

    # Build segments + depth/traffic counts for fast LineCollection rendering.
    segments: list[tuple[tuple[float, float], tuple[float, float]]] = []
    depths: list[int] = []
    max_depth = max(info[3] for info in coords.values()) or 1

    # Also tally descendant weight so main highways appear slightly thicker and brighter.
    in_paths: dict[tuple[int, int], int] = {}
    for start in range(2, max_n + 1):
        cur = start
        while cur != 1:
            nxt = step_standard(cur)
            edge = (nxt, cur)
            in_paths[edge] = in_paths.get(edge, 0) + 1
            cur = nxt

    max_log_weight = math.log1p(max(in_paths.values()))
    widths: list[float] = []
    colors_t: list[float] = []

    # Sort light branches first so glowing trunks paint cleanly on top.
    ordered_edges = sorted(in_paths.items(), key=lambda item: item[1])
    for (parent, child), weight in ordered_edges:
        px, py, _, _ = coords[parent]
        cx, cy, _, c_depth = coords[child]
        segments.append(((px, py), (cx, cy)))
        depths.append(c_depth)
        norm_w = math.log1p(weight) / max_log_weight
        widths.append(0.32 + 1.45 * (norm_w**1.6))
        colors_t.append(0.15 + 0.85 * (1.0 - c_depth / max_depth) * 0.5 + 0.5 * norm_w)

    cmap = LinearSegmentedColormap.from_list(
        "collatz_coral",
        ["#0f4c5c", "#0ea5e9", "#34d399", "#fbbf24", "#fef3c7"],
    )
    t_arr = np.clip(np.array(colors_t), 0.0, 1.0)
    rgba = cmap(t_arr)
    rgba[:, 3] = np.clip(0.22 + 0.65 * (t_arr**1.8), 0.20, 0.90)

    fig, _ = create_figure((10.5, 7.2), dpi=dpi)
    ax = fig.add_subplot(111, facecolor=BG_DARK)
    lc = LineCollection(segments, colors=rgba, linewidths=widths, capstyle="round")
    ax.add_collection(lc)

    # Highlight the root node 1.
    ax.scatter([0.0], [0.0], color="#fef08a", s=36, zorder=5, edgecolors="#f59e0b", linewidths=1.0)

    xs = [info[0] for info in coords.values()]
    ys = [info[1] for info in coords.values()]
    pad_x = (max(xs) - min(xs)) * 0.06
    pad_y = (max(ys) - min(ys)) * 0.07
    ax.set_xlim(min(xs) - pad_x, max(xs) + pad_x)
    ax.set_ylim(min(ys) - pad_y, max(ys) + pad_y)
    ax.set_aspect("equal", adjustable="box")
    ax.axis("off")

    ax.set_title(
        f"Inverse Collatz Tree ('Collatz Seaweed') — Reversed Orbits for n = 1..{max_n:,}",
        color=TEXT_PRIMARY,
        fontsize=12.5,
        fontweight="bold",
        pad=12,
    )
    fig.text(
        0.5,
        0.04,
        f"Rooted at 1 (gold dot)  •  Even step (2x): {even_angle_deg:+.1f}°  •  "
        f"Odd step ((x-1)/3): {odd_angle_deg:+.1f}°  •  {len(coords):,} unique nodes",
        ha="center",
        color=TEXT_MUTED,
        fontsize=8.8,
    )
    return save_figure(fig, output_path)
