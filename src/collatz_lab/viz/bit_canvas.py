"""Bit-level Syracuse trajectory heatmap highlighting trailing-ones fuses and carries."""

from __future__ import annotations

import math
from pathlib import Path

from collatz_lab.binary import syracuse_bit_trace
from collatz_lab.viz._style import (
    ACCENT_AMBER,
    ACCENT_CYAN,
    ACCENT_EMERALD,
    ACCENT_SLATE,
    BG_DARK,
    GRID_COLOR,
    TEXT_MUTED,
    TEXT_PRIMARY,
    create_figure,
    save_figure,
    style_axes,
)


def plot_bit_evolution(
    m: int,
    output_path: str | Path,
    *,
    max_steps: int = 500,
    dpi: int = 180,
) -> Path:
    """Render a two-panel binary evolution diagram for an odd integer under Syracuse.

    Left panel: right-aligned binary expansion at every odd step, highlighting
    trailing '1' fuses (amber when climbing, emerald on drop/collapse steps),
    interior '1' bits (cyan), and interior '0' bits (slate).
    Right panel: 2-adic valuation v2(3m + 1) per step vs. the balance threshold
    log2(3) ~= 1.585 and the orbit's empirical mean.
    """
    import numpy as np
    from matplotlib.colors import ListedColormap
    from matplotlib.patches import Patch

    trace = syracuse_bit_trace(m, max_steps=max_steps)
    n_steps = len(trace)
    max_bits = max(snap.bit_length for snap in trace)

    # Cell codes: 0 = outside bit length, 1 = interior '0', 2 = interior '1',
    # 3 = climbing trailing-ones fuse, 4 = drop/collapse single trailing '1'.
    grid = np.zeros((n_steps, max_bits), dtype=np.int8)
    for row, snap in enumerate(trace):
        bits = snap.binary
        width = len(bits)
        offset = max_bits - width
        fuse = snap.trailing_ones
        for col_in_num, ch in enumerate(bits):
            col = offset + col_in_num
            dist_from_right = width - 1 - col_in_num
            if ch == "0":
                grid[row, col] = 1
            elif dist_from_right < fuse:
                grid[row, col] = 3 if snap.ending_class == "climb" else 4
            else:
                grid[row, col] = 2

    cmap = ListedColormap([BG_DARK, ACCENT_SLATE, ACCENT_CYAN, ACCENT_AMBER, ACCENT_EMERALD])

    fig_height = max(5.8, min(11.0, n_steps * 0.17 + 1.8))
    fig, _ = create_figure((11.5, fig_height), dpi=dpi)
    gs = fig.add_gridspec(1, 2, width_ratios=[2.3, 1.0], wspace=0.14)
    ax_bits = fig.add_subplot(gs[0, 0])
    ax_v2 = fig.add_subplot(gs[0, 1], sharey=ax_bits)

    style_axes(ax_bits)
    style_axes(ax_v2)

    ax_bits.imshow(grid, cmap=cmap, vmin=0, vmax=4, aspect="auto", interpolation="nearest")
    ax_bits.set_title(
        f"Binary Bit Evolution (LSB Right-Aligned)",
        color=TEXT_PRIMARY,
        fontsize=11,
        fontweight="bold",
        pad=10,
    )
    ax_bits.set_xlabel("Bit position (powers of 2)", color=TEXT_MUTED, fontsize=9.5)
    ax_bits.set_ylabel("Syracuse step index", color=TEXT_MUTED, fontsize=9.5)

    # Label x-axis by bit exponent (0 on the right, max_bits - 1 on the left).
    tick_step = max(1, max_bits // 7)
    bit_exponents = list(range(0, max_bits, tick_step))
    ax_bits.set_xticks([max_bits - 1 - exp for exp in bit_exponents])
    ax_bits.set_xticklabels([f"2^{exp}" for exp in bit_exponents])

    # Mark peak odd value cleanly.
    peak_snap = max(trace, key=lambda s: s.value)
    ax_bits.axhline(peak_snap.step, color="#fb7185", linestyle="--", linewidth=0.9, alpha=0.8)
    ax_bits.text(
        0.02,
        peak_snap.step - 0.7 if peak_snap.step > 2 else peak_snap.step + 1.2,
        f"peak odd = {peak_snap.value:,} (step {peak_snap.step})",
        transform=ax_bits.get_yaxis_transform(),
        color="#fb7185",
        fontsize=8,
        fontweight="bold",
        va="bottom" if peak_snap.step > 2 else "top",
        bbox={"boxstyle": "round,pad=0.22", "facecolor": BG_DARK, "edgecolor": "#fb7185", "alpha": 0.9, "linewidth": 0.7},
    )

    # Annotate key fuse discovery for m = 27 if present in early steps.
    if m == 27 and n_steps > 2 and trace[2].value == 31:
        ax_bits.text(
            0.02,
            2,
            "27 -> 41 -> 31 (11111 fuse)",
            transform=ax_bits.get_yaxis_transform(),
            color=ACCENT_AMBER,
            fontsize=8,
            va="center",
        )

    legend_handles = [
        Patch(facecolor=ACCENT_AMBER, label="Trailing 1s fuse (climb, v2 = 1)"),
        Patch(facecolor=ACCENT_EMERALD, label="Terminal 1 (...01 drop, v2 >= 2)"),
        Patch(facecolor=ACCENT_CYAN, label="Interior 1 bit"),
        Patch(facecolor=ACCENT_SLATE, label="Interior 0 bit"),
    ]
    ax_bits.legend(
        handles=legend_handles,
        loc="lower left",
        frameon=True,
        facecolor=BG_DARK,
        edgecolor=GRID_COLOR,
        labelcolor=TEXT_PRIMARY,
        fontsize=7.8,
    )

    # Right panel: v2(3m + 1) bar chart (exclude final row m=1 when computing mean if >1 steps).
    y_rows = np.arange(n_steps)
    v2_vals = [snap.v2_next for snap in trace]
    bar_colors = [
        ACCENT_AMBER if v == 1 else (ACCENT_CYAN if v == 2 else ACCENT_EMERALD)
        for v in v2_vals
    ]
    ax_v2.barh(y_rows, v2_vals, color=bar_colors, height=0.78, alpha=0.9)

    log2_3 = math.log2(3)
    ax_v2.axvline(log2_3, color="#fb7185", linestyle="--", linewidth=1.2, label=f"log2(3) ~= {log2_3:.3f}")
    active_v2 = v2_vals[:-1] if n_steps > 1 and trace[-1].value == 1 else v2_vals
    mean_v2 = sum(active_v2) / len(active_v2)
    ax_v2.axvline(mean_v2, color=TEXT_PRIMARY, linestyle=":", linewidth=1.2, label=f"mean v2 = {mean_v2:.2f}")

    ax_v2.set_title("2-Adic Valuation v2(3m + 1)", color=TEXT_PRIMARY, fontsize=11, fontweight="bold", pad=10)
    ax_v2.set_xlabel("Trailing zeros stripped", color=TEXT_MUTED, fontsize=9.5)
    ax_v2.set_xlim(0, max(v2_vals) + 1)
    ax_v2.grid(axis="x", color=GRID_COLOR, linestyle="-", linewidth=0.5, alpha=0.6)
    ax_v2.tick_params(labelleft=False)
    ax_v2.legend(
        loc="upper right",
        frameon=True,
        facecolor=BG_DARK,
        edgecolor=GRID_COLOR,
        labelcolor=TEXT_PRIMARY,
        fontsize=7.8,
    )

    fig.suptitle(
        f"Syracuse Bit-Level Anatomy for m = {m:,}  ({n_steps - 1} odd transitions to 1)",
        color=TEXT_PRIMARY,
        fontsize=13.5,
        fontweight="bold",
        y=0.97,
    )
    return save_figure(fig, output_path)
