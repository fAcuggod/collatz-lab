"""Total stopping-time scatter bands paired with modular sieve elimination curve."""

from __future__ import annotations

from pathlib import Path

from collatz_lab.core.maps import step_standard
from collatz_lab.parity.sieve import sieve_mod_2k
from collatz_lab.viz._style import (
    ACCENT_AMBER,
    ACCENT_CORAL,
    ACCENT_CYAN,
    ACCENT_EMERALD,
    BG_DARK,
    GRID_COLOR,
    TEXT_MUTED,
    TEXT_PRIMARY,
    create_figure,
    save_figure,
    style_axes,
)


def _compute_total_stopping_times(max_n: int) -> list[int]:
    """Memoized computation of standard total stopping times for 1..max_n."""
    cache: dict[int, int] = {1: 0}
    results: list[int] = []
    for n in range(1, max_n + 1):
        cur = n
        path: list[int] = []
        while cur not in cache:
            path.append(cur)
            cur = step_standard(cur)
        base = cache[cur]
        for offset, val in enumerate(reversed(path), start=1):
            cache[val] = base + offset
        results.append(cache[n])
    return results


def plot_stopping_times_and_sieve(
    max_n: int = 12_000,
    max_k: int = 16,
    output_path: str | Path = "assets/stopping_times_and_sieve.png",
    *,
    dpi: int = 180,
) -> Path:
    """Render total stopping-time filaments alongside the mod-2^k sieve curve."""
    if max_n < 30:
        raise ValueError(f"max_n should be at least 30, got {max_n}.")
    if max_k < 2:
        raise ValueError(f"max_k should be at least 2, got {max_k}.")

    ns = list(range(1, max_n + 1))
    times = _compute_total_stopping_times(max_n)

    ks = list(range(1, max_k + 1))
    eliminated_pct = [sieve_mod_2k(k).eliminated_fraction * 100.0 for k in ks]

    fig, _ = create_figure((12.4, 5.1), dpi=dpi)
    gs = fig.add_gridspec(1, 2, width_ratios=[1.45, 1.0], wspace=0.22)
    ax_scatter = fig.add_subplot(gs[0, 0])
    ax_sieve = fig.add_subplot(gs[0, 1])

    style_axes(ax_scatter)
    style_axes(ax_sieve)

    # Left panel: Total stopping time colored by density/value via viridis-like scatter.
    ax_scatter.scatter(
        ns,
        times,
        c=times,
        cmap="cool",
        s=1.4,
        alpha=0.58,
        edgecolors="none",
        rasterized=True,
    )
    ax_scatter.scatter(
        [27],
        [times[26]],
        color=ACCENT_AMBER,
        s=45,
        zorder=5,
        edgecolors=BG_DARK,
        linewidths=0.8,
        label=f"n = 27 ({times[26]} steps, peak 9,232)",
    )
    ax_scatter.set_title(
        f"Total Stopping Time C(n) for n = 1..{max_n:,}",
        color=TEXT_PRIMARY,
        fontsize=11,
        fontweight="bold",
        pad=10,
    )
    ax_scatter.set_xlabel("Starting integer n", color=TEXT_MUTED, fontsize=9.5)
    ax_scatter.set_ylabel("Steps to reach 1", color=TEXT_MUTED, fontsize=9.5)
    ax_scatter.grid(color=GRID_COLOR, linewidth=0.5, alpha=0.5)
    ax_scatter.legend(
        loc="upper right",
        frameon=True,
        facecolor=BG_DARK,
        edgecolor=GRID_COLOR,
        labelcolor=TEXT_PRIMARY,
        fontsize=8.2,
    )

    # Right panel: Modular sieve elimination percentage vs bit width k.
    ax_sieve.plot(ks, eliminated_pct, color=ACCENT_EMERALD, linewidth=2.2, marker="o", markersize=4.8)
    ax_sieve.fill_between(ks, eliminated_pct, 45.0, color=ACCENT_EMERALD, alpha=0.12)
    ax_sieve.axhline(100.0, color=ACCENT_CORAL, linestyle="--", linewidth=1.0, alpha=0.85, label="100% (unreachable: 2^k - 1 survives)")

    for key_k in (1, 2, 4, 8, max_k):
        if key_k <= max_k:
            val = eliminated_pct[key_k - 1]
            if key_k == 1:
                dx, dy = (12, -13)
            elif key_k == 2:
                dx, dy = (-4, 9)
            elif key_k == 8:
                dx, dy = (0, -15)
            elif key_k == max_k:
                dx, dy = (-16, -15)
            else:
                dx, dy = (-6, 9)
            ax_sieve.annotate(
                f"{val:.1f}%",
                xy=(key_k, val),
                xytext=(dx, dy),
                textcoords="offset points",
                color=ACCENT_CYAN if key_k != max_k else ACCENT_AMBER,
                fontsize=7.8,
                fontweight="bold",
                ha="center",
            )

    ax_sieve.set_title(
        f"Modular Sieve Elimination mod 2^k (k = 1..{max_k})",
        color=TEXT_PRIMARY,
        fontsize=11,
        fontweight="bold",
        pad=10,
    )
    ax_sieve.set_xlabel("Suffix bit width k (modulus 2^k)", color=TEXT_MUTED, fontsize=9.5)
    ax_sieve.set_ylabel("Residue classes eliminated (%)", color=TEXT_MUTED, fontsize=9.5)
    ax_sieve.set_xticks(range(1, max_k + 1, 2 if max_k > 10 else 1))
    ax_sieve.set_ylim(45, 104)
    ax_sieve.grid(color=GRID_COLOR, linewidth=0.5, alpha=0.5)
    ax_sieve.legend(
        loc="lower right",
        frameon=True,
        facecolor=BG_DARK,
        edgecolor=GRID_COLOR,
        labelcolor=TEXT_PRIMARY,
        fontsize=7.8,
    )

    fig.suptitle(
        "Hidden Structure in Stopping Times & Modular Residue Sieving",
        color=TEXT_PRIMARY,
        fontsize=13,
        fontweight="bold",
        y=0.99,
    )
    return save_figure(fig, output_path)
