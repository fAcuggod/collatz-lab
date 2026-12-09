"""Generate dark-mode 3-panel visualization for H002 scaled Rust results."""

from __future__ import annotations

import json
import math
from pathlib import Path
import sys

_THIS_DIR = Path(__file__).resolve().parent
_REPO_ROOT = _THIS_DIR.parents[1]
_SRC_DIR = _REPO_ROOT / "src"
if str(_SRC_DIR) not in sys.path:
    sys.path.insert(0, str(_SRC_DIR))

from collatz_lab.viz._style import (
    ACCENT_AMBER,
    ACCENT_CORAL,
    ACCENT_CYAN,
    ACCENT_EMERALD,
    BG_DARK,
    GRID_COLOR,
    PANEL_DARK,
    TEXT_MUTED,
    TEXT_PRIMARY,
    create_figure,
    save_figure,
    style_axes,
)

DEFAULT_JSON = _THIS_DIR / "native_results.json"
DEFAULT_OUT = _THIS_DIR / "figures" / "h002_rust_scaling.png"


def plot_h002_rust_scaling(
    json_path: Path = DEFAULT_JSON,
    out_path: Path = DEFAULT_OUT,
) -> Path:
    data = json.loads(json_path.read_text(encoding="utf-8"))
    singles = data["single_primes"]
    composites = data["composites"]

    fig, _ = create_figure((19.0, 5.8), dpi=180)
    ax1, ax2, ax3 = fig.subplots(1, 3)
    for ax in (ax1, ax2, ax3):
        style_axes(ax)
        ax.grid(True, color=GRID_COLOR, linewidth=0.5, alpha=0.45)

    # Panel 1: Single-prime & composite obstruction map (k vs log10(d))
    p_surv = [r for r in singles if not r["obstructed"]]
    p_obs = [r for r in singles if r["obstructed"]]
    c_surv = [r for r in composites if not r["obstructed"]]
    c_obs = [r for r in composites if r["obstructed"]]

    ax1.scatter(
        [r["k"] for r in p_surv],
        [math.log10(r["p"]) for r in p_surv],
        s=18, color=ACCENT_CYAN, alpha=0.40, label="Prime N_0 > 0",
    )
    ax1.scatter(
        [r["k"] for r in c_surv],
        [math.log10(r["d"]) for r in c_surv],
        s=18, marker="^", color=ACCENT_EMERALD, alpha=0.40, label="Composite N_0 > 0",
    )
    ax1.scatter(
        [r["k"] for r in p_obs],
        [math.log10(r["p"]) for r in p_obs],
        s=70, color=ACCENT_CORAL, edgecolors=TEXT_PRIMARY, lw=0.7, zorder=5,
        label=f"Single-prime obs. (N_0=0, n={len(p_obs)})",
    )
    ax1.scatter(
        [r["k"] for r in c_obs],
        [math.log10(r["d"]) for r in c_obs],
        s=85, marker="D", color=ACCENT_AMBER, edgecolors=TEXT_PRIMARY, lw=0.7, zorder=6,
        label=f"CRT composite obs. (N_0=0, n={len(c_obs)})",
    )
    ax1.axhline(math.log10(3000), color=TEXT_MUTED, ls="--", lw=1.1, label="Python H002 limit (d=3,000)")

    # Annotate new discoveries beyond d=3,000
    for r in p_obs:
        if r["p"] > 3000:
            off_p = (6, -11) if r["k"] == 21 else (6, 4)
            ax1.annotate(
                f"({r['k']},{r['m']}) p={r['p']:,}",
                xy=(r["k"], math.log10(r["p"])),
                xytext=off_p,
                textcoords="offset points", color=ACCENT_CORAL, fontsize=7.2,
            )
    for r in c_obs:
        if r["d"] > 3000:
            if r["k"] == 20:
                off = (6, 9)
            elif r["k"] == 16:
                off = (6, -10)
            else:
                off = (6, 4)
            ax1.annotate(
                f"({r['k']},{r['m']}) d={r['d']:,}",
                xy=(r["k"], math.log10(r["d"])),
                xytext=off,
                textcoords="offset points", color=ACCENT_AMBER, fontsize=7.2,
            )

    ax1.set_title("1. Obstruction Map up to d <= 1,000,000", color=TEXT_PRIMARY, fontsize=10.5, pad=8)
    ax1.set_xlabel("Parity vector length k", color=TEXT_PRIMARY, fontsize=9)
    ax1.set_ylabel("log10(modulus d)", color=TEXT_PRIMARY, fontsize=9)
    ax1.set_xlim(0, 125)
    ax1.set_ylim(0.4, 6.4)
    ax1.legend(loc="lower right", fontsize=7.0, facecolor=PANEL_DARK, edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY)

    # Panel 2: Exact CRT independence |R - 1| vs k (d <= 50,000)
    dense_r = [r for r in composites if r["density"] >= 20.0 and r["abs_r_minus_1"] is not None]
    low_r = [r for r in composites if r["density"] < 20.0 and r["abs_r_minus_1"] is not None and not r["obstructed"]]

    ax2.scatter(
        [r["k"] for r in low_r],
        [max(r["abs_r_minus_1"], 1e-16) for r in low_r],
        s=24, marker="x", color=TEXT_MUTED, alpha=0.65, label="Sparse surviving (dens < 20)",
    )
    ax2.scatter(
        [r["k"] for r in dense_r],
        [max(r["abs_r_minus_1"], 1e-16) for r in dense_r],
        s=32, color=ACCENT_CYAN, alpha=0.75, label=f"Dense exact CRT (dens >= 20, n={len(dense_r)})",
    )
    outliers = [r for r in dense_r if r["abs_r_minus_1"] > 0.05]
    if outliers:
        ax2.scatter(
            [r["k"] for r in outliers],
            [r["abs_r_minus_1"] for r in outliers],
            s=62, color=ACCENT_CORAL, edgecolors=TEXT_PRIMARY, lw=0.7, zorder=5,
            label=f"Dense |R-1| > 0.05 (n={len(outliers)})",
        )
        outlier_offsets = {20: (6, -11), 26: (-26, 7), 32: (6, 4)}
        for r in outliers:
            ax2.annotate(
                f"({r['k']},{r['m']}) d={r['d']}",
                xy=(r["k"], r["abs_r_minus_1"]),
                xytext=outlier_offsets.get(r["k"], (5, 4)),
                textcoords="offset points", color=ACCENT_CORAL, fontsize=7.2,
            )

    ax2.axhline(0.05, color=ACCENT_AMBER, ls="--", lw=1.2, label="|R - 1| = 0.05 tolerance")
    ax2.set_yscale("log")
    ax2.set_title("2. Exact CRT Independence |R - 1| (d <= 50,000)", color=TEXT_PRIMARY, fontsize=10.5, pad=8)
    ax2.set_xlabel("Parity vector length k", color=TEXT_PRIMARY, fontsize=9)
    ax2.set_ylabel("|R - 1| (log scale)", color=TEXT_PRIMARY, fontsize=9)
    ax2.set_ylim(2e-16, 3.0)
    ax2.legend(loc="lower left", fontsize=7.2, facecolor=PANEL_DARK, edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY)

    # Panel 3: Density distribution (obstructions vs survivors)
    ax3.scatter(
        [r["k"] for r in p_surv],
        [max(r["density"], 1e-12) for r in p_surv],
        s=18, color=ACCENT_CYAN, alpha=0.40, label="Prime N_0 > 0",
    )
    ax3.scatter(
        [r["k"] for r in c_surv],
        [max(r["density"], 1e-12) for r in c_surv],
        s=18, marker="^", color=ACCENT_EMERALD, alpha=0.40, label="Composite N_0 > 0",
    )
    ax3.scatter(
        [r["k"] for r in p_obs],
        [max(r["density"], 1e-12) for r in p_obs],
        s=70, color=ACCENT_CORAL, edgecolors=TEXT_PRIMARY, lw=0.7, zorder=5, label="Single-prime N_0 = 0",
    )
    ax3.scatter(
        [r["k"] for r in c_obs],
        [max(r["density"], 1e-12) for r in c_obs],
        s=85, marker="D", color=ACCENT_AMBER, edgecolors=TEXT_PRIMARY, lw=0.7, zorder=6, label="CRT composite N_0 = 0",
    )
    ax3.axhline(20.0, color=ACCENT_AMBER, ls="--", lw=1.2, label="Dense threshold (dens = 20)")
    ax3.axhline(1.0, color=TEXT_MUTED, ls=":", lw=1.0, label="Expected E/k = 1")
    ax3.set_yscale("log")
    ax3.set_title("3. Density Regimes: All N_0 = 0 Lie Below dens < 1", color=TEXT_PRIMARY, fontsize=10.5, pad=8)
    ax3.set_xlabel("Parity vector length k", color=TEXT_PRIMARY, fontsize=9)
    ax3.set_ylabel("Density binom(k, m) / (k * d)", color=TEXT_PRIMARY, fontsize=9)
    ax3.legend(loc="upper left", fontsize=7.0, facecolor=PANEL_DARK, edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY)

    fig.subplots_adjust(wspace=0.27, left=0.05, right=0.985, top=0.90, bottom=0.12)
    return save_figure(fig, out_path)


if __name__ == "__main__":
    out = plot_h002_rust_scaling()
    print(f"Saved {out}")
