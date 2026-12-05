"""Shared dark research theme and lazy matplotlib helpers for collatz_lab.viz."""

from __future__ import annotations

from pathlib import Path
from typing import Any

BG_DARK = "#0d1117"
PANEL_DARK = "#161b22"
GRID_COLOR = "#30363d"
TEXT_PRIMARY = "#e6edf3"
TEXT_MUTED = "#8b949e"
ACCENT_CYAN = "#38bdf8"
ACCENT_AMBER = "#f59e0b"
ACCENT_EMERALD = "#34d399"
ACCENT_CORAL = "#fb7185"
ACCENT_SLATE = "#21262d"


def create_figure(figsize: tuple[float, float], dpi: int = 180) -> tuple[Any, Any]:
    """Create a headless Matplotlib Figure and Agg canvas without requiring a GUI."""
    try:
        from matplotlib.backends.backend_agg import FigureCanvasAgg
        from matplotlib.figure import Figure
    except ImportError as exc:
        raise ImportError(
            "Visualization modules require optional dependencies. "
            "Install them with: pip install 'collatz-lab[viz]'"
        ) from exc

    fig = Figure(figsize=figsize, dpi=dpi, facecolor=BG_DARK)
    canvas = FigureCanvasAgg(fig)
    return fig, canvas


def style_axes(ax: Any) -> None:
    """Apply consistent dark-theme styling to a Matplotlib Axes instance."""
    ax.set_facecolor(PANEL_DARK)
    ax.tick_params(colors=TEXT_MUTED, labelsize=8.5)
    for spine in ax.spines.values():
        spine.set_color(GRID_COLOR)
        spine.set_linewidth(0.8)


def save_figure(fig: Any, output_path: str | Path) -> Path:
    """Ensure parent directories exist and write the figure as a PNG/SVG file."""
    path = Path(output_path)
    path.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(path, facecolor=fig.get_facecolor(), bbox_inches="tight", pad_inches=0.25)
    return path
