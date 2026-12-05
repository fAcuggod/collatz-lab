"""Generate README research figures into the assets/ directory.

Run from the repository root:
    PYTHONPATH=src python3 experiments/02_generate_figures.py
"""

from __future__ import annotations

from pathlib import Path

from collatz_lab.viz import (
    plot_bit_evolution,
    plot_collatz_seaweed,
    plot_stopping_times_and_sieve,
)

ASSETS_DIR = Path(__file__).resolve().parent.parent / "assets"


def main() -> None:
    p1 = plot_bit_evolution(27, ASSETS_DIR / "bit_evolution_27.png")
    print(f"Generated {p1}")

    p2 = plot_collatz_seaweed(max_n=2_500, output_path=ASSETS_DIR / "collatz_seaweed.png")
    print(f"Generated {p2}")

    p3 = plot_stopping_times_and_sieve(
        max_n=12_000,
        max_k=16,
        output_path=ASSETS_DIR / "stopping_times_and_sieve.png",
    )
    print(f"Generated {p3}")


if __name__ == "__main__":
    main()
