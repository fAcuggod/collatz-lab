"""Optional Matplotlib visualizations for Collatz research and documentation."""

from collatz_lab.viz.bit_canvas import plot_bit_evolution
from collatz_lab.viz.seaweed import plot_collatz_seaweed
from collatz_lab.viz.stopping import plot_stopping_times_and_sieve

__all__ = [
    "plot_bit_evolution",
    "plot_collatz_seaweed",
    "plot_stopping_times_and_sieve",
]
