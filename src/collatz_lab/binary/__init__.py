"""Bit-level analysis primitives for Collatz trajectories."""

from collatz_lab.binary.bits import (
    BitStepSnapshot,
    EndingClass,
    classify_ending,
    is_single_step_extinguisher,
    predicted_climb_length,
    syracuse_bit_trace,
    to_binary,
    trailing_ones,
    trailing_zeros,
)

__all__ = [
    "BitStepSnapshot",
    "EndingClass",
    "classify_ending",
    "is_single_step_extinguisher",
    "predicted_climb_length",
    "syracuse_bit_trace",
    "to_binary",
    "trailing_ones",
    "trailing_zeros",
]
