"""Parity vectors, iterated affine forms, and modular stopping-time sieves."""

from collatz_lab.parity.sieve import SieveResult, sieve_mod_2k
from collatz_lab.parity.vectors import (
    AffineForm,
    ParityBit,
    affine_form,
    compute_c,
    parity_vector,
    residue_for_parity_vector,
)

__all__ = [
    "AffineForm",
    "ParityBit",
    "SieveResult",
    "affine_form",
    "compute_c",
    "parity_vector",
    "residue_for_parity_vector",
    "sieve_mod_2k",
]
