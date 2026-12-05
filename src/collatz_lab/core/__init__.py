"""Core Collatz maps and orbit analysis primitives."""

from collatz_lab.core.maps import (
    SyracuseTransition,
    step_standard,
    step_syracuse,
    step_terras,
    syracuse_transition,
    v2,
)
from collatz_lab.core.orbits import (
    MapKind,
    OrbitSummary,
    analyze_orbit,
    orbit,
    stopping_time,
    total_stopping_time,
)

__all__ = [
    "MapKind",
    "OrbitSummary",
    "SyracuseTransition",
    "analyze_orbit",
    "orbit",
    "step_standard",
    "step_syracuse",
    "step_terras",
    "stopping_time",
    "syracuse_transition",
    "total_stopping_time",
    "v2",
]
