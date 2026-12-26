//! Zero-dependency Track B Rust scaler for H014 (`q`-adic projective Syracuse measure).
//!
//! Strictly uses `std`, `std::thread::scope`, and `collatz-core` only.

#![forbid(unsafe_code)]

pub mod fft;
pub mod json;
pub mod math;
pub mod spine;

/// Rényi order grid for H014-b (`q = 5, 7`).
pub const ALPHA_GRID: [f64; 9] = [0.0, 0.25, 0.5, 0.75, 1.0, 1.25, 1.5, 1.75, 2.0];

/// Canonical JSON string keys matching `ALPHA_GRID` (`f"{a:g}"` convention).
pub const ALPHA_KEYS: [&str; 9] = ["0", "0.25", "0.5", "0.75", "1", "1.25", "1.5", "1.75", "2"];
