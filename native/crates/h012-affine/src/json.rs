//! Minimal zero-dependency JSON serialization helpers.

use std::fmt::Write as _;

/// Format a finite `f64` with full round-trip precision, or `null` for NaN/Inf.
#[inline]
pub fn fmt_f64(v: f64) -> String {
    if v.is_finite() {
        format!("{v:.17e}")
    } else {
        "null".to_string()
    }
}

/// Format an `Option<f64>` as JSON number or `null`.
#[inline]
pub fn fmt_opt_f64(v: Option<f64>) -> String {
    match v {
        Some(x) => fmt_f64(x),
        None => "null".to_string(),
    }
}

/// Escape a JSON string literal.
pub fn json_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// Format a slice of `u128` as a compact JSON array (exact integers, no quotes).
pub fn fmt_u128_array(vals: &[u128]) -> String {
    let mut out = String::from("[");
    for (i, v) in vals.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(out, "{v}");
    }
    out.push(']');
    out
}

/// Format a slice of `u64` as a compact JSON array.
pub fn fmt_u64_array(vals: &[u64]) -> String {
    let mut out = String::from("[");
    for (i, v) in vals.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(out, "{v}");
    }
    out.push(']');
    out
}

/// Format a slice of `f64` as a compact JSON array.
pub fn fmt_f64_array(vals: &[f64]) -> String {
    let mut out = String::from("[");
    for (i, &v) in vals.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push_str(&fmt_f64(v));
    }
    out.push(']');
    out
}

/// Format a slice of tuples `(u64, u64)` as JSON array of 2-arrays.
pub fn fmt_pair_array(vals: &[(u64, u64)]) -> String {
    let mut out = String::from("[");
    for (i, (a, b)) in vals.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(out, "[{a},{b}]");
    }
    out.push(']');
    out
}

/// Format a slice of triples `(u64, u64, u64)` as JSON array of 3-arrays.
pub fn fmt_triple_array(vals: &[(u64, u64, u64)]) -> String {
    let mut out = String::from("[");
    for (i, (a, b, c)) in vals.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(out, "[{a},{b},{c}]");
    }
    out.push(']');
    out
}

/// Format a slice of 4-tuples `(u64, u64, u64, u64)` as JSON array of 4-arrays.
pub fn fmt_quad_array(vals: &[(u64, u64, u64, u64)]) -> String {
    let mut out = String::from("[");
    for (i, (a, b, c, d)) in vals.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(out, "[{a},{b},{c},{d}]");
    }
    out.push(']');
    out
}
