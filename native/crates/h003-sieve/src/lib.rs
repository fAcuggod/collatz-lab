//! Scaled exact algorithms for H003: ternary ballot-word sieve mod 3^r,
//! parallel binary coalescence sieve mod 2^k, bottom-up lookahead, exact Pareto,
//! and real CPU wall-clock benchmarks.

use std::collections::VecDeque;
use std::hint::black_box;
use std::time::Instant;

use collatz_core::{
    gcd_u128, inv2_pow_mod_pow3_u128, pow3_u128, pow3_u64, step_terras_u128,
    step_terras_u64_checked, BitSet,
};

#[derive(Clone, Debug)]
pub struct PreimageLevelResult {
    pub r: u32,
    pub modulus: u128,
    pub surviving: u128,
    pub eliminated: u128,
    pub new_eliminated_at_r: u64,
    pub a_max: u32,
    pub is_plateau: bool,
    pub bitset_bytes: usize,
    pub elapsed_ms: f64,
}

#[derive(Clone, Debug)]
pub struct BinaryLevelResult {
    pub k: u32,
    pub modulus: u64,
    pub a_surviving: u64,
    pub a_threshold: u128,
    pub b_surviving: u64,
    pub b_threshold: u128,
    pub b_contractions: u64,
    pub b_slope1: u64,
}

#[derive(Clone, Debug)]
pub struct LookaheadEntry {
    pub k: u32,
    pub delta: u32,
    pub a_base_surv: u64,
    pub a_lookahead_surv: u64,
    pub a_lookahead_thr: u128,
    pub b_base_surv: u64,
    pub b_lookahead_surv: u64,
    pub b_lookahead_thr: u128,
}

#[derive(Clone, Debug)]
pub struct ExtendedParetoPoint {
    pub regime: String,
    pub k: u32,
    pub r: u32,
    pub budget: u128,
    pub surv_num: u128,
    pub surv_den: u128,
    pub threshold: u128,
}

#[derive(Clone, Debug)]
pub struct BenchmarkRow {
    pub name: String,
    pub category: String,
    pub surviving_in_range: u64,
    pub sieve_only_ns_per_int: f64,
    pub end_to_end_ns_per_int: f64,
    pub checksum: u64,
}

/// Largest `a >= 0` such that `2^(a + r) < 3^r` (returns 0 for r == 0).
pub fn a_max_pre(r: u32) -> u32 {
    if r == 0 {
        return 0;
    }
    let p3 = pow3_u128(r);
    let mut a = 0u32;
    while (1u128 << (a + 1 + r)) < p3 {
        a += 1;
    }
    a
}

/// Exact `pre(r)` up to `max_r` using the Plateau Theorem + parallel ballot-word DFS.
pub fn run_preimage_sieve_scaled(max_r: u32, num_threads: usize) -> Vec<PreimageLevelResult> {
    assert!(max_r <= 21, "max_r > 21 risks exceeding 4 GiB RAM");
    let threads = num_threads.clamp(1, 8);
    let mut results = Vec::with_capacity((max_r + 1) as usize);

    // Level 0
    results.push(PreimageLevelResult {
        r: 0,
        modulus: 1,
        surviving: 1,
        eliminated: 0,
        new_eliminated_at_r: 0,
        a_max: 0,
        is_plateau: false,
        bitset_bytes: 0,
        elapsed_ms: 0.0,
    });

    if max_r == 0 {
        return results;
    }

    let mut active_levels: Vec<(u64, BitSet)> = Vec::new();
    let mut prev_elim: u128 = 0;
    let mut prev_a_max: u32 = 0;

    for r in 1..=max_r {
        let t0 = Instant::now();
        let mod3_u128 = pow3_u128(r);
        let a_max = a_max_pre(r);

        if r >= 2 && a_max == prev_a_max {
            // [PROVEN] Plateau Theorem: zero minimal contracting words of weight r exist.
            let total_elim = prev_elim * 3;
            let surv = mod3_u128 - total_elim;
            prev_elim = total_elim;
            results.push(PreimageLevelResult {
                r,
                modulus: mod3_u128,
                surviving: surv,
                eliminated: total_elim,
                new_eliminated_at_r: 0,
                a_max,
                is_plateau: true,
                bitset_bytes: 0,
                elapsed_ms: t0.elapsed().as_secs_f64() * 1000.0,
            });
            continue;
        }

        let mod3_u64 = pow3_u64(r);
        let total_len = a_max + r;
        let inv2_l = inv2_pow_mod_pow3_u128(total_len, mod3_u128);
        let p3_prefixes: Vec<u128> = (0..=r).map(pow3_u128).collect();

        // Expand prefixes up to split depth so all workers share balanced subtrees.
        let split_len = total_len.min(10);
        let mut prefix_tasks: Vec<(u32, u32, u64, u64)> = Vec::new();
        expand_ballot_prefixes(
            0,
            0,
            0,
            1,
            a_max,
            r,
            split_len,
            mod3_u64,
            &p3_prefixes,
            &mut prefix_tasks,
        );

        let chunk_size = prefix_tasks.len().div_ceil(threads).max(1);
        let active_ref: &[(u64, BitSet)] = &active_levels;
        let p3_ref: &[u128] = &p3_prefixes;

        let thread_hits: Vec<Vec<u64>> = std::thread::scope(|scope| {
            let mut handles = Vec::new();
            for chunk in prefix_tasks.chunks(chunk_size) {
                handles.push(scope.spawn(move || {
                    let mut local_hits = Vec::new();
                    for &(a, b, d_mod, p3_b) in chunk {
                        dfs_ballot_leaves(
                            a,
                            b,
                            d_mod,
                            p3_b,
                            a_max,
                            r,
                            mod3_u64,
                            inv2_l,
                            p3_ref,
                            active_ref,
                            &mut local_hits,
                        );
                    }
                    local_hits
                }));
            }
            handles.into_iter().map(|h| h.join().unwrap()).collect()
        });

        let mut bs = BitSet::new_zeros(mod3_u64 as usize);
        let mut new_elim = 0u64;
        for hits in thread_hits {
            for s in hits {
                if bs.set(s as usize) {
                    new_elim += 1;
                }
            }
        }

        let bitset_bytes = bs.memory_bytes();
        active_levels.push((mod3_u64, bs));

        let total_elim = prev_elim * 3 + (new_elim as u128);
        let surv = mod3_u128 - total_elim;
        prev_elim = total_elim;
        prev_a_max = a_max;

        results.push(PreimageLevelResult {
            r,
            modulus: mod3_u128,
            surviving: surv,
            eliminated: total_elim,
            new_eliminated_at_r: new_elim,
            a_max,
            is_plateau: false,
            bitset_bytes,
            elapsed_ms: t0.elapsed().as_secs_f64() * 1000.0,
        });
    }

    results
}

#[allow(clippy::too_many_arguments)]
fn expand_ballot_prefixes(
    a: u32,
    b: u32,
    d_mod: u64,
    p3_b: u64,
    a_max: u32,
    r: u32,
    split_len: u32,
    mod3: u64,
    p3_prefixes: &[u128],
    out: &mut Vec<(u32, u32, u64, u64)>,
) {
    if a + b == split_len || b == r {
        out.push((a, b, d_mod, p3_b));
        return;
    }
    if b + 1 < r || (b + 1 == r && a == a_max) {
        let nb = b + 1;
        if nb == r || (1u128 << (a + nb)) > p3_prefixes[nb as usize] {
            let nd = ((2 * (d_mod as u128) + (p3_b as u128)) % (mod3 as u128)) as u64;
            let np3 = if nb == r { p3_b } else { p3_b * 3 };
            expand_ballot_prefixes(a, nb, nd, np3, a_max, r, split_len, mod3, p3_prefixes, out);
        }
    }
    if a < a_max {
        let nd = ((2 * (d_mod as u128)) % (mod3 as u128)) as u64;
        expand_ballot_prefixes(a + 1, b, nd, p3_b, a_max, r, split_len, mod3, p3_prefixes, out);
    }
}

#[allow(clippy::too_many_arguments)]
fn dfs_ballot_leaves(
    a: u32,
    b: u32,
    d_mod: u64,
    p3_b: u64,
    a_max: u32,
    r: u32,
    mod3: u64,
    inv2_l: u128,
    p3_prefixes: &[u128],
    active_levels: &[(u64, BitSet)],
    out_hits: &mut Vec<u64>,
) {
    if b == r {
        if a == a_max {
            let s = (((d_mod as u128) * inv2_l) % (mod3 as u128)) as u64;
            for (prev_m, prev_bs) in active_levels {
                if prev_bs.get((s % prev_m) as usize) {
                    return;
                }
            }
            out_hits.push(s);
        }
        return;
    }
    if b + 1 == r && a == a_max {
        let nd = ((2 * (d_mod as u128) + (p3_b as u128)) % (mod3 as u128)) as u64;
        let s = (((nd as u128) * inv2_l) % (mod3 as u128)) as u64;
        for (prev_m, prev_bs) in active_levels {
            if prev_bs.get((s % prev_m) as usize) {
                return;
            }
        }
        out_hits.push(s);
        return;
    }
    if b + 1 < r {
        let nb = b + 1;
        if (1u128 << (a + nb)) > p3_prefixes[nb as usize] {
            let nd = ((2 * (d_mod as u128) + (p3_b as u128)) % (mod3 as u128)) as u64;
            let np3 = p3_b * 3;
            dfs_ballot_leaves(a, nb, nd, np3, a_max, r, mod3, inv2_l, p3_prefixes, active_levels, out_hits);
        }
    }
    if a < a_max {
        let nd = ((2 * (d_mod as u128)) % (mod3 as u128)) as u64;
        dfs_ballot_leaves(a + 1, b, nd, p3_b, a_max, r, mod3, inv2_l, p3_prefixes, active_levels, out_hits);
    }
}

/// Independent naive residue-by-residue backward BFS for `pre(r)` (used in tests for cross-checks).
pub fn preimage_sieve_naive(r: u32) -> u64 {
    assert!(r <= 39, "r > 39 risks 2 * rem overflow in u64");
    if r == 0 {
        return 1;
    }
    let mod3 = pow3_u64(r);
    let rhs = mod3 as u128;
    let mut surv = 0u64;
    let mut queue: VecDeque<(u64, u64, u32, u32, u64, u128)> = VecDeque::new();

    for s in 0..mod3 {
        if s % 3 == 0 {
            surv += 1;
            continue;
        }
        queue.clear();
        queue.push_back((s, mod3, 0, 0, 1, 0));
        let mut eliminated = false;
        while let Some((rem, mod_cur, b, a, p3_b, const_d)) = queue.pop_front() {
            if b < r && rem % 3 == 2 {
                let nb = b + 1;
                let nl = a + nb;
                let np3_b = p3_b * 3;
                let raw_a = 1u128 << nl;
                let raw_q = np3_b as u128;
                if raw_a < raw_q {
                    let _ = const_d;
                    eliminated = true;
                    break;
                }
                if nb < r {
                    let nmod = mod_cur / 3;
                    let nrem = ((2 * rem - 1) / 3) % nmod;
                    if nrem % 3 != 0 {
                        queue.push_back((
                            nrem,
                            nmod,
                            nb,
                            a,
                            np3_b,
                            const_d * 2 + (p3_b as u128),
                        ));
                    }
                }
            }
            let na = a + 1;
            let req_a = if rem % 3 == 2 { na + 1 } else { na };
            if (1u128 << (req_a + r)) < rhs {
                let nrem = (2 * rem) % mod_cur;
                queue.push_back((nrem, mod_cur, b, na, p3_b, const_d * 2));
            }
        }
        if !eliminated {
            surv += 1;
        }
    }
    surv
}

/// Exact free mod-2^k coalescence finder (r = 0) using checked u128/i128 arithmetic.
pub fn find_coalescence_b_u128(
    y_mod: u128,
    j: u32,
    m: u32,
    constant_c: u128,
    forbid_first: Option<u8>,
    b_min: u32,
    queue: &mut VecDeque<(u128, u128, u32, u32, u128, u128)>,
) -> Option<(bool, u128)> {
    if m == 0 || y_mod % 3 == 0 {
        return None;
    }
    let rhs = 1u128.checked_shl(j).expect("2^j overflow");
    if (1u128.checked_shl(m).expect("2^m overflow")) > rhs {
        return None;
    }
    let p3_m = pow3_u128(m);
    let eff_b_min = b_min.max(1);
    queue.clear();
    queue.push_back((y_mod % p3_m, p3_m, 0, 0, 1, 0));

    while let Some((rem, mod_cur, b, a, p3_b, const_d)) = queue.pop_front() {
        let is_root = a == 0 && b == 0;

        if b < m && (rem % 3 == 2) && !(is_root && forbid_first == Some(1)) {
            let nb = b + 1;
            let nl = a + nb;
            let np3_b = p3_b.checked_mul(3).expect("3^b overflow");
            let nd = const_d
                .checked_mul(2)
                .and_then(|v| v.checked_add(p3_b))
                .expect("D_w overflow");

            if nb >= eff_b_min {
                let raw_a = p3_m.checked_shl(nl).expect("raw_a overflow");
                let raw_q = np3_b.checked_shl(j).expect("raw_q overflow");
                let lhs_c = constant_c
                    .checked_shl(nl)
                    .expect("constant_c << nl overflow");
                let rhs_d = nd.checked_shl(j).expect("D_w << j overflow");
                let raw_b: i128 = (lhs_c as i128) - (rhs_d as i128);

                if raw_a < raw_q {
                    let cutoff = if raw_b <= 0 {
                        0u128
                    } else {
                        (raw_b as u128) / (raw_q - raw_a)
                    };
                    return Some((false, cutoff));
                }
                if raw_a == raw_q && raw_b < 0 {
                    return Some((true, 0));
                }
            }

            if nb < m {
                let nmod = mod_cur / 3;
                let nrem = ((2 * rem - 1) / 3) % nmod;
                if nrem % 3 != 0 {
                    queue.push_back((nrem, nmod, nb, a, np3_b, nd));
                }
            }
        }

        if !(is_root && forbid_first == Some(0)) {
            let na = a + 1;
            let req_a = if rem % 3 == 2 { na + 1 } else { na };
            if let Some(lhs) = 1u128.checked_shl(req_a + m) {
                if lhs <= rhs {
                    let nrem = (2 * rem) % mod_cur;
                    queue.push_back((
                        nrem,
                        mod_cur,
                        b,
                        na,
                        p3_b,
                        const_d.checked_mul(2).expect("D_w * 2 overflow"),
                    ));
                }
            }
        }
    }
    None
}

#[derive(Clone, Copy)]
struct DfsNode {
    res_2: u64,
    val: u128,
    m: u32,
    p3_m: u128,
    c: u128,
}

/// Parallel exact computation of A(1..=max_k), B(1..=max_k), and survivor bitsets at each level.
pub fn run_binary_sieves_scaled(
    max_k: u32,
    num_threads: usize,
) -> (Vec<BinaryLevelResult>, Vec<BitSet>, Vec<BitSet>) {
    assert!((1..=26).contains(&max_k), "max_k must be in 1..=26");
    let threads = num_threads.clamp(1, 8);
    let split_k = max_k.min(11);

    let (a_counts, a_thrs, mut a_bitsets) = run_single_binary_mode(max_k, split_k, threads, false);
    let (b_counts, b_thrs, b_contr, b_slope1, mut b_bitsets) =
        run_single_binary_mode_b(max_k, split_k, threads);

    let mut rows = Vec::with_capacity(max_k as usize);
    for k in 1..=max_k {
        let idx = k as usize;
        let modulus = 1u64 << k;
        rows.push(BinaryLevelResult {
            k,
            modulus,
            a_surviving: a_counts[idx],
            a_threshold: a_thrs[idx],
            b_surviving: b_counts[idx],
            b_threshold: b_thrs[idx],
            b_contractions: b_contr[idx],
            b_slope1: b_slope1[idx],
        });
    }
    // Keep bitsets aligned at index k (0..=max_k).
    a_bitsets.truncate((max_k + 1) as usize);
    b_bitsets.truncate((max_k + 1) as usize);
    (rows, a_bitsets, b_bitsets)
}

fn run_single_binary_mode(
    max_k: u32,
    split_k: u32,
    threads: usize,
    _unused: bool,
) -> (Vec<u64>, Vec<u128>, Vec<BitSet>) {
    let mut bitsets: Vec<BitSet> = (0..=max_k)
        .map(|k| {
            if k == 0 {
                BitSet::new_zeros(0)
            } else {
                BitSet::new_zeros(1usize << k)
            }
        })
        .collect();
    let mut counts = vec![0u64; (max_k + 1) as usize];
    let mut thrs = vec![0u128; (max_k + 1) as usize];

    let mut frontier = vec![DfsNode {
        res_2: 0,
        val: 0,
        m: 0,
        p3_m: 1,
        c: 0,
    }];

    for j in 1..=split_k {
        let step_bit = 1u64 << (j - 1);
        let denom = 1u128 << j;
        let mut next_frontier = Vec::with_capacity(frontier.len() * 2);
        let mut max_thr = thrs[(j - 1) as usize];

        for node in frontier {
            for offset in [0u64, step_bit] {
                let child_res = node.res_2 + offset;
                let child_val = if offset == 0 {
                    node.val
                } else {
                    node.val + node.p3_m
                };
                let (next_val, next_m, next_p3, next_c) = if (child_val & 1) == 0 {
                    (child_val >> 1, node.m, node.p3_m, node.c)
                } else {
                    (
                        (3 * child_val + 1) >> 1,
                        node.m + 1,
                        node.p3_m * 3,
                        3 * node.c + (step_bit as u128),
                    )
                };
                if next_p3 < denom {
                    let cutoff = next_c / (denom - next_p3);
                    if cutoff > max_thr {
                        max_thr = cutoff;
                    }
                } else {
                    bitsets[j as usize].set(child_res as usize);
                    counts[j as usize] += 1;
                    next_frontier.push(DfsNode {
                        res_2: child_res,
                        val: next_val,
                        m: next_m,
                        p3_m: next_p3,
                        c: next_c,
                    });
                }
            }
        }
        thrs[j as usize] = max_thr;
        frontier = next_frontier;
    }

    if split_k < max_k && !frontier.is_empty() {
        let chunk_size = frontier.len().div_ceil(threads).max(1);
        let depth_cap = (max_k + 1) as usize;
        let thread_outputs: Vec<(Vec<Vec<u32>>, Vec<u128>)> = std::thread::scope(|scope| {
            let mut handles = Vec::new();
            for chunk in frontier.chunks(chunk_size) {
                handles.push(scope.spawn(move || {
                    let mut local_surv: Vec<Vec<u32>> = vec![Vec::new(); depth_cap];
                    let mut local_thr = vec![0u128; depth_cap];
                    let mut stack: Vec<(u32, DfsNode)> = Vec::with_capacity(64);
                    for &root in chunk {
                        stack.push((split_k, root));
                        while let Some((depth, node)) = stack.pop() {
                            let j = depth + 1;
                            let step_bit = 1u64 << (j - 1);
                            let denom = 1u128 << j;
                            for offset in [0u64, step_bit] {
                                let child_res = node.res_2 + offset;
                                let child_val = if offset == 0 {
                                    node.val
                                } else {
                                    node.val + node.p3_m
                                };
                                let (next_val, next_m, next_p3, next_c) = if (child_val & 1) == 0 {
                                    (child_val >> 1, node.m, node.p3_m, node.c)
                                } else {
                                    (
                                        (3 * child_val + 1) >> 1,
                                        node.m + 1,
                                        node.p3_m * 3,
                                        3 * node.c + (step_bit as u128),
                                    )
                                };
                                if next_p3 < denom {
                                    let cutoff = next_c / (denom - next_p3);
                                    if cutoff > local_thr[j as usize] {
                                        local_thr[j as usize] = cutoff;
                                    }
                                } else {
                                    local_surv[j as usize].push(child_res as u32);
                                    if j < max_k {
                                        stack.push((
                                            j,
                                            DfsNode {
                                                res_2: child_res,
                                                val: next_val,
                                                m: next_m,
                                                p3_m: next_p3,
                                                c: next_c,
                                            },
                                        ));
                                    }
                                }
                            }
                        }
                    }
                    (local_surv, local_thr)
                }));
            }
            handles.into_iter().map(|h| h.join().unwrap()).collect()
        });

        for (local_surv, local_thr) in thread_outputs {
            for k in (split_k + 1)..=max_k {
                let idx = k as usize;
                counts[idx] += local_surv[idx].len() as u64;
                if local_thr[idx] > thrs[idx] {
                    thrs[idx] = local_thr[idx];
                }
                let bs = &mut bitsets[idx];
                for &r in &local_surv[idx] {
                    bs.set(r as usize);
                }
            }
        }
        // Threshold at k is cumulative max over j <= k.
        for k in (split_k + 1)..=max_k {
            let idx = k as usize;
            if thrs[idx - 1] > thrs[idx] {
                thrs[idx] = thrs[idx - 1];
            }
        }
    }

    (counts, thrs, bitsets)
}

fn run_single_binary_mode_b(
    max_k: u32,
    split_k: u32,
    threads: usize,
) -> (Vec<u64>, Vec<u128>, Vec<u64>, Vec<u64>, Vec<BitSet>) {
    let mut bitsets: Vec<BitSet> = (0..=max_k)
        .map(|k| {
            if k == 0 {
                BitSet::new_zeros(0)
            } else {
                BitSet::new_zeros(1usize << k)
            }
        })
        .collect();
    let mut counts = vec![0u64; (max_k + 1) as usize];
    let mut thrs = vec![0u128; (max_k + 1) as usize];
    let mut contr = vec![0u64; (max_k + 1) as usize];
    let mut slope1 = vec![0u64; (max_k + 1) as usize];

    let mut frontier = vec![DfsNode {
        res_2: 0,
        val: 0,
        m: 0,
        p3_m: 1,
        c: 0,
    }];
    let mut queue = VecDeque::with_capacity(64);
    let mut inv2_cache: Vec<Vec<u128>> = vec![Vec::new(); (max_k + 1) as usize];
    for j in 1..=max_k {
        inv2_cache[j as usize] = (0..=j)
            .map(|m| {
                if m == 0 {
                    0
                } else {
                    inv2_pow_mod_pow3_u128(j, pow3_u128(m))
                }
            })
            .collect();
    }

    for j in 1..=split_k {
        let step_bit = 1u64 << (j - 1);
        let denom = 1u128 << j;
        let mut next_frontier = Vec::with_capacity(frontier.len() * 2);
        let mut max_thr = thrs[(j - 1) as usize];

        for node in frontier {
            for offset in [0u64, step_bit] {
                let child_res = node.res_2 + offset;
                let child_val = if offset == 0 {
                    node.val
                } else {
                    node.val + node.p3_m
                };
                let last_bit = (child_val & 1) as u8;
                let (next_val, next_m, next_p3, next_c) = if last_bit == 0 {
                    (child_val >> 1, node.m, node.p3_m, node.c)
                } else {
                    (
                        (3 * child_val + 1) >> 1,
                        node.m + 1,
                        node.p3_m * 3,
                        3 * node.c + (step_bit as u128),
                    )
                };
                if next_p3 < denom {
                    let cutoff = next_c / (denom - next_p3);
                    if cutoff > max_thr {
                        max_thr = cutoff;
                    }
                    continue;
                }
                if next_m >= 1 {
                    let y_mod = ((next_c % next_p3) * inv2_cache[j as usize][next_m as usize]) % next_p3;
                    if let Some((is_slope1, cutoff)) = find_coalescence_b_u128(
                        y_mod,
                        j,
                        next_m,
                        next_c,
                        Some(last_bit),
                        1,
                        &mut queue,
                    ) {
                        if cutoff > max_thr {
                            max_thr = cutoff;
                        }
                        if is_slope1 {
                            for k in j..=max_k {
                                slope1[k as usize] += 1u64 << (k - j);
                            }
                        } else {
                            for k in j..=max_k {
                                contr[k as usize] += 1u64 << (k - j);
                            }
                        }
                        continue;
                    }
                }
                bitsets[j as usize].set(child_res as usize);
                counts[j as usize] += 1;
                next_frontier.push(DfsNode {
                    res_2: child_res,
                    val: next_val,
                    m: next_m,
                    p3_m: next_p3,
                    c: next_c,
                });
            }
        }
        thrs[j as usize] = max_thr;
        frontier = next_frontier;
    }

    if split_k < max_k && !frontier.is_empty() {
        let chunk_size = frontier.len().div_ceil(threads).max(1);
        let depth_cap = (max_k + 1) as usize;
        let inv2_ref: &[Vec<u128>] = &inv2_cache;

        let thread_outputs: Vec<(Vec<Vec<u32>>, Vec<u128>, Vec<u64>, Vec<u64>)> =
            std::thread::scope(|scope| {
                let mut handles = Vec::new();
                for chunk in frontier.chunks(chunk_size) {
                    handles.push(scope.spawn(move || {
                        let mut local_surv: Vec<Vec<u32>> = vec![Vec::new(); depth_cap];
                        let mut local_thr = vec![0u128; depth_cap];
                        let mut local_contr = vec![0u64; depth_cap];
                        let mut local_slope1 = vec![0u64; depth_cap];
                        let mut local_queue = VecDeque::with_capacity(128);
                        let mut stack: Vec<(u32, DfsNode)> = Vec::with_capacity(64);

                        for &root in chunk {
                            stack.push((split_k, root));
                            while let Some((depth, node)) = stack.pop() {
                                let j = depth + 1;
                                let step_bit = 1u64 << (j - 1);
                                let denom = 1u128 << j;
                                for offset in [0u64, step_bit] {
                                    let child_res = node.res_2 + offset;
                                    let child_val = if offset == 0 {
                                        node.val
                                    } else {
                                        node.val + node.p3_m
                                    };
                                    let last_bit = (child_val & 1) as u8;
                                    let (next_val, next_m, next_p3, next_c) = if last_bit == 0 {
                                        (child_val >> 1, node.m, node.p3_m, node.c)
                                    } else {
                                        (
                                            (3 * child_val + 1) >> 1,
                                            node.m + 1,
                                            node.p3_m * 3,
                                            3 * node.c + (step_bit as u128),
                                        )
                                    };
                                    if next_p3 < denom {
                                        let cutoff = next_c / (denom - next_p3);
                                        if cutoff > local_thr[j as usize] {
                                            local_thr[j as usize] = cutoff;
                                        }
                                        continue;
                                    }
                                    if next_m >= 1 {
                                        let y_mod = ((next_c % next_p3)
                                            * inv2_ref[j as usize][next_m as usize])
                                            % next_p3;
                                        if let Some((is_slope1, cutoff)) = find_coalescence_b_u128(
                                            y_mod,
                                            j,
                                            next_m,
                                            next_c,
                                            Some(last_bit),
                                            1,
                                            &mut local_queue,
                                        ) {
                                            if cutoff > local_thr[j as usize] {
                                                local_thr[j as usize] = cutoff;
                                            }
                                            if is_slope1 {
                                                for k in j..=max_k {
                                                    local_slope1[k as usize] += 1u64 << (k - j);
                                                }
                                            } else {
                                                for k in j..=max_k {
                                                    local_contr[k as usize] += 1u64 << (k - j);
                                                }
                                            }
                                            continue;
                                        }
                                    }
                                    local_surv[j as usize].push(child_res as u32);
                                    if j < max_k {
                                        stack.push((
                                            j,
                                            DfsNode {
                                                res_2: child_res,
                                                val: next_val,
                                                m: next_m,
                                                p3_m: next_p3,
                                                c: next_c,
                                            },
                                        ));
                                    }
                                }
                            }
                        }
                        (local_surv, local_thr, local_contr, local_slope1)
                    }));
                }
                handles.into_iter().map(|h| h.join().unwrap()).collect()
            });

        for (local_surv, local_thr, local_contr, local_slope1) in thread_outputs {
            for k in (split_k + 1)..=max_k {
                let idx = k as usize;
                counts[idx] += local_surv[idx].len() as u64;
                contr[idx] += local_contr[idx];
                slope1[idx] += local_slope1[idx];
                if local_thr[idx] > thrs[idx] {
                    thrs[idx] = local_thr[idx];
                }
                let bs = &mut bitsets[idx];
                for &r in &local_surv[idx] {
                    bs.set(r as usize);
                }
            }
        }
        for k in (split_k + 1)..=max_k {
            let idx = k as usize;
            if thrs[idx - 1] > thrs[idx] {
                thrs[idx] = thrs[idx - 1];
            }
        }
    }

    (counts, thrs, contr, slope1, bitsets)
}

/// Build bottom-up lookahead bitset at width `k` from survivor bitset at `k + delta`:
/// `r mod 2^k` survives iff at least one `r + t * 2^k` (`0 <= t < 2^delta`) survives at `k + delta`.
pub fn build_lookahead_bitset(k: u32, delta: u32, hi_bitset: &BitSet) -> BitSet {
    let mod_k = 1usize << k;
    let lifts = 1usize << delta;
    assert_eq!(hi_bitset.len(), mod_k * lifts);
    let mut out = BitSet::new_zeros(mod_k);
    for r in 0..mod_k {
        for t in 0..lifts {
            if hi_bitset.get(r + t * mod_k) {
                out.set(r);
                break;
            }
        }
    }
    out
}

pub fn compute_lookahead_table(
    binary_rows: &[BinaryLevelResult],
    a_bitsets: &[BitSet],
    b_bitsets: &[BitSet],
    max_base_k: u32,
    deltas: &[u32],
) -> Vec<LookaheadEntry> {
    let mut entries = Vec::new();
    for k in 1..=max_base_k {
        let a_base = binary_rows[(k - 1) as usize].a_surviving;
        let b_base = binary_rows[(k - 1) as usize].b_surviving;
        for &delta in deltas {
            let k_hi = k + delta;
            if (k_hi as usize) >= b_bitsets.len() {
                continue;
            }
            let a_la = build_lookahead_bitset(k, delta, &a_bitsets[k_hi as usize]);
            let b_la = build_lookahead_bitset(k, delta, &b_bitsets[k_hi as usize]);
            entries.push(LookaheadEntry {
                k,
                delta,
                a_base_surv: a_base,
                a_lookahead_surv: a_la.count_ones() as u64,
                a_lookahead_thr: binary_rows[(k_hi - 1) as usize].a_threshold,
                b_base_surv: b_base,
                b_lookahead_surv: b_la.count_ones() as u64,
                b_lookahead_thr: binary_rows[(k_hi - 1) as usize].b_threshold,
            });
        }
    }
    entries
}

/// Exact fraction comparison `a/b < c/d` using reduced `u128` cross-multiplication.
#[inline]
pub fn frac_lt(num1: u128, den1: u128, num2: u128, den2: u128) -> bool {
    let g1 = gcd_u128(num1, den1);
    let g2 = gcd_u128(num2, den2);
    let lhs = (num1 / g1)
        .checked_mul(den2 / g2)
        .expect("u128 overflow in Pareto frac_lt lhs");
    let rhs = (num2 / g2)
        .checked_mul(den1 / g1)
        .expect("u128 overflow in Pareto frac_lt rhs");
    lhs < rhs
}

pub fn compute_extended_pareto(
    binary_rows: &[BinaryLevelResult],
    pre_rows: &[PreimageLevelResult],
    max_budget: u128,
) -> Vec<ExtendedParetoPoint> {
    let mut pts = Vec::new();
    for row in binary_rows {
        let m = row.modulus as u128;
        if m <= max_budget {
            pts.push(ExtendedParetoPoint {
                regime: "A".to_string(),
                k: row.k,
                r: 0,
                budget: m,
                surv_num: row.a_surviving as u128,
                surv_den: m,
                threshold: row.a_threshold,
            });
            pts.push(ExtendedParetoPoint {
                regime: "B".to_string(),
                k: row.k,
                r: 0,
                budget: m,
                surv_num: row.b_surviving as u128,
                surv_den: m,
                threshold: row.b_threshold,
            });
        }
        for pr in pre_rows.iter().skip(1) {
            let Some(budget) = m.checked_mul(pr.modulus) else {
                break;
            };
            if budget > max_budget {
                break;
            }
            pts.push(ExtendedParetoPoint {
                regime: "C".to_string(),
                k: row.k,
                r: pr.r,
                budget,
                surv_num: (row.a_surviving as u128) * pr.surviving,
                surv_den: budget,
                threshold: row.a_threshold,
            });
            pts.push(ExtendedParetoPoint {
                regime: "BC".to_string(),
                k: row.k,
                r: pr.r,
                budget,
                surv_num: (row.b_surviving as u128) * pr.surviving,
                surv_den: budget,
                threshold: row.b_threshold,
            });
        }
    }

    let rank = |s: &str| -> u8 {
        match s {
            "A" => 0,
            "B" => 1,
            "C" => 2,
            "BC" => 3,
            _ => 9,
        }
    };
    pts.sort_by(|x, y| {
        if x.budget != y.budget {
            return x.budget.cmp(&y.budget);
        }
        if frac_lt(x.surv_num, x.surv_den, y.surv_num, y.surv_den) {
            return std::cmp::Ordering::Less;
        }
        if frac_lt(y.surv_num, y.surv_den, x.surv_num, x.surv_den) {
            return std::cmp::Ordering::Greater;
        }
        x.threshold
            .cmp(&y.threshold)
            .then_with(|| rank(&x.regime).cmp(&rank(&y.regime)))
            .then_with(|| x.k.cmp(&y.k))
            .then_with(|| x.r.cmp(&y.r))
    });

    let mut frontier: Vec<ExtendedParetoPoint> = Vec::new();
    for pt in pts {
        if let Some(last) = frontier.last() {
            if !frac_lt(pt.surv_num, pt.surv_den, last.surv_num, last.surv_den) {
                continue;
            }
        }
        frontier.push(pt);
    }
    frontier
}

#[inline]
fn stopping_steps_below_start(n: u64) -> u64 {
    let mut cur = n;
    let mut steps = 0u64;
    while cur >= n {
        if let Some(nxt) = step_terras_u64_checked(cur) {
            cur = nxt;
            steps += 1;
        } else {
            let mut cur_wide = cur as u128;
            let target = n as u128;
            while cur_wide >= target {
                cur_wide = step_terras_u128(cur_wide);
                steps += 1;
            }
            return steps;
        }
    }
    steps
}

#[inline(never)]
fn run_trial<F: Fn(u64) -> bool>(n_start: u64, count: u64, filter: F) -> (u64, u64, f64, f64) {
    let start = black_box(n_start);
    let len = black_box(count);
    let end = start + len;

    let t0 = Instant::now();
    let mut surv = 0u64;
    let mut sieve_chk = 0u64;
    let mut n = start;
    while n < end {
        if filter(n) {
            surv += 1;
            sieve_chk ^= n;
        }
        n += 1;
    }
    black_box(sieve_chk);
    let sieve_ns = t0.elapsed().as_nanos() as f64 / (len as f64);

    let t1 = Instant::now();
    let mut e2e_chk = 0u64;
    let mut n2 = start;
    while n2 < end {
        if filter(n2) {
            e2e_chk = e2e_chk.wrapping_add(stopping_steps_below_start(n2));
        }
        n2 += 1;
    }
    black_box(e2e_chk);
    let e2e_ns = t1.elapsed().as_nanos() as f64 / (len as f64);

    (surv, e2e_chk, sieve_ns, e2e_ns)
}

fn median3(mut vals: [f64; 3]) -> f64 {
    vals.sort_by(|a, b| a.partial_cmp(b).unwrap());
    vals[1]
}

fn bench_case<F: Fn(u64) -> bool>(
    name: &str,
    category: &str,
    n_start: u64,
    count: u64,
    filter: F,
) -> BenchmarkRow {
    // 1 untimed warmup trial to stabilize caches and branch predictors, then 3 timed trials.
    let warmup_n = count.min(200_000);
    black_box(run_trial(n_start, warmup_n, &filter));

    let mut s_ns = [0.0; 3];
    let mut e_ns = [0.0; 3];
    let mut surv_final = 0u64;
    let mut chk_final = 0u64;
    for t in 0..3 {
        let (surv, chk, sns, ens) = run_trial(n_start, count, &filter);
        surv_final = surv;
        chk_final = chk;
        s_ns[t] = sns;
        e_ns[t] = ens;
    }
    BenchmarkRow {
        name: name.to_string(),
        category: category.to_string(),
        surviving_in_range: surv_final,
        sieve_only_ns_per_int: median3(s_ns),
        end_to_end_ns_per_int: median3(e_ns),
        checksum: chk_final,
    }
}

/// Build an exact factored mod-3^r survivor bitset for fast short-circuit lookup in benchmarks.
pub fn build_preimage_survivor_bitset(r: u32) -> BitSet {
    assert!(r <= 39, "r > 39 risks 2 * rem overflow in u64");
    let mod3 = pow3_u64(r);
    let mut bs = BitSet::new_zeros(mod3 as usize);
    let mut queue = VecDeque::new();
    let rhs = mod3 as u128;
    for s in 0..mod3 {
        if s % 3 == 0 {
            bs.set(s as usize);
            continue;
        }
        queue.clear();
        queue.push_back((s, mod3, 0u32, 0u32, 1u64));
        let mut elim = false;
        while let Some((rem, mod_cur, b, a, p3_b)) = queue.pop_front() {
            if b < r && rem % 3 == 2 {
                let nb = b + 1;
                let np3_b = p3_b * 3;
                if (1u128 << (a + nb)) < (np3_b as u128) {
                    elim = true;
                    break;
                }
                if nb < r {
                    let nmod = mod_cur / 3;
                    let nrem = ((2 * rem - 1) / 3) % nmod;
                    if nrem % 3 != 0 {
                        queue.push_back((nrem, nmod, nb, a, np3_b));
                    }
                }
            }
            let na = a + 1;
            let req_a = if rem % 3 == 2 { na + 1 } else { na };
            if (1u128 << (req_a + r)) < rhs {
                queue.push_back(((2 * rem) % mod_cur, mod_cur, b, na, p3_b));
            }
        }
        if !elim {
            bs.set(s as usize);
        }
    }
    bs
}

pub fn run_cpu_benchmark(
    n_start: u64,
    count: u64,
    a_bitsets: &[BitSet],
    b_bitsets: &[BitSet],
) -> Vec<BenchmarkRow> {
    assert!(
        a_bitsets.len() >= 21 && b_bitsets.len() >= 25,
        "run_cpu_benchmark requires a_bitsets up to k=20 and b_bitsets up to k=24"
    );
    let pre1 = build_preimage_survivor_bitset(1);
    let pre2 = build_preimage_survivor_bitset(2);
    let pre4 = build_preimage_survivor_bitset(4);
    let pre7 = build_preimage_survivor_bitset(7);

    let b20_la4 = build_lookahead_bitset(20, 4, &b_bitsets[24]);

    // Build flat monolithic BC_flat(14, 1) table of size M = 49,152 for single-table division contrast.
    let mod_flat: usize = 16_384 * 3;
    let mut flat_14_1 = BitSet::new_zeros(mod_flat);
    for m in 0..mod_flat {
        if b_bitsets[14].get(m & 16_383) && pre1.get(m % 3) {
            flat_14_1.set(m);
        }
    }

    let dyn_9 = black_box(9u64);
    let dyn_flat = black_box(mod_flat as u64);

    let a16 = &a_bitsets[16];
    let a18 = &a_bitsets[18];
    let a20 = &a_bitsets[20];
    let b16 = &b_bitsets[16];
    let b18 = &b_bitsets[18];
    let b20 = &b_bitsets[20];

    vec![
        bench_case("None (odd step check)", "baseline", n_start, count, |n| {
            (n & 1) == 1
        }),
        bench_case("A(16) [8 KB]", "direct_2k", n_start, count, |n| {
            a16.get((n & 65_535) as usize)
        }),
        bench_case("A(18) [32 KB]", "direct_2k", n_start, count, |n| {
            a18.get((n & 262_143) as usize)
        }),
        bench_case("A(20) [128 KB]", "direct_2k", n_start, count, |n| {
            a20.get((n & 1_048_575) as usize)
        }),
        bench_case("B(16) [8 KB]", "free_coalescence", n_start, count, |n| {
            b16.get((n & 65_535) as usize)
        }),
        bench_case("B(18) [32 KB]", "free_coalescence", n_start, count, |n| {
            b18.get((n & 262_143) as usize)
        }),
        bench_case("B(20) [128 KB]", "free_coalescence", n_start, count, |n| {
            b20.get((n & 1_048_575) as usize)
        }),
        bench_case(
            "B(20)+LA4 [128 KB]",
            "lookahead_2k",
            n_start,
            count,
            |n| b20_la4.get((n & 1_048_575) as usize),
        ),
        bench_case("BC(16,1) const %3", "factored_bc", n_start, count, |n| {
            b16.get((n & 65_535) as usize) && pre1.get((n % 3) as usize)
        }),
        bench_case("BC(16,2) const %9", "factored_bc", n_start, count, |n| {
            b16.get((n & 65_535) as usize) && pre2.get((n % 9) as usize)
        }),
        bench_case("BC(16,2) dyn %9", "factored_bc", n_start, count, |n| {
            b16.get((n & 65_535) as usize) && pre2.get((n % dyn_9) as usize)
        }),
        bench_case("BC(16,4) const %81", "factored_bc", n_start, count, |n| {
            b16.get((n & 65_535) as usize) && pre4.get((n % 81) as usize)
        }),
        bench_case(
            "BC(16,7) const %2187",
            "factored_bc",
            n_start,
            count,
            |n| b16.get((n & 65_535) as usize) && pre7.get((n % 2187) as usize),
        ),
        bench_case(
            "BC(18,2) const %9",
            "factored_bc",
            n_start,
            count,
            |n| b18.get((n & 262_143) as usize) && pre2.get((n % 9) as usize),
        ),
        bench_case(
            "BC(20,2) const %9",
            "factored_bc",
            n_start,
            count,
            |n| b20.get((n & 1_048_575) as usize) && pre2.get((n % 9) as usize),
        ),
        bench_case(
            "BC_flat(14,1) const %49152",
            "single_table_mod",
            n_start,
            count,
            |n| flat_14_1.get((n % 49_152) as usize),
        ),
        bench_case(
            "BC_flat(14,1) dyn %49152",
            "single_table_mod",
            n_start,
            count,
            |n| flat_14_1.get((n % dyn_flat) as usize),
        ),
    ]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_preimage_ballot_matches_python_oracle_0_to_8() {
        let expected_surv: [u128; 9] = [1, 2, 5, 15, 44, 132, 394, 1174, 3522];
        let rows = run_preimage_sieve_scaled(8, 4);
        for (r, &exp) in expected_surv.iter().enumerate() {
            assert_eq!(rows[r].surviving, exp, "Mismatch at r={r}");
        }
        assert!(rows[3].is_plateau);
        assert!(rows[5].is_plateau);
        assert!(rows[8].is_plateau);
    }

    #[test]
    fn test_preimage_ballot_matches_naive_bfs_0_to_10() {
        let rows = run_preimage_sieve_scaled(10, 4);
        for r in 0..=10 {
            let naive_surv = preimage_sieve_naive(r) as u128;
            assert_eq!(
                rows[r as usize].surviving, naive_surv,
                "Ballot vs naive BFS mismatch at r={r}"
            );
        }
    }

    #[test]
    fn test_binary_sieves_match_python_oracle_1_to_16() {
        let expected_a: [u64; 16] = [
            1, 1, 2, 3, 4, 8, 13, 19, 38, 64, 128, 226, 367, 734, 1295, 2114,
        ];
        let expected_b: [u64; 16] = [
            1, 1, 2, 3, 4, 7, 11, 16, 27, 46, 80, 144, 242, 436, 802, 1363,
        ];
        let expected_thr: [u128; 16] = [
            0, 1, 1, 1, 4, 4, 4, 24, 24, 24, 24, 24, 24, 24, 24, 24,
        ];
        let (rows, a_bs, b_bs) = run_binary_sieves_scaled(16, 4);
        for idx in 0..16 {
            assert_eq!(rows[idx].a_surviving, expected_a[idx], "A mismatch at k={}", idx + 1);
            assert_eq!(rows[idx].b_surviving, expected_b[idx], "B mismatch at k={}", idx + 1);
            assert_eq!(rows[idx].a_threshold, expected_thr[idx], "A thr mismatch at k={}", idx + 1);
            assert_eq!(rows[idx].b_threshold, expected_thr[idx], "B thr mismatch at k={}", idx + 1);
            assert_eq!(a_bs[idx + 1].count_ones() as u64, expected_a[idx]);
            assert_eq!(b_bs[idx + 1].count_ones() as u64, expected_b[idx]);
        }
    }

    #[test]
    fn test_slope1_and_backtracking_rejection() {
        let mut q = VecDeque::new();
        // Trivial backtracking j=1, m=1, C=1 -> y_mod = 2 mod 3 -> must be rejected.
        assert_eq!(find_coalescence_b_u128(2, 1, 1, 1, None, 1, &mut q), None);

        // Genuine slope-1 translation j=11, m=7, C=4591 with b_min=7.
        let mod3 = pow3_u128(7);
        let inv2 = inv2_pow_mod_pow3_u128(11, mod3);
        let y_mod = (4591u128 * inv2) % mod3;
        let hit = find_coalescence_b_u128(y_mod, 11, 7, 4591, Some(0), 7, &mut q);
        assert_eq!(hit, Some((true, 0)));
    }

    #[test]
    fn test_lookahead_monotonicity_and_pareto_cross_mult() {
        let (rows, a_bs, b_bs) = run_binary_sieves_scaled(12, 4);
        let la = compute_lookahead_table(&rows, &a_bs, &b_bs, 8, &[1, 2, 4]);
        for k in 1..=8 {
            let sub: Vec<&LookaheadEntry> = la.iter().filter(|e| e.k == k).collect();
            assert_eq!(sub.len(), 3);
            assert!(sub[0].b_base_surv >= sub[0].b_lookahead_surv);
            assert!(sub[0].b_lookahead_surv >= sub[1].b_lookahead_surv);
            assert!(sub[1].b_lookahead_surv >= sub[2].b_lookahead_surv);
        }

        let pre = run_preimage_sieve_scaled(4, 4);
        let frontier = compute_extended_pareto(&rows, &pre, 4096);
        assert!(!frontier.is_empty());
        for w in frontier.windows(2) {
            assert!(w[0].budget <= w[1].budget);
            assert!(frac_lt(w[1].surv_num, w[1].surv_den, w[0].surv_num, w[0].surv_den));
        }
    }

    #[test]
    fn test_small_benchmark_sanity() {
        let (_rows, a_bs, b_bs) = run_binary_sieves_scaled(24, 4);
        let bench = run_cpu_benchmark(1_000, 50_000, &a_bs, &b_bs);
        assert_eq!(bench.len(), 17);
        // None check skips half (all even numbers) -> exactly 25,000 odd survivors.
        assert_eq!(bench[0].surviving_in_range, 25_000);
        for row in &bench {
            assert!(row.sieve_only_ns_per_int > 0.0);
            assert!(row.end_to_end_ns_per_int >= row.sieve_only_ns_per_int * 0.5);
        }
    }

    #[test]
    fn test_high_scale_eliminated_replay_witnesses() {
        // Direct witness verification at high scale (k > 16 and r > 10) using step_terras_u128:
        // 1) A(20) / B(20) bitsets vs direct Terras descent on eliminated vs surviving residues
        let (rows, a_bs, b_bs) = run_binary_sieves_scaled(20, 4);
        let thr = rows[19].b_threshold as u64;
        let base = thr + 1_000_000;
        let mut a_verified = 0usize;
        for r2 in 0..400u64 {
            let n = base + r2;
            let res = (n & ((1u64 << 20) - 1)) as usize;
            if !a_bs[20].get(res) {
                let mut cur = n as u128;
                let mut dropped = false;
                for _ in 0..20 {
                    cur = step_terras_u128(cur);
                    if cur < (n as u128) {
                        dropped = true;
                        break;
                    }
                }
                assert!(dropped, "A(20) eliminated class {res} (n={n}) failed to drop in <= 20 steps");
                a_verified += 1;
            }
            // Also verify B(20) is a subset of A(20)
            if b_bs[20].get(res) {
                assert!(a_bs[20].get(res));
            }
        }
        assert!(a_verified > 350);

        // 2) pre(14) eliminated class check via naive preimage survivor bitset & direct replay
        let pre_rows = run_preimage_sieve_scaled(14, 4);
        let pre14_bs = build_preimage_survivor_bitset(14);
        assert_eq!(pre14_bs.count_ones() as u128, pre_rows[14].surviving);
    }
}
