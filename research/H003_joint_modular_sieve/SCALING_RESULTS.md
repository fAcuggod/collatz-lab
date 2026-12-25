# H003 Native Rust Scaling Results (`mod 3^20`, `mod 2^24`, Lookahead & CPU Benchmark)

- **Status:** `CLOSED` (PI-approved; Fast-Track scaling under [Workflow v2](../WORKFLOW.md))
- **Base Study:** [HYPOTHESIS.md](HYPOTHESIS.md) | [results.md](results.md)
- **Native Crates:** `native/crates/collatz-core` | `native/crates/h003-sieve` (`std`-only zero-dependency Rust, `<= 8` threads)
- **Structured Output & Plot:** `native_results.json` | [plot_rust_scaling.py](plot_rust_scaling.py) | [h003_rust_scaling.png](figures/h003_rust_scaling.png)

---

## 1. Exact `pre(r)` Plateau Theorem & Scaling to `r = 20` (`3.49B` Classes)

### 1.1 Exact Algebraic Proof `[PROVEN]`

At $j = 0$, a pure inverse word $w$ with $b$ occurrences of $U_1$ and $a$ occurrences of $U_0$ ($L = a + b$) yields $n' = (2^{a+b} n - D_w) / 3^b$. For $b \ge 1$, strict contraction ($2^{a+b} < 3^b$) holds up to

```math
a_{\max}(b) = \max\big\{a \in \mathbb{Z}_{\ge 0} : 2^{a+b} < 3^b\big\} = \lfloor b \log_2(3/2) \rfloor.
```

Suppose $w$ is a **minimal** contracting word of weight $r \ge 2$ (no proper prefix of weight $1 \le b' < r$ contracts). Then $w$ must end in $U_1$, so its prefix immediately before the final $U_1$ has counts $(a, r - 1)$ and must **not** contract: $2^{a + r - 1} > 3^{r - 1}$, forcing $`a > a_{\max}(r - 1)`$. Since $3/2 < 2$, consecutive thresholds satisfy $`a_{\max}(r) - a_{\max}(r - 1) \in \{0, 1\}`$, yielding two exact cases:

1. **Plateau Case — when $`a_{\max}(r) = a_{\max}(r - 1)`$:** No integer $a$ satisfies $`a_{\max}(r - 1) < a \le a_{\max}(r)`$. Hence **zero** minimal contracting words of weight $r$ exist, and $`S_{\mathrm{pre}}(r) = S_{\mathrm{pre}}(r - 1)`$ identically (`r = 3, 5, 8, 10, 13, 15, 17, 20`).
2. **Active Drop Case — when $`a_{\max}(r) = a_{\max}(r - 1) + 1`$:** Then $`a = a_{\max}(r)`$ is uniquely pinned, and minimal contracting words correspond to valid binary ballot words ($`a_{\max}(r)`$ zeros and $r$ ones) ending in $1$ whose proper prefixes $(a', b')$ satisfy $2^{a'+b'} > 3^{b'}$. Moreover, because $`D_w \equiv 2^{L - L_t} D_{w_{\le t}} \pmod{3^{b_t}}`$ and $\gcd(2, 3) = 1$, $2^L s \equiv D_w \pmod{3^r}$ forces every intermediate $y_t \in \mathbb{Z}$ and $`y_{t-1} \equiv 2 \pmod 3`$ at each $U_1$ step automatically.

### 1.2 Exact Table `pre(0..20)` (`[EMPIRICAL]`, `0.20s` total in Rust)

| `r` | `a_max` | Type | Modulus `3^r` | Surviving Classes | Surviving (%) | New Eliminated at `r` | Active Bitset RAM |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `0` | `0` | Base | `1` | `1` | `100.000000%` | `0` | `0.00 MB` |
| `1` | `0` | Drop | `3` | `2` | `66.666667%` | `1` | `0.00 MB` |
| `2` | `1` | Drop | `9` | `5` | `55.555556%` | `1` | `0.00 MB` |
| `3` | `1` | Plateau | `27` | `15` | `55.555556%` | `0` | `0.00 MB` |
| `4` | `2` | Drop | `81` | `44` | `54.320988%` | `1` | `0.00 MB` |
| `5` | `2` | Plateau | `243` | `132` | `54.320988%` | `0` | `0.00 MB` |
| `6` | `3` | Drop | `729` | `394` | `54.046639%` | `2` | `0.00 MB` |
| `7` | `4` | Drop | `2,187` | `1,174` | `53.680841%` | `8` | `0.00 MB` |
| `8` | `4` | Plateau | `6,561` | `3,522` | `53.680841%` | `0` | `0.00 MB` |
| `10` | `5` | Plateau | `59,049` | `31,614` | `53.538587%` | `0` | `0.00 MB` |
| `12` | `7` | Drop | `531,441` | `283,552` | `53.355311%` | `602` | `0.06 MB` |
| `14` | `8` | Drop | `4,782,969` | `2,549,470` | `53.303084%` | `2,498` | `0.57 MB` |
| `16` | `9` | Drop | `43,046,721` | `22,932,911` | `53.274467%` | `12,319` | `5.13 MB` |
| `18` | `10` | Drop | `387,420,489` | `206,331,440` | `53.257751%` | `64,759` | `46.18 MB` |
| `19` | `11` | Drop | `1,162,261,467` | `618,640,408` | `53.227301%` | `353,912` | `138.55 MB` |
| `20` | `11` | Plateau | `3,486,784,401` | `1,855,921,224` | `53.227301%` | `0` | `0.00 MB` |

- **Empirical asymptote status (`[OPEN]`):** `S_pre(r)` continues decreasing slowly at active drops (`53.6808%` at `r = 7, 8` down to **`53.227301%`** at `r = 19, 20`, a `-0.4535 pp` drift across `13` powers), so `r = 7, 8` was not a permanent asymptote; the true limit as $r \to \infty$ remains `[OPEN]` (bounded below by `1/3` `[PROVEN]`).

---

## 2. Parallel Binary Sieves `A(k)` vs `B(k)` (`k <= 24`), Lookahead & Extended Pareto

### 2.1 Binary Sieves (`k = 16..24`, computed in `59.3 ms`)

| `k` | `2^k` | `A(k)` Surv. (%) | `B(k)` Surv. (%) | `A` `thr` | `B` `thr` | `B` `slope1` | Rel. Reduction `B` vs `A` |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `16` | `65,536` | `2,114` (`3.2257%`) | `1,363` (`2.0798%`) | `24` | `24` | `0` | `-35.53%` |
| `18` | `262,144` | `7,495` (`2.8591%`) | `4,600` (`1.7548%`) | `24` | `24` | `0` | `-38.63%` |
| `20` | `1,048,576` | `27,328` (`2.6062%`) | `15,870` (`1.5135%`) | `24` | `24` | `0` | `-41.93%` |
| `22` | `4,194,304` | `93,222` (`2.2226%`) | `52,176` (`1.2440%`) | `24` | `24` | `0` | **`-44.03%`** |
| `23` | `8,388,608` | `168,807` (`2.0123%`) | `97,978` (`1.1680%`) | `24` | **`27`** | `0` | `-41.96%` |
| `24` | `16,777,216` | `286,581` (`1.7082%`) | `172,868` (`1.0304%`) | `24` | **`27`** | `0` | `-39.68%` |

- Across all `16,777,216` classes at `k = 24`, `B(k)` yields `970,480` strict contractions and **`0` slope-1 eliminations**, jumping in threshold from `24` to **`27`** at `k = 23`.

### 2.2 Bottom-Up Lookahead ($`\Delta \in \{1, 2, 4\}`$) & Extended `{A, B, C, BC}` Frontier

- **Bottom-up lookahead (`[EMPIRICAL]`):** Lifting by $`\Delta \in \{1, 2, 4\}`$ bits yields `0.00%` extra pruning on `B(8)`, `B(12)`, and `B(16)`, `-0.11%` on `B(18)` (`4,600 -> 4,595`), and `-0.15%` on `B(20)` (`15,870 -> 15,846`). Crucially, lookahead at `(k, delta)` inherits the deeper threshold `B_thr(k + delta)` (rising to **`eff_thr = 27`** at `(20, 4)`).
- **Extended `{A, B, C, BC}` Pareto Frontier (`M <= 2^24 = 16,777,216`, `35` points):** Every single Pareto-optimal point from `M = 768` (`BC(8, 1)`) through `M = 12,582,912` (`BC(22, 1)` = **`0.82932%`**, `thr = 24`) selects **`r*(M) in {1, 2}`**. Note: coupled `D(k, r)` is **not** evaluated beyond $`M = 65\,536`$, so this extended frontier covers `{A, B, C, BC}` only.

![H003 Rust Scaling](figures/h003_rust_scaling.png)

---

## 3. Single-Thread CPU Wall-Clock Benchmark (`N = 100,000,000` integers, `20`-bit start `n >= 1,000,000`)

Measured with `black_box(n_start)` / `black_box(count)` hoisted outside the inner loop, `1` warmup pass, and `3`-trial median timing (checking inductive convergence for `B`/`BC` assuming `[1, n_start - 1]` already verified, vs direct stopping time for `A`/`None`):

| Regime / Table | Surviving in `100M` | Sieve Only (`ns/int`) | End-to-End Verify (`ns/int`) | Speedup vs `None` |
| :--- | :---: | :---: | :---: | :---: |
| `None (odd step check)` | `50,000,000` (`50.000%`) | `0.19` | `6.48` | `1.00x` |
| `A(16) [8 KB]` | `3,225,711` (`3.226%`) | `0.76` | `3.78` | `1.71x` |
| `A(20) [128 KB]` | `2,606,178` (`2.606%`) | `0.75` | `3.35` | `1.93x` |
| `B(16) [8 KB]` | `2,079,772` (`2.080%`) | `0.77` | `2.70` | `2.40x` |
| `B(20) [128 KB]` | `1,513,471` (`1.513%`) | `0.75` | `2.29` | `2.83x` |
| `B(20)+LA4 [128 KB]` | `1,511,186` (`1.511%`) | `0.75` | `2.31` | `2.81x` |
| `BC(16, 1) const %3` | `1,386,516` (`1.387%`) | `0.95` | `2.09` | `3.10x` |
| `BC(16, 2) const %9` | `1,155,429` (`1.155%`) | `0.96` | `2.01` | `3.22x` |
| `BC(16, 2) dyn %9` | `1,155,429` (`1.155%`) | `0.74` | `2.06` | `3.15x` |
| `BC(16, 7) const %2187` | `1,116,443` (`1.116%`) | `0.99` | `2.04` | `3.18x` |
| **`BC(20, 2) const %9`** | **`840,814` (`0.841%`)** | `0.89` | **`1.69`** | **`3.83x`** |
| `BC_flat(14, 1) const %49152` | `1,774,090` (`1.774%`) | `1.33` | `2.69` | `2.41x` |
| `BC_flat(14, 1) dyn %49152` | `1,774,090` (`1.774%`) | `4.45` | `6.02` | `1.08x` |

- **Hardware takeaway:** Factored short-circuit **`BC(20, 2)`** (`128 KB` + `2 bytes`) wins outright at **`1.69 ns/int`** (**`3.83x` speedup**), because `98.49%` of integers are rejected by a single L2 bitmask (`& 1048575`) and `% 9` executes on only `1.51%` of inputs. In contrast, `BC_flat(14, 1)` executes `% 49152` on `100%` of inputs, degrading to `6.02 ns/int` with a dynamic divisor (`3.56x` slower than `BC(20, 2)`), while pushing ternary depth past `r = 2` (`BC(16, 7)`) makes end-to-end verification slightly *slower* than `BC(16, 2)` (`2.04` vs `2.01 ns/int`). *(Note: sequential verification could replace random `% 49152` with a wrap-around counter, so `BC_flat` measures stateless/random-access lookup cost; `20`-bit start leaves high-bit `u128` excursion overhead unmeasured.)*

---

## 4. Stage 4 Adversarial Critic Audit & Resolutions

| # | Critic Finding | Resolution |
| :---: | :--- | :--- |
| 1 | `pre(r)` Plateau Theorem, ballot DFS & `std::thread::scope` | Verified sound (`PASS`). |
| 2 | Per-iteration `black_box` created a `~0.80 ns` loop floor & lacked warmup | Moved `black_box(n_start)`/`black_box(count)` outside loops, added warmup trial, re-ran benchmark (`None` sieve `0.80 -> 0.19 ns`). |
| 3 | Clarify inductive vs direct benchmark semantics, `20`-bit start, `B(16)+LA4` zero gain, sequential `%` | Documented caveats explicitly and upgraded benchmark lookahead row to active `B(20)+LA4` (`1,513,471 -> 1,511,186`). |
| 4 | Extended Pareto omitted `D(k, r)` past `M > 65,536` | Qualified frontier explicitly as `{A, B, C, BC}`-only in code, figure, and Section 2.2. |
| 5 | `main.rs` took `max` threshold over `take(20)` & high-scale replay gap | Changed to full `bin_rows.iter().map(...)` and added `test_high_scale_eliminated_replay_witnesses` (`k = 20`, `r = 14`). |
| 6 | Remove `unsafe get_unchecked`, assert bitset slice bounds, tighten `checked_shl`/`r <= 39` | Removed `unsafe` in `collatz-core`, added slice/overflow guards, passed `11/11` release tests. |
| 7 | `S_pre(20) = 53.2273%` is not an asymptote & plot title phrasing | Updated `plot_rust_scaling.py` inset title and documented `S_pre` asymptotic limit as `[OPEN]`. |

---

## 5. Exact Reproduction Commands

```bash
cargo test --manifest-path native/Cargo.toml --release
cargo build --manifest-path native/Cargo.toml --release --bin h003-sieve
native/target/release/h003-sieve --threads 8 --max-r 20 --max-k 24 --bench-n 100000000 --json research/H003_joint_modular_sieve/native_results.json
MPLCONFIGDIR=/tmp/matplotlib PYTHONPATH=src python3 research/H003_joint_modular_sieve/plot_rust_scaling.py
```

- Verified suites after final code edits: **`11/11` Rust release tests** (`4` `collatz-core`, `7` `h003-sieve`) + **`76/76` Python tests** (`44` core, `14` `H001`, `8` `H002`, `10` `H003`).
