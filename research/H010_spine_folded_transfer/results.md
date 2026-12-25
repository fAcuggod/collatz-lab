# H010 Results — 3-Adic Spine-Folded Syracuse Transfer Law, Critical $L^2$ Energy Growth & Nilpotent Inverse Subtrees

- **Status:** `CLOSED` *(PI-approved)*
- **Specification:** [HYPOTHESIS.md](HYPOTHESIS.md)
- **Artifacts:**
  - Python Exact Oracle & Plotter: [experiment.py](experiment.py) | [test_experiment.py](test_experiment.py)
  - Native Rust `h010-transfer` Engine: [lib.rs](../../native/crates/h010-transfer/src/lib.rs) | [main.rs](../../native/crates/h010-transfer/src/main.rs)
  - Machine Outputs: [results_summary.json](results_summary.json) | [native_results.json](native_results.json)
  - Pure Lean 4 Formalization (Module 9): [H010SpineTransfer.lean](../../formal/CollatzLab/H010SpineTransfer.lean) | [formal/README.md](../../formal/README.md)
  - Figure: [h010_spine_folded_transfer.png](figures/h010_spine_folded_transfer.png)

---

## Executive Verdict Summary

| Track / Sub-Hypothesis | Verdict | Tag | Core Finding |
| :--- | :--- | :--- | :--- |
| **Track 1 — Spine-Folded Cyclic Law, `r`-Nilpotency, $L^2$ Identity & Mod-`9` Shield** | **`PROVEN`** | `[PROVEN]` | `61` public Lean 4 (`Init`-only) theorems verified (`0` errors, `0` warnings, zero `Classical.choice`); dense $`K_r`$ `r`-step nilpotency ($r = 1..4$) and exact `Fraction` $L^2$ growth ($r = 1..6$, $`L_1 = 5/3, L_2 = 15/7, \Delta L_2 = 10/21`$) match `100%`. |
| **`H010-a` — Sub-Exponential Lower-Tail Protection ($r = 1..18$)** | **`SUPPORTED_EMPIRICALLY`** | `[EMPIRICAL]` | $`\alpha_{\mathrm{eff}}(r)`$ drops monotonically from `0.570157` (`r = 2`) to `0.162241` (`r = 18`, `< 0.17`); log-space power fit $`r^{-0.814}`$ beats exponential $`3^{-0.074 r}`$ by `2.62x` RMSE (`>= 1.5x`); sliding slope decelerates `0.09226 -> 0.04085` (ratio `0.4428 < 0.70`). |
| **`H010-b` — Linear-Order $L^2$ Drift & $L \log L$ KL Regularity ($r = 1..18$)** | **`SUPPORTED_EMPIRICALLY`** | `[EMPIRICAL]` | $`\Delta L_r`$ stays in `[0.461575, 0.472233]` for `r = 3..18` (`[0.461575, 0.476190]` for `r = 2..18`, $`L_{18} = 9.629001`$) with shrinking positive concavity $`\Delta^2 L_r: +7.81 \times 10^{-4} \to +4.13 \times 10^{-4}`$ (`r = 11..18`); $`r \cdot \Delta D_{\mathrm{KL}}(r)`$ decays monotonically `0.2970 -> 0.1429` (`< 0.15`), while $`D_{\mathrm{KL}}(18) = 1.067599`$ trits. |
| **`H010-c` — Deterministic Inverse Subtrees at Nilpotent Horizon $k = r$ ($X \le 2^{32}$)** | **`SUPPORTED_EMPIRICALLY`** | `[EMPIRICAL]` | At $`X = 2^{32}`$, $`\Delta_1(4,4) = 6.932 \times 10^{-7}`$, $`\Delta_1(6,6) = 3.483 \times 10^{-5}`$, $`\Delta_1(8,8) = 7.279 \times 10^{-4}`$, $`\Delta_1(10,10) = 7.749 \times 10^{-3}`$; absorption $`\alpha_{\mathrm{abs}}(2^{32}, 10) = 1.677 \times 10^{-5}`$; `-1` spike & $L^2$ ratios lie in `[0.99995, 1.00000]` for $r \le 8$. |

---

## 1. Track 1 (`[PROVEN]`): Exact Oracle, Rust Parity & Pure Lean 4 Formalization

### 1.1 Exact Python Verification & High-Precision Rust Parity

- **Dense Kernel Nilpotency ($r = 1..4$, [experiment.py](experiment.py)):** Constructed $`T_r = K_r / D_r`$ directly from modular congruence counts (`D_r = 4^(3^(r-1)) - 1`), confirming exact row sums `1`, strict non-collapse at step $r - 1$ for $r \ge 2$, and exact $`\mu_0 T_r^r = \pi_r`$ for every basis vector $\mu_0$ at step $r$.
- **Exact `Fraction` Backward Solver ($r = 1..6$):** Confirmed `63 * pi_2 = [0, 8, 16, 0, 11, 4, 0, 2, 22]`, exact rational energies $L_1 = 5/3$, $L_2 = 15/7$, $\Delta L_2 = 10/21$, exact cross-term $`L_r - L_{r-1}`$ across $r = 1..6$, and strict inequality $\pi_r(3^r - 1) > \frac{4}{3} 2^{-r}$ for $`r \in \{2..6\}`$ (equality $2/3$ at $r = 1$).
- **Mod-`9` Anti-Correlation:** Exhaustively verified across all $y \in [0, 80]$ (`5, 7 mod 9`) and aligned with [inverse.py](../../src/collatz_lab/tree/inverse.py) (`first_syracuse_child`, `iter_syracuse_children`, `is_dead_leaf`): `(c1(y) mod 9, c2(y) mod 9)` always lies in `{(1, 5), (4, 8), (7, 2)}`.
- **Python `Decimal(prec=50)` & Window Parity (`test_experiment.py`):**
  - Across $r = 1..10$, Rust `f64` backward sweep + Neumaier–Kahan matches `Decimal(50)` within `max_density_rel_err = 1.688e-16`, `max_L_err = 8.882e-16`, `max_L3_root_err = 6.661e-16`, and `max_KL_err = 8.882e-16`.
  - Across all `12` deterministic `(exp, r, k)` runs for $`X \in \{2^{16}, 2^{18}, 2^{20}\}`$, $`r \in \{4, 6\}`$, $`k \in \{r, r + 2\}`$, Rust integer counts (`unabsorbed_total`, `absorbed_total`, `count_minus_one`) match exact Python `step_syracuse` counts `100%` (`l1_diff < 1e-12`).
- **Runtime Error Certificates in Rust ($r = 1..18$, [native_results.json](native_results.json)):** At $r = 18$, `sum_err = 0.0`, `marginal_max_err = 5.082e-21`, and `l2_identity_err = 2.776e-16` (`peak_ram_est_bytes = 1,377,495,072`, `1.283 GiB`, `32.1%` of `4 GiB` cap; total runtime `113.47 s` on `8` threads).

### 1.2 Pure Lean 4 Formalization (`formal/CollatzLab/H010SpineTransfer.lean`)

- **Build & Axiom Audit:** `~/.elan/bin/lake --dir formal build` succeeded (`22` jobs, `0` errors, `0` warnings; pure `Init` only, zero `sorry`/`axiom`/`native_decide`/`unsafe`/`implemented_by`, zero `Classical.choice`). (Scope note: `K_r` nilpotency, uniqueness, and cleared-denominator `Nat` $L^2$ identity are proved directly in `Init`; projective stationarity `IsStationary (r - 1) (marginal w r)` for `r >= 2` is checked in Python/Rust rather than formalized as a cross-level inductive isomorphism.)
- **`61` Public Verified Theorems (`#print axioms`, plus `36` `private` lemmas):**
  - `5` axiom-free (`[]`) `decide` witnesses: `witness_h010_r1`, `witness_h010_r2`, `witness_h010_nilpotency_r2`, `witness_h010_l2_growth`, `witness_h010_mod9`.
  - `56` general theorems (`[propext, Quot.sound]`): odometer laws (`sigma_iter_conj`, `pow4_three_pow_mod`, `sigma_period_mod`, `sigma_exact_period_iff`, `sigma_orbit_injective`, `sigma_orbit_surjective`), branch laws (`c0_mul2_eq`, `c0_mul4_eq_sigma`, `c0_minus_one_mod`), finite kernel `K_r` (`ord3_pow2`, `K_r_mod_prev`, `K_r_row_sum`, `K_r_nilpotent`, `K_r_nilpotent_stationary`, `K_r_stationary_unique`), stationary identities (`w_dead_leaf`, `w_mul2_eq`, `w_spine_step`, `w_l2_nat_identity`, `w_l2_full_nat_identity`, `w_minus_one_lower_bound`, `w_minus_one_strict`), mod-`9` shield (`mod9_dead_shadow_anticorrelation`), and `IsStationary` certificates (`w1_isStationary`, `w2_isStationary`) — all `61` public theorems are indexed in [formal/README.md](../../formal/README.md).

---

## 2. Track 2 (`[EMPIRICAL]`): Quantitative Findings (`r = 1..18` & `X <= 2^32`)

![H010 Spine-Folded Transfer Diagnostic](figures/h010_spine_folded_transfer.png)

### 2.1 `H010-a` & `H010-b` — Spine-Folded Transfer Scaling (`r = 1..18`, Rust `1.283 GiB` Peak, `33.18 s`)

| $r$ | $`m_r = \min_{3 \nmid y} 3^r \pi_r(y)`$ | $`\alpha_{\mathrm{eff}}(r)`$ | $`\max 3^r\pi_r / (3/2)^r`$ | $L_r$ | $`\Delta L_r`$ | $`\Delta^2 L_r`$ | $`D_{\mathrm{KL}}(\pi_r \parallel U_r)`$ | $`r \cdot \Delta D_{\mathrm{KL}}(r)`$ | $`\lvert \Delta L_r - \Delta_{\mathrm{dir}} \rvert`$ |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `1` | `1.000000e+00` | `0.000000` | `1.333333` | `1.666667` | `0.666667` | `0.000e+00` | `0.420620` | `0.420620` | `1.11e-16` |
| `2` | `2.857143e-01` | `0.570157` | `1.396825` | `2.142857` | `0.476190` | `-1.905e-01` | `0.573824` | `0.306409` | `1.11e-16` |
| `4` | `1.449161e-01` | `0.439555` | `1.435761` | `3.068646` | `0.464214` | `+2.640e-03` | `0.750016` | `0.296995` | `1.11e-16` |
| `6` | `9.039252e-02` | `0.364641` | `1.450929` | `4.000330` | `0.466169` | `+6.538e-04` | `0.851120` | `0.268647` | `1.67e-16` |
| `8` | `7.506679e-02` | `0.294619` | `1.456746` | `4.931742` | `0.465921` | `+4.297e-04` | `0.918165` | `0.244074` | `7.22e-16` |
| `10` | `6.087649e-02` | `0.254768` | `1.459757` | `5.865789` | `0.467387` | `+7.283e-04` | `0.966175` | `0.221671` | `5.55e-17` |
| `12` | `5.291504e-02` | `0.222938` | `1.461263` | `6.802899` | `0.468941` | `+7.727e-04` | `1.002010` | `0.200098` | `5.55e-16` |
| `14` | `4.691719e-02` | `0.198911` | `1.461845` | `7.742768` | `0.470254` | `+6.394e-04` | `1.029417` | `0.179492` | `5.00e-16` |
| `16` | `4.292888e-02` | `0.179102` | `1.462063` | `8.684948` | `0.471352` | `+5.239e-04` | `1.050755` | `0.160364` | `1.28e-15` |
| `17` | `4.175043e-02` | `0.170057` | `1.462123` | `9.156768` | `0.471820` | `+4.685e-04` | `1.059662` | `0.151409` | `1.11e-16` |
| `18` | `4.042418e-02` | **`0.162241`** | `1.462159` | **`9.629001`** | `0.472233` | **`+4.133e-04`** | **`1.067599`** | **`0.142868`** | `2.78e-16` |

- **Lower-tail power-law dominance (`H010-a`):** Over $r = 4..18$, $\log m_r$ fits a power law $r^{-0.81389}$ (`RMSE = 0.04093`) versus exponential $3^{-0.07386 r}$ (`RMSE = 0.10727`), giving `RMSE_E / RMSE_P = 2.6205 >= 1.5`, while the sliding decay rate drops from `s(6, 11) = 0.09226` to `s(12, 18) = 0.04085` (ratio `0.4428 < 0.70`).
- **Critical $L^2$ drift vs. $L \log L$ regularity (`H010-b`):** At $r = 18$, $`L_{18} = 9.629001`$. The `r`-th root of the unnormalized $L^3$ moment, `L3_root` = $`(3^{-r} \sum_y (3^r \pi_r(y))^3)^{1/r}`$, decays monotonically `3.00000 -> 1.48387` toward its asymptotic minus-1 lower bound `(4/3)^{3/r} * 9/8 -> 9/8 = 1.125` (Theorem 2(2), which gives `>= 1.18025` at `r = 18`). Meanwhile $`\Delta^2 L_r`$ peaks at `r = 11` (`+7.812e-4`) and falls monotonically to `+4.133e-4` at $r = 18$, and $`r \cdot \Delta D_{\mathrm{KL}}(r)`$ declines smoothly from `0.296995` (`r = 4`) to `0.142868` (`r = 18`, conditional unit-sector KL $`D_{\mathrm{KL}}^{\times}(18) = 0.698529`$ trits), strongly supporting finite $`D_{\mathrm{KL}}`$ / $L \log L$ regularity of $`\pi_\infty`$ on $`\mathbb{Z}_3`$ despite $L_r \to \infty$.

### 2.2 `H010-c` — Deterministic `[X, 3X)` Inverse Subtrees at Nilpotent Horizon $k = r$ (`80.30 s`)

| Scale $X$ | `(r, k)` | $`\alpha_{\mathrm{abs}}(X, k)`$ | $`\Delta_1(r, k; X)`$ | `-1` Ratio | $L^2$ Ratio | `min_y` Ratio |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $2^{18}$ | `(4, 4)` | `2.403e-04` | `2.171e-03` | `0.999369` | `0.999663` | `0.993845` |
| $2^{22}$ | `(6, 6)` | `1.798e-04` | `5.699e-03` | `0.999275` | `0.999875` | `0.975037` |
| $2^{26}$ | `(8, 8)` | `9.049e-05` | `1.079e-02` | `0.999325` | `1.000075` | `1.155328` |
| $2^{30}$ | `(8, 8)` | `1.189e-05` | `1.848e-03` | `0.999884` | `1.000000` | `1.035171` |
| $2^{30}$ | `(10, 10)` | `4.406e-05` | `1.701e-02` | `0.999500` | `1.000243` | `1.082278` |
| $2^{32}$ | **`(4, 4)`** | `5.262e-08` | **`6.932e-07`** | `1.000000` | `1.000000` | `0.999999` |
| $2^{32}$ | **`(6, 6)`** | `7.548e-07` | **`3.483e-05`** | `0.999995` | `0.999999` | `0.999876` |
| $2^{32}$ | **`(8, 8)`** | `4.201e-06` | **`7.279e-04`** | `0.999953` | `0.999999` | `1.014427` |
| $2^{32}$ | **`(10, 10)`** | `1.677e-05` | **`7.749e-03`** | `0.999773` | `1.000045` | `1.053567` |
| $2^{32}$ (ctrl) | `(6, 8)` | `4.201e-06` | `1.740e-04` | `0.999967` | `0.999994` | `1.001346` |
| $2^{32}$ (ctrl) | `(10, 12)` | `5.220e-05` | `1.533e-02` | `0.999363` | `1.000230` | `1.062864` |

- At the exact nilpotent horizon $k = r$, where Markov mixing error is identically `0`, deterministic inverse subtrees in `[X, 3X)` track $\pi_r$ cleanly down to `6.93e-7` (`r=4`), `3.48e-5` (`r=6`), `7.28e-4` (`r=8`), and `7.75e-3` (`r=10`) by $X = 2^{32}$. The $k = r + 2$ controls confirm that taking two extra Syracuse steps shifts convergence curves upward by consuming ~4 additional bits of $X$ without introducing systematic bias (`-1` and $L^2$ ratios remain within `[0.99936, 1.00023]`).

---

## 3. Five-Criteria Situational Control & Go vs. Pivot Recommendation

| Control Criterion | Observed `H010` Outcome | Status |
| :--- | :--- | :--- |
| **1. Falsifiability** | All `3` pre-registered quantitative sub-hypotheses (`H010-a`, `H010-b`, `H010-c`) passed their strict non-circular thresholds cleanly. | **GREEN** |
| **2. Real Novelty** | Established spine-folded $O(3^{r-1})$ transfer, `r`-step nilpotency, exact $\Delta L_r$ cross-term identity, $p_c$, mod-`9` shield, and nilpotent-horizon `[X, 3X)` convergence. | **GREEN** |
| **3. Lean 4 `Init`-Only** | `61` public theorems compiled (`0` errors/warnings, zero `Classical.choice`, zero `sorry`/`axiom`/`native_decide`), grounded directly in integer kernel $K_r$. | **GREEN** |
| **4. Rust Scalability** | `h010-transfer` hit $r = 18$ in `1.283 GiB` RAM (`33.18 s`) and $X = 2^{32}$ in `80.30 s` (`113.47 s` total, `<= 8` threads), `Decimal(50)` parity `< 9e-16`. | **GREEN** |
| **5. Exit / Pivot Gate** | `H010` closes cleanly: `pi_r` has sub-exponential minimum protection (`~ r^-0.81`) and shrinking KL increments (`L log L`-compatible), leaving **deterministic 2-adic/3-adic inverse-word correlation** as the natural next question for queued **`H011`**. | **READY TO CLOSE / QUEUE `H011`** |

---

## 4. Stage 4 Adversarial Audit & Resolutions

`adversarial-critic` (`Model: "pro"`, `046de561-618f-4aef-a74f-4317c1ab20dc`) audited all `H010` files and reported **`0 BLOCKER`**, **`4 MAJOR`**, and **`4 MINOR`** findings, all resolved and re-verified:

| Finding | Severity | Resolution Applied |
| :--- | :--- | :--- |
| False `L3_root` limit (`3^(2/3)/2` vs `9/8 = 1.125`) in `results.md` | `MAJOR` | Corrected `results.md` Section 2.1 to state `L3_root` (`r`-th root of the unnormalized $L^3$ moment) decays toward the exact `-1` lower bound `9/8 = 1.125` (`>= 1.18025` at `r = 18`). |
| `Delta L_r` range `[0.461575, 0.472233]` vs `Delta L_2 = 0.476190` | `MAJOR` | Clarified `r = 3..18` (`[0.461575, 0.472233]`) vs `r = 2..18` (`[0.461575, 0.476190]`) in Executive Verdict Summary. |
| Lean theorem count (`50` vs `61` public) & missing entries in `formal/README.md` | `MAJOR` | Updated `results.md` to `61` public theorems (`5` `decide` + `56` general, plus `36` `private`) and indexed all `61` theorems in `formal/README.md` Module 9 & `#print axioms`. |
| GitHub CommonMark + MathJax violations (Rules 5, 6, 8, 9) | `MAJOR` | Wrapped multi-underscore inline math in `` $`...`$ ``, replaced parallel-bar backticks in tables with `\parallel`, fixed double closing parentheses, and removed hyphens touching `$` across `HYPOTHESIS.md`, `results.md`, `ROADMAP.md`, and `formal/README.md`. |
| Peak RAM `1.38 GiB` vs `1.283 GiB` (`1.377 GB`) in `HYPOTHESIS.md` | `MINOR` | Corrected `1.38 GiB` -> `1.283 GiB` (`1.377 GB`, `32.1%` of `4 GiB`) in `HYPOTHESIS.md`. |
| Dead branch `if False else []`, `r=4,10` monotonicity & `L3_root` parity in Python | `MINOR` | Removed dead branch, added `r=4,10` monotonicity + `L3_root` parity in `experiment.py`, and added `evaluate_hypotheses` + `L3_root` assertions in `test_experiment.py`. |
| Lean `marginal w r` cross-level stationarity scope & `collatz-core` clippy lint | `MINOR` | Explicitly documented projective consistency scope in `results.md` Section 1.2; `cargo clippy -p h010-transfer --all-targets --no-deps -- -D warnings` passes (`0` warnings), while pre-existing `collatz-core/src/lib.rs:96` remains untouched outside `H010` scope. |
