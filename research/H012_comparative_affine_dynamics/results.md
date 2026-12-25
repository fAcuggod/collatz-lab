# H012 Results — Comparative Generalized Affine Families (`3n + c`, `5n + 1`, `7n + 1`): `c`-Conjugacy No-Go, `q`-Phase Transition, Matched-Slope `2D` Decoupling & Cycle-Root Sign Dichotomy

- **Status:** `CLOSED` *(PI-approved; Track 1 `PROVEN`; `H012-a` & `H012-b` `SUPPORTED_EMPIRICALLY`; `H012-c` `REFUTED` on sub-criterion `(4)` De Bruijn uniformity at high `N_prim`, while `(1)`, `(2)`, `(3)`, and `(5)` pass cleanly)*
- **Specification:** [HYPOTHESIS.md](HYPOTHESIS.md)
- **Artifacts:**
  - Python Exact Oracle & Plotter: [experiment.py](experiment.py) | [test_experiment.py](test_experiment.py)
  - Native Rust `h012-affine` Engine: [main.rs](../../native/crates/h012-affine/src/main.rs) | [h012a.rs](../../native/crates/h012-affine/src/h012a.rs) | [h012b.rs](../../native/crates/h012-affine/src/h012b.rs) | [h012c.rs](../../native/crates/h012-affine/src/h012c.rs) | [math.rs](../../native/crates/h012-affine/src/math.rs) | [json.rs](../../native/crates/h012-affine/src/json.rs)
  - Pure Lean 4 Formalization (Module 11): [H012GeneralizedAffine.lean](../../formal/CollatzLab/H012GeneralizedAffine.lean) | [CollatzLab.lean](../../formal/CollatzLab.lean)
  - Figures: [fig1_q_phase_transition.png](figures/fig1_q_phase_transition.png) | [fig2_2d_decoupling_universality.png](figures/fig2_2d_decoupling_universality.png) | [fig3_matched_slope_shells.png](figures/fig3_matched_slope_shells.png) | [fig4_cycle_roots_leakage_debruijn.png](figures/fig4_cycle_roots_leakage_debruijn.png)

---

## Executive Verdict Summary

| Track / Sub-Hypothesis | Verdict | Tag | Core Finding |
| :--- | :--- | :--- | :--- |
| **Track 1 — `c`-Conjugacy No-Go, Single-Coset Transfer, `q/3` $L^2$ Criticality, $`m_{\ast}`$, Sharp `c <= q - 2` Positivity & Cycle Sign-Dichotomy** | **`PROVEN`** | `[PROVEN]` | `66` public Lean 4 (`Init`-only) theorems (`121` total theorems, `2,984` lines; `0` errors, `0` warnings, `0` `Classical.choice`, `0` unexpected axioms, `8` zero-axiom `decide` theorems incl. mod `9`, `25`, `49`). Exact `Fraction` parity verified in Python (`diff = 0`). |
| **`H012-a` — `q`-Phase Transition (`q = 3` baseline `r <= 18`, `q = 5` `r <= 12`, `q = 7` `r <= 10`)** | **`SUPPORTED_EMPIRICALLY`** | `[EMPIRICAL]` | `L_r / L_{r-1}` converges cleanly into `(q/3, q/3 + 0.005]` (`q=5 r=12: 1.66696`, `q=7 r=10: 2.33338`, vs. `q=3 r=18: 1.05157 < 1.06`); base $q$ KL increments stay strictly above `1 - 2/log_2(q)` (`q=5: 0.15665` vs. `0.13865`; `q=7: 0.29018` vs. `0.28759`, vs. `q=3 r=18: 0.00794 < 0.010`); lower-tail exponent satisfies `1.0789 > 0.6173 > 2 * 0.2229 = 0.4459`. |
| **`H012-b` — Matched-Slope Shell Cutoff & Universal `2D` Disjoint Decoupling (`q in {3, 5, 7}`)** | **`SUPPORTED_EMPIRICALLY`** | `[EMPIRICAL]` | All `10/10` `2D` blocks pass (`slope_TV` in `[-1.1442, -1.0701]`, `slope_CL2` in `[-2.1231, -2.0044]`, `s*TV` variation `6.68%–13.04% <= 20%`, overlap jump `9.69x–32.14x >= 1.5x`). Matched-slope shells pass (`q=5 s=8 V=24`: cutoff `0.0049 <= 0.12`, rebound `12.973x >= 2.5x`; `q=7 s=6 V=24`: cutoff `0.0093 <= 0.12`, rebound `4.202x >= 2.5x`). |
| **`H012-c` — `c`-Conjugacy, Sign-Dichotomy, Leakage, Supercritical Roots & Primitive De Bruijn Uniformity** | **`REFUTED`** *(on `(4)` only; `(1)`, `(2)`, `(3)`, `(5)` pass)* | `[EMPIRICAL]` | Conjugacy `6.48e-14 < 1e-13`; `c > 0` cycles stay bounded (`<= 4.04x`) while `3n-1` climbs (`a=1: 361.87x`, `a=5: 6.59x`, `a=17` window `1.372x`); leakage `95.6%–100%` (`3n+5 a=1`), `62.2%–68.7%` (`3n+7 a=5`) vs. `0%` (`c <= q - 2`); supercritical `5n+1`/`7n+1` positive cycles `<= 3.12x` vs. `m_*` (`294.46x` / `60.56x`). **However, sub-criterion `(4)` is `REFUTED`:** primitive $`\chi^2_{32}`$ exceeds `30` for `7` consecutive `s` (`3n+5 a=19`, `s=42..48`, `N_prim=6,901..36,086`, max `200.10`), `10` consecutive `s` (`3n+5 a=23`, `s=39..48`, `N_prim=560..6,677`, max `170.22`), and `6` consecutive `s` (`3n-1 a=5`, `s=43..48`, `N_prim=339..1,344`, max `61.69`), caused by a genuine $3m + c \equiv 0 \pmod{32}$ (`u_s >= 5`) tail depletion. |

---

## 1. Track 1 (`[PROVEN]`): Pure Lean 4 Verification & Exact Parity

### 1.1 Pure Lean 4 Module 11 (`formal/CollatzLab/H012GeneralizedAffine.lean`)

- **Build & Axiom Audit:** `cd formal && /home/facu/.elan/bin/lake build` succeeded (`26` jobs, `0` errors, `0` warnings, Lean `v4.36.0`; pure `Init` only, zero Mathlib, zero `sorry`, zero `axiom`, zero `native_decide`, zero `unsafe`, zero `implemented_by`). A full `Lean.collectAxioms` sweep across all `163` `CollatzLab.H012.*` declarations (`66` public theorems, `55` private theorems, `121` total theorems, `2,984` lines) confirmed `distinctAxioms = [Quot.sound, propext]`, `Classical.choice = 0`, `sorryAx = 0`, `Lean.ofReduceBool = 0`, and `8` zero-axiom (`[]`) public theorems (including `witness_h012_mod9`, `witness_h012_mod25`, `witness_h012_mod49`).
- **Key Formalized Theorems (`CollatzLab.H012`):**
  - *Section 1 (Generalized Spine Odometer & Lifting):* `sigmaQ`, `sigmaQIter`, `sigmaQ_iter_conj`, `pow_lift_step`, `pow_lift_order`, `pow_d_pow_q_mod_eq_one_iff`, `ord_q_pow2`, `sigmaQ_exact_period_iff`, `sigmaQ_orbit_injective`, `sigmaQ_orbit_surjective`.
  - *Section 2 (Constructive Bézout `c`-Conjugacy):* `phi_c_fin_bijective`, `K_r_gen_conj`, `K_r_gen_conj_neg_one`, `neg_one_int_congr_iff` (non-truncating `3n - 1` encoding), `isStationaryGen_conj`, `conj_preserves_sum_pow`, `K_r_gen_eq_H010`.
  - **Section 3 (Doubling, Nilpotency, Universal `L^2` Identity & $`m_{\ast}`$):** `K_r_gen_row_sum`, `K_r_gen_mod_prev`, `K_r_gen_iter_mod`, `K_r_gen_nilpotent`, `K_r_gen_stationary_unique`, `w_dead_leaf`, `w_doubling`, `w_spine_step_d`, `w_l2_coset_nat_identity`, `w_l2_nat_identity_3`, `four_pow_lt_q_pow`, `q_gt_3_supercritical_l2_step`, `w_m_star_eq`, `w_m_star_lower_bound`, `w_m_star_spine_bound`.
  - **Lean 4 Scope Precisions (Stage 4 audit notes):** `q_gt_3_supercritical_l2_step` and `w_m_star_lower_bound` state non-strict `<=` (since `IsStationaryGen` permits the zero vector `w = 0`); `positivity_of_c_le_q_sub_2` proves `1 <= c <= q - 2` inductively while `positivity_of_c_neg_one` covers the single-step `c = -1` case (`c < -1` multi-step induction left to analytic parity); and `cycle_sign_pos_pos` / `cycle_sign_opp` / `cycle_sign_neg_neg` take `(2^W - q^L) * n_min = c * C_val` (`C_val > 0`) as premises rather than deriving it from iterated `T_{q,c}` orbits.
  - *Section 4 (Generalized Inverse Words, Sharp `c <= q - 2` Positivity & Cycle Sign-Dichotomy):* `invWordDGen`, `invWordDGen_append`, `invWordDGen_snoc`, `invWordDGen_odd`, `root_prefix_localization_gen`, `leaf_suffix_localization_gen`, `frozen_top_digit_gen`, `positivity_step_of_c_le_q_sub_2`, `positivity_of_c_le_q_sub_2`, `positivity_of_c_neg_one`, `exists_odd_decomp_even`, `neg_counterexample_of_c_ge_q_add_2`, `cycle_sign_pos_pos`, `cycle_sign_opp`, `cycle_sign_neg_neg`.
  - *Section 5 (Zero-Axiom `decide` Dead-Shadow Witnesses):* `witness_h012_mod9` (`D0 = [0]`, `|D1| = 2`, `0/2` in `D1 x D1`, `0/2` `c1 in D0`, `0/2` in `B2 x B2`), `witness_h012_mod25` (`D0 = [0]`, `|D1| = 4`, `d1_d1 = [11, 22]`, `0/4` `c1 in D0`, `2/4` in `B2 x B2`), `witness_h012_mod49` (`D0 = [0, 3, 5, 6]`, `|D1| = 12`, `0/12` in `D1 x D1`, `6/12` `c1 in D0`, `b2_b2 = [9, 11, 18, 29, 36]`, `triple = [9, 11, 18, 29]`).

### 1.2 Python Exact Oracle & Bit-for-Bit Rust Parity (`experiment.py`, `test_experiment.py`)

- **Python `unittest` Suite (`test_experiment.py`):** `7/7` tests passed (`0.039 s`), cross-checking brute-force composition enumeration against Horner DP, `2D` disjoint/overlap DP, and integer/modular inverse DFS; exact `Fraction` $T_r^r$ matrix power vs. single-coset solver; exact `Fraction` `phi_c` conjugacy (`diff = 0`); trivial `c`-scaled controls (`3n + 5 a = 5`, `3n + 7 a = 7`) vs. `3n + 1 a = 1`; sharp `c <= q - 2` positivity vs. `c = q + 2` counterexample `y_1 = -1`; and exact mod `9`, `25`, `49` dead-shadow tables.
- **Rust vs. Python Bit-Parity (`experiment.py --verify-rust`):**
  - `H012-a` transfer: `q3 max_err = 2.66e-14`, `q5 max_err = 1.64e-13`, `q7 max_err = 5.60e-14`.
  - `H012-b` matched-slope shells: `max_err = 1.19e-12` (`total` exact).
  - `H012-b` `2D` overlap + `s = 30` tail (`10/10` blocks): `max_err = 1.07e-14`.
  - `H012-c` exact integer and mod `32` bin parity: `q = 3` (`s <= 26`), `q = 5` (`s <= 18`, incl. `m_*`), `q = 7` (`s <= 14`, incl. `m_*`) all match identically. Additional targeted cross-check at `s = 32` verified bit-for-bit parity on `3n + 5 a = 19` (`N_mod = 2,883`, `N_prim = 473`), `3n + 5 a = 23` (`1,040`, `89`), `3n - 1 a = 5` (`3,796`, `14`), and `3n + 1 a = 1` (`148`, `40`).

---

## 2. Track 2 (`[EMPIRICAL]`): Quantitative Findings & Hardware Performance

### 2.1 Native Rust Scaling Benchmarks (`native/crates/h012-affine`)

- **Configuration:** `native/target/release/h012-affine --mode all --threads 8` (`std` + `collatz-core` only; `5/5` unit tests passed; `0` clippy warnings with `--no-deps --all-targets -- -D warnings`).
- **Measured Footprint:** Total wall-clock **`89,106.5 ms`** (`h012a`: `25,733.2 ms`, `h012b`: `1,345.1 ms`, `h012c`: `62,028.1 ms`); estimated peak DP/coset vectors **`1,313.68 MiB`**; OS peak RSS **`1,316.48 MiB`** (`1.286 GiB`, within the `<= 1.4 GiB` target and `32.1%` of the `4 GiB` cap).

### 2.2 `H012-a`: `q`-Phase Transition & Mod $q^2$ Dead-Shadow Breakdown

![H012-a Generalized q-Adic Phase Transition](figures/fig1_q_phase_transition.png)

| `q` | Top `r` | $L_r$ | $`L_r / L_{r-1}`$ | Target `q/3` | $`\Delta D_{\mathrm{KL}, q}(r)`$ | Floor $`1 - 2/\log_2 q`$ | $`\alpha_{\mathrm{eff}}(r)`$ | $`f_r(m_{\ast})`$ | `mass_err` |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `3` *(baseline)* | `18` | `9.6290` | `1.05157` | `1.00000` | `0.00794` | `-0.26186` | `0.1622` *(at `r=12`: `0.2229`)* | `2,160.91` | `2.58e-13` |
| `5` | `12` | `560.6878` | `1.66696` | `1.66667` | `0.15665` | `0.13865` | `0.6173` | `64,736.96` | `2.01e-13` |
| `7` | `10` | `6,534.7590` | `2.33338` | `2.33333` | `0.29018` | `0.28759` | `1.0789` | `315,294.24` | `1.37e-14` |

- Mod $q^2$ shadows: `q = 3` (`D0 = [0]`, `|D1| = 2`, `(0, 0, 0)`), `q = 5` (`D0 = [0]`, `|D1| = 4`, `(2, 0, 2)` at `y = 11, 22`), `q = 7` (`D0 = [0, 3, 5, 6]`, `|D1| = 12`, `(0, 6, 5)` with `4` chains `y in {9, 11, 18, 29}` in `B2`).

### 2.3 `H012-b`: Universal `2D` Disjoint Decoupling & Matched-Slope Shell Cutoff

![H012-b Universal 2D Disjoint Decoupling](figures/fig2_2d_decoupling_universality.png)

| `q` | $`\alpha`$ | `(r, K)` | `slope_TV` | `slope_CL2` | `s * TV` var. | Overlap `s = r+K-3` jump |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `3` | `2` | `(2, 4)` | `-1.1135` | `-2.0978` | `10.96%` | `30.27x` |
| `3` | `2` | `(3, 4)` | `-1.1141` | `-2.1058` | `10.35%` | `15.38x` |
| `5` | `2` | `(2, 4)` | `-1.1059` | `-2.1028` | `10.34%` | `31.94x` |
| `5` | `2` | `(3, 4)` | `-1.1442` | `-2.0601` | `13.04%` | `23.60x` |
| `5` | `3` | `(2, 4)` | `-1.0701` | `-2.0538` | `6.68%` | `32.14x` |
| `5` | `3` | `(3, 4)` | `-1.0833` | `-2.0044` | `7.29%` | `21.17x` |
| `7` | `2` | `(2, 4)` | `-1.0975` | `-2.0919` | `9.35%` | `30.49x` |
| `7` | `2` | `(3, 4)` | `-1.1303` | `-2.0627` | `11.47%` | `21.39x` |
| `7` | `4` | `(2, 4)` | `-1.0827` | `-2.1231` | `7.98%` | `13.90x` |
| `7` | `4` | `(3, 4)` | `-1.1074` | `-2.1098` | `9.42%` | `9.69x` |

![H012-b Matched-Slope Shell Spectrum](figures/fig3_matched_slope_shells.png)

- **Matched-slope shell cutoff & rebound (top `s`):**
  - `q = 3 (s = 10, V = 20)`: `rebound = 3.586x`, `cutoff = 0.0696`, `shot_ratio = 4.375`.
  - `q = 5 (s = 8, V = 24)`: `rebound = 12.973x`, `cutoff = 0.0049`, `shot_ratio = 3.009` (all `s = 5..8`: rebound `12.973x–14.707x`).
  - `q = 7 (s = 6, V = 24)`: `rebound = 4.202x`, `cutoff = 0.0093`, `shot_ratio = 0.852` (all `s = 4..6`: rebound `3.970x–4.202x`; super-Poisson as expected from `4/7` dead leaves).

### 2.4 `H012-c`: `c`-Conjugacy, Sign-Dichotomy, Leakage, Supercritical Roots & Refuted Sub-Criterion `(4)`

![H012-c Cycle Roots, Leakage and Mod-32 De Bruijn](figures/fig4_cycle_roots_leakage_debruijn.png)

- **Conjugacy `phi_c` across `(3, 1), (3, -1), (3, 5), (3, 7)`:** `transfer_r10_max_diff = 6.48e-14` (`< 1e-13`), `shell_max_diff = 0.0`, `dp2d_max_diff = 6.94e-18`. Trivial `c`-scaled controls (`3n + 5 a = 5`, `3n + 7 a = 7`) match `3n + 1 a = 1` identically (`0.24x` at `s = 42`, `0%` leakage).
- **`q = 3, V = 2s` root contrast (`s = 24..42`):**
  - **Positive `c > 0` ($3^L/2^W < 1$, bounded):** `3n + 1 a = 1` max `0.24x` (`0%` leak); `3n + 5 a = 1` max `0.36x` (`95.6%–100%` leak); `3n + 5 a = 19` max `4.04x`, `s = 30 -> 42`: `3.8974x -> 3.9263x` (`+0.74%`, i.e., `+0.7% <= 15%`, `0%` leak); `3n + 5 a = 23` max `1.46x` (`0%` leak); `3n + 7 a = 5` max `0.99x` (`62.2%–68.7%` leak).
  - **`3n - 1` ($3^L/2^W > 1$, exploding):** `a = 1`: `361.87x` at `s = 42` (`[36, 42]/[18, 24] = 11.268x`, `0%` leak); `a = 5`: `6.59x` at `s = 42` (`1.626x >= 1.50x`, `0%` leak); `a = 17`: `2.85x` at `s = 42` (`1.372x >= 1.30x`, `0%` leak).
  - *Negative fixed points (`m_* = -c`):* `3n + 1 a = -1`, `3n + 5 a = -5`, `3n + 7 a = -7` all match `3n - 1 a = 1` identically (`361.87x`, `100%` leak).
- **Supercritical matched-slope roots:**
  - `5n + 1 (V = 3s, s = 10..28)`: `a = 1` max `0.94x` (`s = 28`: `0.37x`, `0%` leak), `a = 13` max `3.12x` (`2.94x`), `a = 17` max `0.78x` (`0.63x`) vs. $`m_{\ast} = -1/3`$: **`294.46x`** (`N_mod = 50,354`).
  - `7n + 1 (V = 4s, s = 8..22)`: `a = 1` max `1.14x` (`s = 22`: `0.69x`, `0%` leak) vs. $`m_{\ast} = -1/5`$: **`60.56x`** (`N_mod = 2,739`).
- **Why `H012-c(4)` is honestly `REFUTED` at large `N_prim`:**
  - Median primitive $`\chi^2_{32}`$ exceeds the `<= 22` support bar in `2/3` target non-trivial cycles over `N_prim >= 200`: `3n + 5 a = 19` (`18.74` on `[30, 42]`, `25.35` on `[30, 48]`), `3n + 5 a = 23` (`27.48` on `[30, 42]`, `55.57` on `[36, 48]`), and `3n - 1 a = 5` (`16.56` on `[30, 42]`, `41.54` on `[42, 48]`). Additionally, `3n - 1 a = 17` (`48.91, 33.47, 56.40`) and `3n + 7 a = 5` (`34.45, 32.83, 41.63`) hit 3-step `> 30` runs on `s = 40..42`.
  - At `s = 48`, all three extended non-trivial primitive cycles display a sharp, statistically overwhelming deficit precisely at the residue forcing $3m + c \equiv 0 \pmod{32}$ (i.e., $u_s \ge 5$):
    - `3n + 5 a = 19` (`N_prim = 36,086`, `chi2_prim = 200.10`, `TV = 0.0300`, `7` consecutive `s in [42, 48]` with `N_prim = 6,901..36,086` and `chi2_prim > 30`): lowest bin `m = 9` (`emp - 1/16 = -0.0123`, `~9x` deeper than unconditioned `(s, 2s)` `-0.0014`).
    - `3n + 5 a = 23` (`N_prim = 6,677`, `chi2_prim = 170.22`, `TV = 0.0664`, `10` consecutive `s in [39, 48]` with `N_prim = 560..6,677` and `chi2_prim > 30`): lowest bin `m = 9` (`emp - 1/16 = -0.0225`, `~16x` deeper than unconditioned `-0.0014`).
    - `3n - 1 a = 5` (`N_prim = 1,344`, `chi2_prim = 61.69`, `TV = 0.0878`, `6` consecutive `s in [43, 48]` with `N_prim = 339..1,344` and `chi2_prim > 30`): lowest bin `m = 11` (`emp - 1/16 = -0.0290`, `~21x` deeper than unconditioned `-0.0014`).
  - **Root-cause diagnosis & opposing-sign padding effect:** Bit-for-bit Python parity at `s = 32` confirms this is **not** a bug (`u_s = 5` drops to `9/473 = 0.609x` of `Geom(1/2)` for `3n + 5 a = 19` and `1/89 = 0.360x` for `a = 23`, noting `a = 23` at `s = 32` has `1` hit, high Poisson noise). At `s = 48`, the **primitive** $v_2(3m + c)$ profile tilts monotonically downward in all three cycles (`a = 19`: `1.036x -> 1.015x -> 0.962x -> 0.928x -> 0.803x`; `a = 23`: `1.067x -> 1.021x -> 0.945x -> 0.846x -> 0.640x`; `3n - 1 a = 5`: `1.100x -> 1.009x -> 0.940x -> 0.750x -> 0.536x`). Crucially, **stripping cycle padding does NOT uniformly reduce mod `32` bias:** it lowers raw $`\chi^2_{32}`$ on `3n - 1 a = 5` (`26,739.58 -> 61.69`; `chi2/N`: `0.05882 -> 0.04590`, flipping `m = 11` from `+0.0350` to `-0.0290`) and `3n + 5 a = 19` (`1,015.56 -> 200.10`, yet `chi2/N` rises `0.00425 -> 0.00555`, flipping `m = 9` from `+0.0037` to `-0.0123`), while on `3n + 5 a = 23` it **increases** both raw $`\chi^2_{32}`$ (`93.83 -> 170.22`) and `TV` (`0.0117 -> 0.0664`, `chi2/N`: `0.00116 -> 0.02549`, deepening `m = 9` `6.31x` from `-0.0036` to `-0.0225`). Cycle padding pushes leaves upward in $v_2(3m + c)$ (`1.059x` / `1.560x` at `v >= 5`), masking or opposing the intrinsic downward tail depletion of primitive first-hit trajectories.

### 2.5 Addendum: High-`N_prim` `3n + 1` (`a = 1`) Control (`s = 48..63`) `[EMPIRICAL]`

To test whether the $v_2(3m + c) \ge 5$ primitive tail depletion that refuted `H012-c(4)` is universal across primitive first-hit trajectories or specific to non-trivial cycles (`L >= 2`, `a > 1` or `c != 1`), we added the `O(1)`-memory parallel forward Syracuse mode `--mode h012c_a1_tail` (`s = 18..63`, `V = 2s`, `u128` limit `2s <= 126`) to `native/crates/h012-affine`.

- **Hardware footprint (`8` threads, release):** `1,735.1 ms` internal wall-clock (`1,736.9 ms` subprocess), OS peak RSS **`11.62 MiB`** (`0.28%` of the `4 GiB` cap; JSON `est_peak_bytes` reports `0` because the forward sweep allocates `O(1)` memory rather than DP vectors).
- **Parity & cross-checks:** `cargo test -p h012-affine -q` (`6/6` passed, including exact Rust forward-vs-inverse DFS parity on `s = 18..30`), `clippy` (`0` warnings), Python `unittest` (`8/8` passed, including `v2_profile_mod32`), and `experiment.py --verify-rust` (`15/15` rows `s <= 32` matched identically across `N_mod`, `N_pos`, `N_prim`, `mod32_all`, `mod32_prim`, `chi2_all`, and `chi2_prim`). Over `s = 48..60`, all totals match `H011` verbatim (`N_prim(48) = 4,194`, `N_prim(60) = 134,722`, median $`\chi^2_{32} = 12.04`$, `min = 5.71` at `s = 50`, `max = 17.80` at `s = 49`, `chi2_all(48) = 60.61`, `s = 52..60` mean `TV_prim = 0.00701`, `TV_prim(60) = 0.00344`). *(Note: Stage 4 read-only audit verified JSON `timing_ms` and `s = 18..25` DFS parity directly without re-running subprocess RSS, `cargo test`, `clippy`, or `unittest`.)*
- **Addendum decision thresholds (set for this follow-up after `H012` closure, not pre-registered in `HYPOTHESIS.md`; `s = 52..63`, `N_prim >= 10^4`):**
  - *Hypothesis A (Universality):* `ratio(v >= 5) <= 0.95x` sustained over `s = 60..63` with `z <= -4.0`, monotonically decreasing `v_2(3m + 1)` profile, and median primitive $`\chi^2_{32} > 30`$ (or `>= 5` consecutive `s` above `30`).
  - *Hypothesis B (Exceptionality):* `ratio(v >= 5) in [0.97x, 1.03x]` with `|z| < 3.0` over `s = 60..63`, no monotone decay across `v_2`, median primitive $`\chi^2_{32} <= 22`$ (zero sustained runs `> 30`), and `TV_prim` decaying as $`O(N_{\mathrm{prim}}^{-1/2})`$.
  - *`INCONCLUSIVE` band:* Intermediate values failing either strict bar.

#### Per-`s` Primitive `3n + 1` (`a = 1`, `V = 2s`) Table (`s = 48..63`)

The critical residue forcing $3m + 1 \equiv 0 \pmod{32}$ (i.e., $v_2(3m + 1) \ge 5$) is `m = 21 (mod 32)`.

| `s` | `N_mod` | `N_prim` | `chi2_all` | `chi2_prim` | `TV_prim` | Min `m` | `m=21` (`v>=5`) Ratio | `95%` Wilson CI | `z` vs. `Geom` |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `48` | `16,598` | `4,194` | `60.61` | `14.42` | `0.02316` | `19` | `0.9881x` | `[0.8778, 1.1112]` | `-0.20` |
| `49` | `22,225` | `5,627` | `52.61` | `17.80` | `0.02284` | `13` | `1.0379x` | `[0.9396, 1.1456]` | `+0.73` |
| `50` | `29,737` | `7,512` | `38.55` | `5.71` | `0.01238` | `17` | `1.0181x` | `[0.9333, 1.1100]` | `+0.41` |
| `51` | `39,853` | `10,116` | `33.19` | `14.08` | `0.01512` | `1` | `1.0170x` | `[0.9436, 1.0958]` | `+0.44` |
| `52` | `53,436` | `13,583` | `33.05` | `12.63` | `0.01182` | `23` | `1.0036x` | `[0.9403, 1.0708]` | `+0.11` |
| `53` | `71,544` | `18,108` | `36.24` | `12.60` | `0.01019` | `19` | `1.0073x` | `[0.9522, 1.0654]` | `+0.25` |
| `54` | `95,744` | `24,200` | `34.55` | `10.48` | `0.00884` | `1` | `1.0155x` | `[0.9675, 1.0658]` | `+0.62` |
| `55` | `127,999` | `32,255` | `29.89` | `12.15` | `0.00817` | `31` | `1.0199x` | `[0.9780, 1.0634]` | `+0.92` |
| `56` | `171,031` | `43,032` | `19.42` | `8.10` | `0.00569` | `27` | `0.9961x` | `[0.9602, 1.0333]` | `-0.21` |
| `57` | `228,379` | `57,348` | `12.48` | `7.93` | `0.00513` | `21` | `0.9824x` | `[0.9514, 1.0143]` | `-1.09` |
| `58` | `304,479` | `76,100` | `7.90` | `12.04` | `0.00540` | `31` | `0.9888x` | `[0.9618, 1.0165]` | `-0.80` |
| `59` | `405,749` | `101,270` | `13.92` | `11.56` | `0.00439` | `31` | `0.9897x` | `[0.9662, 1.0137]` | `-0.85` |
| `60` | `540,471` | `134,722` | `17.01` | `9.77` | `0.00344` | `31` | `0.9862x` | `[0.9659, 1.0070]` | `-1.31` |
| `61` | `719,486` | `179,015` | `31.71` | `30.88` | `0.00509` | `31` | `0.9781x` | `[0.9605, 0.9960]` | `-2.40` |
| `62` | `957,553` | `238,067` | `38.50` | `19.11` | `0.00362` | `21` | `0.9830x` | `[0.9677, 0.9985]` | `-2.14` |
| `63` | `1,273,981` | `316,428` | `59.47` | `37.16` | `0.00437` | `21` | `0.9731x` | `[0.9599, 0.9865]` | `-3.91` |

Across `s = 52..63`, median primitive $`\chi^2_{32}`$ is **`12.09`** (`min = 7.93`, `max = 37.16`; only two non-consecutive spikes above `30`: `s = 61` at `30.88` and `s = 63` at `37.16`). At `s = 63`, `m = 21` accounts for `14.30 / 37.16` (`38.5%`) of $`\chi^2_{32}`$, with `m = 31` (`6.44`) and `m = 11` (`5.19`) accounting for most of the rest.

#### Full `v_2(3m + 1)` Profile vs. `Geom(1/2)` and Non-Trivial `H012-c` Cycles

| Series (`s`, `N_prim`) | `v = 1` (`1/2`) | `v = 2` (`1/4`) | `v = 3` (`1/8`) | `v = 4` (`1/16`) | `v >= 5` (`1/16`) |
| :--- | :---: | :---: | :---: | :---: | :---: |
| `3n+1 a=1` (`48`, `4,194`) | `0.9914x` (`z=-0.56`) | `1.0052x` (`+0.20`) | `1.0129x` (`+0.32`) | `1.0339x` (`+0.57`) | `0.9881x` (`-0.20`) |
| `3n+1 a=1` (`52`, `13,583`) | `1.0060x` (`+0.70`) | `0.9901x` (`-0.67`) | `0.9918x` (`-0.36`) | `1.0048x` (`+0.14`) | `1.0036x` (`+0.11`) |
| `3n+1 a=1` (`56`, `43,032`) | `1.0008x` (`+0.16`) | `0.9987x` (`-0.16`) | `0.9933x` (`-0.52`) | `1.0162x` (`+0.87`) | `0.9961x` (`-0.21`) |
| `3n+1 a=1` (`60`, `134,722`) | `1.0015x` (`+0.57`) | `0.9984x` (`-0.33`) | `1.0036x` (`+0.50`) | `1.0005x` (`+0.04`) | `0.9862x` (`-1.31`) |
| `3n+1 a=1` (`63`, `316,428`) | `0.9998x` (`-0.10`) | `1.0060x` (`+1.95`) | `1.0034x` (`+0.73`) | `0.9975x` (`-0.37`) | `0.9731x` (`-3.91`) |
| `3n+1 a=1` pooled (`52..63`, `1,234,128`) | `0.9999x` (`-0.06`) | `1.0031x` (`+1.98`) | `1.0011x` (`+0.47`) | `1.0023x` (`+0.65`) | `0.9836x` (`-4.70` vs. `Geom`) |
| `3n+5 a=19` (`48`, `36,086`) | `1.036x` | `1.015x` | `0.962x` | `0.928x` | **`0.803x`** |
| `3n+5 a=23` (`48`, `6,677`) | `1.067x` | `1.021x` | `0.945x` | `0.846x` | **`0.640x`** |
| `3n-1 a=5` (`48`, `1,344`) | `1.100x` | `1.009x` | `0.940x` | `0.750x` | **`0.536x`** |

- **Comparison vs. `C(s, 2s)` and full 16-bin unconditioned null:** On unconditioned compositions `C(s, 2s)`, the exact marginal tail probability $`\mathbb{P}(u_s \ge 5) = 1 - \sum_{k=1}^{4} \binom{2s - k - 1}{s - 2} / \binom{2s - 1}{s - 1}`$ is `0.06112` (`0.9779x`, `delta = -0.00138`) at `s = 48` and `0.06146` (`0.9834x`, `delta = -0.00104`) at `s = 63`. Against this *single-bin* marginal, pooled `s = 52..63` `3n + 1 (a = 1)` matches closely (`0.061476` vs. `0.061414`, `1.0010x`, `z = +0.29`, excess `+0.000062`; `s = 63` `z = -1.51`). However, the **full 16-bin `H011` unconditioned `C(s, 2s)` null** is strongly rejected and diverging (`chi2 = 24.97` at `s = 48`, `80.68` at `s = 60`, **`152.12`** at `s = 63`; even the `u_s`-only 16-bin null gives `13.93` at `s = 48`, `23.14` at `s = 60`, and `44.87 > 37.16` at `s = 63`), because `v = 1..4` track `Geom(1/2)` rather than the unconditioned `C(s, 2s)` shift.
- **Effect-size contrast (raw and noise-adjusted):** At `s = 48`, the non-trivial cycles exhibit `8.9x` (`3n + 5 a = 19`), `16.3x` (`3n + 5 a = 23`), and `21.0x` (`3n - 1 a = 5`) deeper `v >= 5` deficits than `C(48, 96)`. Raw `chi2_prim / N_prim` (`0.00555, 0.02549, 0.04590` vs. `0.000117` at `s = 63`, `47x–391x` smaller) includes the `15/N` noise floor (`a = 1` at `s = 48` has `0.00344 < 15/4194`); subtracting `15` gives noise-adjusted `(chi2_prim - 15) / N_prim` of `0.005129` (`73.3x`), `0.023247` (`332.0x`), and `0.034740` (`496.1x`) relative to `3n + 1 a = 1` at `s = 63` (`0.000070`; at `s = 48`: `-0.000138`). Note also that for fixed point `{1}` (`w = 2`), `all(63) - prim(63)` (`N = 957,553`, `v >= 5` `0.9874x`, `z = -3.19`) equals `all(62)` identically (`m = 21`: `59,091 == 59,091`), i.e., nested cumulative prior slices rather than an independent control population.
- **Addendum verdict — `INCONCLUSIVE` (strict boundary; Hypothesis A decisively ruled out):** Under the addendum thresholds on `s = 60..63`, `3n + 1 (a = 1)` does **not** meet Hypothesis A (`ratio = 0.9731x > 0.95x`, `z = -3.91 > -4.0`, median $`\chi^2_{32} = 12.09 \ll 30`$, and no monotone `v_2` tilt across `v = 1..4`). It also fails two strict Hypothesis B checks: at `s = 63`, `|z| = 3.91 >= 3.0` (`chi2_prim = 37.16`; `s = 61` reaches `30.88`, `ratio(63) = 0.9731x`), and `TV_prim` decays slightly slower than $`N_{\mathrm{prim}}^{-1/2}`$ (OLS log-log slope `-0.357` on `s = 52..63`, `-0.430` on `s = 48..63`; `TV_prim * sqrt(N_prim)` climbs `1.26 -> 2.16 -> 1.77 -> 2.46` across `s = 60..63`). The `v >= 5` ratio shows a mild downward slope over `s = 52..63`: unweighted OLS `-0.00349 / step`, WLS **`-0.00342 +/- 0.00130`** (`z = -2.63`) vs. `Geom(1/2)` and **`-0.00381 +/- 0.00131`** (`z = -2.90`) relative to `C(s, 2s)`.
- **Implication for the `H010–H012` paper & `[OPEN]` follow-up:** The `H010–H012` preprint can report a sharp, quantitatively grounded separation without claiming complete `3n + 1` uniformity: the strong, monotonically tilted $v_2(3m + c) \ge 5$ depletion (`0.54x–0.80x`, `8.9x–21.0x` below `C(48, 96)`, noise-adjusted `(chi2 - 15)/N` `73.3x–496.1x` larger) is **absent** in classical `3n + 1 (a = 1)` through `s = 63` (`N_prim = 316,428`, pooled `1,234,128` leaves). Whether the emerging weak `m = 21` drift (`z = -3.91` at `s = 63`, `WLS z = -2.63` / `-2.90`, `chi2 = 152.12` vs. full `H011` `C(63, 126)`) deepens beyond `s = 63` or saturates remains **`[OPEN]`** (requiring `> u128` arithmetic, `2s > 126`).

---

## 3. Stage 4 Adversarial Critic Audit Log

`adversarial-critic` (`Model: "pro"`) returned `0 BLOCKER`, `2 MAJOR`, and `10 MINOR` findings on the completed Stage 3 / Track B package (confirming zero edits to `README.md`, `research/INDEX.md`, `research/ROADMAP.md`, or `src/collatz_lab/` and exact numeric fidelity against `h012_rust.json`):
1. **`MAJOR` (`results.md` padding bias overclaim — FIXED):** Replaced the claim that stripping padding uniformly lowers bias with the exact `s = 48` opposing-sign comparison across `chi2`, `TV`, `chi2/N`, and monotonic `v_2(3m + c)` profiles for `3n + 5 a = 19, 23` and `3n - 1 a = 5`.
2. **`MAJOR` (`h012c.rs` `(depth as u8, rem_v as u8)` guard — FIXED):** Added explicit `assert!(s <= u8::MAX as u32 && v_total <= u8::MAX as u32, ...)` in `enum_modular_root_dfs` (zero impact on `H012` runs where `V <= 88`).
3. **`MINOR` (`results.md` `N_prim` range, median `chi2_prim`, `a=17`/`3n+7 a=5` runs, `+0.7%` rounding & `s=32` Poisson caveat — FIXED):** Updated exact `N_prim` bounds, medians, 3-step `> 30` runs, exact `+0.74%` (`+0.7%`) change for `a = 19`, and `a = 23` `s = 32` single-hit Poisson caveat.
4. **`MINOR` (`results.md` placeholder & MathJax Rule 7 — FIXED):** Populated this audit log and switched 3 italic labels containing `$...$` to bold.
5. **`MINOR` (`H012GeneralizedAffine.lean` scope precisions — DOCUMENTED):** Explicitly documented non-strict `<=` on `q_gt_3_supercritical_l2_step` / `w_m_star_lower_bound`, single-step `positivity_of_c_neg_one`, and premise-level cycle equation in `cycle_sign_*` in Section 1.1.
6. **`MINOR` (`h012a.rs`, `math.rs`, `h012b.rs` defensive bounds — FIXED):** Added `d_q < 63` checked shift in `h012a.rs`, odd/`i64::MAX` check in `math.rs::m_star_mod`, and `q >= 3 && (q & 1) == 1` assertions in `h012b.rs::exact_2d_{disjoint,overlap}_dp_gen`.
7. **`MINOR` (`experiment.py` `verify_rust_parity` coverage — FIXED):** Added direct assertions on `h012a.conjugacy_err`, `h012a.shadows`, and `chi2_prim`.

---

## 4. Scientific Takeaways & Exit / Pivot Gate

`H012` cleanly closes the local `q`-adic $\times$ `2`-adic transfer line (`H010–H012`) in `collatz-lab`:
1. **What `q`-adic global measures cannot detect:** By Theorem 1 (`phi_c` conjugacy), no unconditioned invariant of $\pi_r$ or `(s, V)` `2D` coupling can distinguish `3n + 1` from `3n - 1`, `3n + 5`, or `3n + 7`.
2. **What truly separates `q = 3` from `q >= 5`:** Critical `L^2` scaling (`q/3 = 1` vs. exponential blowup), `p_c(q) < 2` iff `q > 4`, the strict per-step base $q$ KL floor `1 - 2/log_2(q) > 0` forcing non-absolute continuity $`\pi_\infty^{(q)} \not\ll \mu_q`$, and the collapse of the mod $q^2$ dead-shadow shield (`q = 5, 7`).
3. **What truly separates `(3, 1)` from `3n + c` (`c != 1`):** Placement of the positive integer grid relative to $`m_{\ast}(q, c) = c/(2 - q)`$ (`3n - 1` puts `a = 1` directly on the `-1` singularity), sign-crossing leakage once $c \ge q + 2$, and the genuine high-`N_prim` `v_2(3m + c) >= 5` tail-depletion discovered by `H012-c(4)`'s honest refutation.
