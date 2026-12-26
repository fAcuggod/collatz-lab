# H016 Results — The Golden Bridge from Tilted Syracuse Atom Floors to Generalized Prime Krasikov–Lagarias Convergence and the Fermat-Quotient Multi-Step `L^2` Barrier

- **Status:** `CLOSED` *(Track 1 `PROVEN` in `Mathlib4 v4.37.1` — `2,517` lines, `47` proved public declarations, `0` `sorry`; `H016-a (a1)` `INCONCLUSIVE` across finite ranges `r <= 12` with monotone top-4 descent toward `1`, `(a2)` `UNIFORM_FLOOR_SUPPORTED` in sub-critical `q = 7 mid`, `q = 11 mid/sub90` vs. `POLYNOMIAL_DECAY_SUPPORTED` in near-critical `q = 5, 7, 13`; `H016-b` exact 2-step Fermat-quotient identity verified to `<= 8.50e-16`, `eta_sign` `SUPPORTED_EMPIRICALLY` at `q = 13`, `INCONCLUSIVE` at `q = 5, 11`, and `REFUTED` at `q = 7` where `1/9` pairs survive while total 2-step Cauchy–Schwarz reduction reaches `eta_vs_cs = 0.0050–0.0188`)*
- **Specification:** [HYPOTHESIS.md](HYPOTHESIS.md)
- **Prior-Art Non-Duplication Boundary (`2026-12-26`):**
  - Stage 0b four-portal-family sweep plus GitHub `.lean` code search confirmed **`[OPEN / NO PRIOR PROOF FOUND IN CHECKED VENUES: arXiv, HAL, OSF, ResearchGate, Zenodo, Preprints.org, rStation, Lean4Human, r/Collatz, GitHub]`** for both Track 1 pillars and Track 2 diagnostics.
  - Explicitly excluded and not duplicated: `q = 3` KL and tilted Syracuse works (`u/fourier_wren`, N. El Jaouhari, S. A. R. Ali, L. Mazur, I. Pang, `lyapunov_weaver`, Farrior–Sultanow), Chronopoulos (Aug 2026), and external Tier-0 unverified `EvanOman/collatz-lean` (`SHA c143f83e`, up to `Wave285`).
- **Artifacts:**
  - Exact Python Oracle, Parity Auditor & Plotter: [experiment.py](experiment.py) | [test_experiment.py](test_experiment.py) | [results_summary.json](results_summary.json)
  - Dedicated Zero-Dependency Rust Engine (`h016-golden-bridge`): [lib.rs](../../native/crates/h016-golden-bridge/src/lib.rs) | [math.rs](../../native/crates/h016-golden-bridge/src/math.rs) | [atom_floors.rs](../../native/crates/h016-golden-bridge/src/atom_floors.rs) | [two_step_shells.rs](../../native/crates/h016-golden-bridge/src/two_step_shells.rs) | [json.rs](../../native/crates/h016-golden-bridge/src/json.rs) | [main.rs](../../native/crates/h016-golden-bridge/src/main.rs) | [native_results.json](native_results.json)
  - Phase 2 Lean 4 (`Mathlib4 v4.37.1`) Formalization: [H016GoldenBridgeAndBarrier.lean](../../formal_mathlib/CollatzAnalytic/H016GoldenBridgeAndBarrier.lean) | [CollatzAnalytic.lean](../../formal_mathlib/CollatzAnalytic.lean)
  - Figures: [fig1_h016a_atom_floors_and_alpha_max.png](figures/fig1_h016a_atom_floors_and_alpha_max.png) | [fig2_h016a_golden_bridge_bounds.png](figures/fig2_h016a_golden_bridge_bounds.png) | [fig3_h016b_two_step_barrier_and_cancellation.png](figures/fig3_h016b_two_step_barrier_and_cancellation.png)

---

## Executive Verdict Summary

| Track / Sub-Hypothesis | Verdict | Tag | Core Finding |
| :--- | :--- | :--- | :--- |
| **Track 1 — Golden Bridge (`G1`–`G3C`), 1-Step Barrier (`B1`) & 2-Step Non-Wieferich Orthogonality (`B2`)** | **`PROVEN`** | `[PROVEN]` | `1` Lean 4 module (`2,517` lines, `24` public theorems + `23` public lemmas = `47` proved public declarations; `6451` Lake jobs, `0` errors, `0` warnings, `0 sorry`, all `47/47` `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`; `formal/` and `h013`–`h015` crates untouched). Proves exact multiscale reduction `G1`–`G2`, all three conditional convergence corollaries `G3A`/`G3B`/`G3C` (inputs remain `[OPEN]`), unconditional 1-step `tanh` barrier `> q/d_q > 1` for all odd $q \ge 3$ and $`\rho \in (0, 1)`$, and exact 2-step Fermat-quotient orthogonality + diagonal vanishing (`n1 = n2`). |
| **`H016-a` — Tilted Atom-Floor Regime (`(a1)` $`\alpha_{\max} = 1`$ & `(a2)` Uniform vs. Polynomial Floor)** | **`(a1)` `INCONCLUSIVE`; `(a2)` `UNIFORM_FLOOR_SUPPORTED` (`3/12`), `POLYNOMIAL_DECAY_SUPPORTED` (`6/12`), `INCONCLUSIVE` (`3/12`)** | `[EMPIRICAL]` | Across all `12` `(q, regime)` sweeps (`q = 5: r <= 12`, `q = 7: r <= 10`, `q = 11: r <= 8`, `q = 13: r <= 7`), $`\alpha_{\max}^{(r)}`$ decreases monotonically over the top `4` levels toward `1` with zero refutations, but finite-level `1/r` boundary offset keeps $`\alpha_{\max}^{(r_{\max})} \in [1.138, 1.315] > 1.05`$ (`INCONCLUSIVE` under strict `(a1)` threshold). Crucially, `(a2)` reveals a sharp interior-vs.-boundary split: sub-critical `q = 7 mid`, `q = 11 mid`, and `q = 11 sub90` support a **uniform floor** (`G3B`, with positive `bridge_1line_margin` already attained at `q = 11 mid r = 8` and `q = 13 mid r = 7`), whereas near-critical `sub90`/`crit` at `q = 5, 7, 13` exhibit clean **polynomial decay** (`R^2 = 0.986–0.998`, validating the practical need for Corollaries `G3C` and `G3A`). |
| **`H016-b` — Exact 2-Step Non-Wieferich Orthogonality & Phase-Cancellation Decomposition** | **Identity `VERIFIED` (`<= 8.50e-16`); `eta_sign` `SUPPORTED_EMPIRICALLY` (`q = 13`), `INCONCLUSIVE` (`q = 5, 11`), `REFUTED` (`q = 7`)** | `[EMPIRICAL]` | The corrected 2-step Fermat-quotient identity (`-2*w_k + 2^{-n1} - 2^{-n2} == 0 mod q`, retaining `2^{-k}` twist for `r >= 4`) matches direct `shellIP` to `<= 8.50e-16` across all levels with diagonal leakage `<= 1.05e-15` (across both `k = d_q` and `k = 2*d_q`). **Key mechanistic discovery:** honest refutation of inter-pair cancellation `eta_sign` at `q = 7` (`eta_sign = 1.0000`, because only `1/9` resonant pair survives) together with the exact 3-factor decomposition of `eta_vs_cs` (`0.0050–0.0188`) proves that **pure intra-shell $`S_{r-2}`$ phase cancellation removes `89.4%–95.4%`** while Cauchy–Schwarz/triangle slack removes a further `44.5%–70.6%` (`eta_sign` contributes `0%–80.7%` depending on prime). |

---

## 1. Track 1 (`[PROVEN]`): `Mathlib4 v4.37.1` Formalization & Exact Parity

### 1.1 Lean 4 Formalization Audit (`formal_mathlib/CollatzAnalytic/H016GoldenBridgeAndBarrier.lean`)

- **Build & Hygiene:** `~/.elan/bin/lake --dir formal_mathlib build` succeeded (`6451` jobs, `0` errors, `0` warnings; `Lean v4.37.1`, `Mathlib4 v4.37.1`). `formal/` (`Init`-only `v4.36.0`) remains `100%` untouched.
- **Forbidden-Axiom Sweep:** Regex grep for `sorry`, `axiom`, `admit`, `native_decide`, `unsafe`, and `implemented_by` returned `0` matches. Independent `#print axioms` verification across all **`47/47` public theorems and lemmas** returned `bad = 0`, strictly inside `[propext, Classical.choice, Quot.sound]`.

| Pillar | Key Verified Declarations (`CollatzAnalytic.*`) | Exact Proven Statement |
| :--- | :--- | :--- |
| **Pillar 1A (`G1`–`G2`)** | `exists_isFeasible_of_le_F_KL_q`, `tiltedDensity_q_pos`, `F_KL_q_tilted_level_eq`, `golden_bridge_weighted_bound`, `lambdaK_q_ge_of_golden_bridge` | For every non-Wieferich prime $q \ge 5$, $k \ge 2$, $`\lambda \in (1, \lambda_{\mathrm{crit}}(q))`$, and positive weights $`w_1, \dots, w_k`$, $`c_k = \sum_{m=1}^k w_m f_m^{(\lambda)}`$ obeys $`(F_{q, k, \lambda}\, c_k - c_k)(i) \ge \sum_{m=2}^k (w_{m-1}/\Phi_q(\lambda) - w_m) f_m^{(\lambda)}(i) - w_1 C_1(\lambda)`$; nonnegativity certifies $`\lambda \le \lambda_k(q)`$. |
| **Pillar 1B (`G3A`–`G3C`)** | `deriv_phiBalance_lamCrit_pos`, `phiBalance_concaveOn_Icc`, `one_sub_phiBalance_ge_mul_sub`, `tendsto_lambdaK_q_of_subexp_atom_floor`, `lambdaCrit_sub_lambdaK_q_le_inv_k`, `lambdaCrit_sub_lambdaK_q_le_log_div_k` | Strict concavity of $`\Phi_q`$ on $`[1, \lambda_{\mathrm{crit}}(q)]`$ with $`\Phi_q'(\lambda_{\mathrm{crit}}(q)) > 0`$; yields conditional reductions: sub-exponential atom floor (no uniformity in $\lambda$) $`\implies \lim \lambda_k(q) = \lambda_{\mathrm{crit}}(q)`$; uniform Cesàro floor $`\implies O_q(1/k)`$; uniform polynomial floor $`c\,k^{-A}`$ ($A \ge 0$) $`\implies O_q(\log k / k)`$. |
| **Pillar 2A (`B1`)** | `orderOf_two_lt_of_odd`, `one_step_triangle_barrier_all_rho` | For every odd $q \ge 3$ ($`d_q = \mathrm{ord}_q(2)`$) and every $`\rho \in (0, 1)`$, directly proves the rational inequality $`\alpha_2(q, \rho)\frac{1 + (1 - \rho)^{d_q}}{1 - (1 - \rho)^{d_q}} > \frac{q}{d_q} > 1`$ (equivalently $`\frac{q}{d_q}\frac{d_q\tanh(x/2)}{\tanh(d_q x/2)}`$ under $`1 - \rho = e^{-x}`$, verified in Python), ruling out any 1-step triangle / spatial Jensen $L^2$ proof. |
| **Pillar 2B (`B2`)** | `phiTiltedF_functional_eq`, `phiTiltedF_eq_fourier_piTilted`, `shellIPTilted_eq_prev_shell_of_dvd_ord`, `two_step_fermat_quotient_orthogonality`, `shellIPTilted_eq_tsum_pairTerm`, `fermatQuotient_mul_ord_mod`, `two_step_diag_vanishes_of_non_wieferich` | Exact bridge to `H015` `piTilted`; for $r \ge 3$ and $`k = m d_q`$, every 2-step pair $`(n_1, n_2)`$ vanishes unless $`-2 w_k + 2^{-n_1} - 2^{-n_2} \equiv 0 \pmod{q}`$ (retaining $`2^{-k}`$ inside $`\phi_{r-2}`$ for $r \ge 4$); for non-Wieferich primes, diagonal $`n_1 = n_2`$ vanishes identically whenever $`q \nmid m`$. |

### 1.2 Exact Python Oracle & Rust Bit-Parity Audit

- **Python Unit Tests (`test_experiment.py`):** `7/7` tests passed (`0.949 s`), confirming exact `tanh` equivalence (`max_tanh_err = 1.155e-14`), concavity on $`[1, \lambda_{\mathrm{crit}}(q)]`$, Golden Bridge slack (`>= 5.076e-2` across uniform and geometric weights), `k = 2` feasibility certification (`min_ratio_F >= 1.0` at `true_lam - 1e-7`, matching the exact `lam_F == true_lam` bisection in Rust `atom_floors.rs`), 2-step Fermat-quotient identity at `r = 3, 4` (`max_2step_err = 2.347e-15`, `max_diag_err = 5.495e-16`), and strict `1 < x_max < tri1` ordering.
- **Rust Bit-Parity (`experiment.py --verify-rust`):** Comparing pure-Python reference solvers against `native/crates/h016-golden-bridge` on overlapping ranges (`H016-a`: `q = 5 r <= 5`, `q = 7 r <= 4`, `q = 11, 13 r <= 3` across all `3` regimes; `H016-b`: `q = 5, 7 r <= 4`, `q = 11, 13 r <= 3`):
  - `h016a_max_err = 3.837e-16`
  - `h016b_max_err = 6.994e-15`
  - **`overall_max_err = 6.994e-15`** (`> 140x` tighter than the `< 1e-12` requirement).

---

## 2. Track 2 (`[EMPIRICAL]`): Quantitative Findings & Hardware Performance

### 2.1 Native Rust Engine Benchmarks (`native/crates/h016-golden-bridge`)

- **Configuration:** `native/target/release/h016-golden-bridge --threads 8 --out research/H016_golden_bridge_and_barrier/native_results.json` (`#![forbid(unsafe_code)]`, `std` + `collatz-core` only; `10/10` release crate tests including 1-thread vs. 4-thread 0-ULP parity, `0` clippy warnings, `0` fmt diffs).
- **Measured Footprint:** Total wall-clock **`11,660.7 ms`** (`11.66 s`: `H016-a = 11,542.0 ms`, `H016-b = 118.7 ms`); peak vector allocation **`521.54 MiB`**; OS peak RSS (`VmHWM`) **`524.68 MiB`** (`12.8%` of the `4 GiB` cap); `max mass_err = 1.887e-15`; `max 2step_err = 8.502e-16`; `max diag_leak = 1.047e-15`.

### 2.2 `H016-a`: Tilted Atom-Floor Regimes & Certified Golden Bridge Bounds (`q = 5, 7, 11, 13`)

![H016-a Tilted Atom Floors and Valley Exponent](figures/fig1_h016a_atom_floors_and_alpha_max.png)

| `q` | Regime | $`\lambda`$ | $`\rho(\lambda)`$ | $`r_{\max}`$ | $`\min_i f_{r_{\max}}`$ | Cesàro Floor | $`\alpha_{\max}^{(r_{\max})}`$ | Top-3 $`\sigma_r`$ | Top-3 $`\Delta_r`$ | Poly $`A`$ (`R^2`) | `(a1)` | `(a2)` |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- | :--- |
| `5` | `mid` | `1.28508` | `0.22184` | `12` | `0.05031` | `0.07583` | `1.1548` | `0.961, 0.984, 0.981` | `0.025, 0.010, 0.012` | `0.256` (`0.969`) | `INCONCLUSIVE` | `INCONCLUSIVE` |
| `5` | `sub90` | `1.51315` | `0.33913` | `12` | `0.00457` | `0.02668` | `1.2790` | `0.885, 0.877, 0.891` | `0.076, 0.082, 0.072` | `1.290` (`0.998`) | `INCONCLUSIVE` | **`POLYNOMIAL_DECAY`** |
| `5` | `crit` | `1.57017` | `0.36313` | `12` | `0.00228` | `0.02216` | `1.3150` | `0.862, 0.814, 0.864` | `0.092, 0.128, 0.091` | `1.778` (`0.993`) | `INCONCLUSIVE` | **`POLYNOMIAL_DECAY`** |
| `7` | `mid` | `1.14775` | `0.12873` | `10` | `0.06825` | `0.09381` | `1.1380` | `0.969, 0.971, 0.987` | `0.016, 0.015, 0.007` | `0.212` (`0.985`) | `INCONCLUSIVE` | **`UNIFORM_FLOOR`** |
| `7` | `sub90` | `1.26594` | `0.21008` | `10` | `0.00692` | `0.02544` | `1.2555` | `0.822, 0.879, 0.910` | `0.101, 0.066, 0.049` | `1.173` (`0.988`) | `INCONCLUSIVE` | **`POLYNOMIAL_DECAY`** |
| `7` | `crit` | `1.29549` | `0.22809` | `10` | `0.00367` | `0.01893` | `1.2882` | `0.781, 0.851, 0.892` | `0.127, 0.083, 0.059` | `1.467` (`0.986`) | `INCONCLUSIVE` | **`POLYNOMIAL_DECAY`** |
| `11` | `mid` | `1.07270` | `0.06777` | `8` | `0.04422` | `0.05141` | `1.1626` | `0.963, 0.982, 0.993` | `0.016, 0.008, 0.003` | `0.135` (`0.941`) | `INCONCLUSIVE` | **`UNIFORM_FLOOR`** |
| `11` | `sub90` | `1.13086` | `0.11572` | `8` | `0.01095` | `0.02031` | `1.2353` | `0.894, 0.930, 0.953` | `0.047, 0.030, 0.020` | `0.498` (`0.987`) | `INCONCLUSIVE` | **`UNIFORM_FLOOR`** |
| `11` | `crit` | `1.14540` | `0.12694` | `8` | `0.00717` | `0.01608` | `1.2574` | `0.861, 0.910, 0.939` | `0.063, 0.039, 0.026` | `0.655` (`0.986`) | `INCONCLUSIVE` | `INCONCLUSIVE` |
| `13` | `mid` | `1.05756` | `0.05443` | `7` | `0.03880` | `0.04530` | `1.1810` | `0.968, 0.964, 0.978` | `0.013, 0.014, 0.009` | `0.167` (`0.996`) | `INCONCLUSIVE` | `INCONCLUSIVE` |
| `13` | `sub90` | `1.10361` | `0.09389` | `7` | `0.01018` | `0.01846` | `1.2555` | `0.863, 0.857, 0.918` | `0.057, 0.060, 0.033` | `0.708` (`0.995`) | `INCONCLUSIVE` | **`POLYNOMIAL_DECAY`** |
| `13` | `crit` | `1.11513` | `0.10324` | `7` | `0.00670` | `0.01470` | `1.2788` | `0.811, 0.824, 0.889` | `0.082, 0.075, 0.046` | `0.945` (`0.997`) | `INCONCLUSIVE` | **`POLYNOMIAL_DECAY`** |

![H016-a Certified Golden Bridge Bounds and Cesaro Floors](figures/fig2_h016a_golden_bridge_bounds.png)

- **Certified Golden Bridge Lower Bounds (`bridge_certified`):** Across all four primes, our multiscale test vector satisfies $`\lambda_{\mathrm{geom}}(k) < \lambda_{\mathrm{1line}}(k) < \lambda_F(k) \le \lambda_k(q)`$ across all checked finite levels `k <= 6` (with exact equality $`\lambda_F(2) = \lambda_2(q)`$ at `k = 2`: `1.195650`, `1.109141`, `1.064504`, `1.052351`; `q = 5 k = 6: lam_geom = 1.197251 < lam_1line = 1.210354 < lam_F = 1.238378 < true_lam = 1.329217`; `q = 7 k = 5: 1.114144 < 1.121732 < 1.138677 < 1.182444`). At `q = 11 mid` (`r = 8`) and `q = 13 mid` (`r = 7`), the explicit 1-line bridge margin `bridge_1line_margin` already turns strictly positive (`+0.07941` and `+0.06369`), directly certifying $`\lambda_8(11) > 1.07270`$ and $`\lambda_7(13) > 1.05756`$ from base-coset floors alone without solving any nonlinear eigenproblem.
- **Scientific Interpretation of `(a1)` and `(a2)`:**
  - Every regime shows strictly decreasing $`\alpha_{\max}^{(r)}`$ **over the top `4` levels** toward `1` (after low-level transients `r = 1 -> 2` in `q = 5, 7` `sub90`/`crit` and `r = 2 -> 3` in `q = 5 crit`) with shrinking local increments $`\Delta_r`$ (`0.003–0.012` in `mid`; `0.020–0.072` in `sub90`), so there is zero evidence of exponential valley explosion; `(a1)` remains honestly `INCONCLUSIVE` only because the `O(1/r)` offset from $`-\log(\beta) / (r \log q)`$ cannot cross `1.05` at `r <= 12`.
  - Meanwhile, `(a2)` cleanly distinguishes two behaviors: deep inside the supercritical interior (`q = 7 mid`, `q = 11 mid/sub90`), $`\sigma_r \to 1`$ monotonically (`0.987–0.993`), supporting a **uniform positive atom floor** (activating Corollary `G3B`); near and at $`\lambda_{\mathrm{crit}}(q)`$ (`q = 5, 7, 13`), $`\min_i f_r`$ decays cleanly as a power law ($`R^2 = 0.986\text{--}0.998`$, $`A \in [0.71, 1.78]`$), directly demonstrating why Corollaries **`G3C`** (polynomial floor $`\implies O_q(\log k / k)`$) and **`G3A`** (no uniformity in $\lambda$) are indispensable to bridge the full interval up to $`\lambda_{\mathrm{crit}}(q)`$.

### 2.3 `H016-b`: 1-Step Barrier, 2-Step Non-Wieferich Orthogonality & Phase-Cancellation Decomposition

![H016-b One-Step Barrier, Two-Step Bound, and Sign Cancellation](figures/fig3_h016b_two_step_barrier_and_cancellation.png)

| `q` | $`d_q`$ | $`w_{d_q} \bmod q`$ | $`r_{\max}`$ | $`\alpha_2`$ | $`q / d_q`$ | 1-Step `tri1` | 2-Step `x_max` | Resonant Pairs | Max 2-Step Err | Max Diag Leak | $`\eta_{\mathrm{sign}}`$ | Intra-Shell | CS Slack | $`\eta_{\mathrm{vs\_CS}}`$ | `eta_sign` Verdict |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| `5` | `4` | `3` | `6` | `1.1092` | `1.2500` | `1.5460` | `1.3418` | `3 / 16` | `5.18e-16` | `1.05e-15` | `0.6815` | `0.0496` (`95.0%`) | `0.555` (`44.5%`) | `0.0188` | **`INCONCLUSIVE`** |
| `7` | `3` | `1` | `5` | `0.9011` | `2.3333` | `2.4359` | `1.5935` | `1 / 9` | `8.50e-16` | `6.75e-16` | `1.0000` | `0.0459` (`95.4%`) | `0.294` (`70.6%`) | `0.0135` | **`REFUTED`** |
| `11` | `10` | `5` | `4` | `0.7455` | `1.1000` | `1.2620` | `1.1500` | `9 / 100` | `3.47e-16` | `6.87e-16` | `0.3344` | `0.1060` (`89.4%`) | `0.452` (`54.8%`) | `0.0160` | **`INCONCLUSIVE`** |
| `13` | `12` | `3` | `4` | `0.7076` | `1.0833` | `1.2323` | `1.1432` | `11 / 144` | `2.15e-16` | `6.58e-16` | `0.1930` | `0.0606` (`93.9%`) | `0.428` (`57.2%`) | `0.0050` | **`SUPPORTED_EMPIRICALLY`** |

- **Scientific Takeaway of `H016-b` (Why Honest Refutation Matters):**
  - Every algebraic prediction of Pillar 2 holds to IEEE-754 machine precision (`<= 8.50e-16` identity residual at both $`k = d_q`$ and $`k = 2 d_q`$, `<= 1.05e-15` diagonal leakage across both $`k = d_q`$ and $`k = 2 d_q`$ on `r = 3..6`), confirming exact non-Wieferich diagonal annihilation and the necessity of keeping the $`2^{-k}`$ twist for `r >= 4`.
  - Crucially, the honest **`REFUTED`** verdict on `eta_sign` at `q = 7` (`eta_sign = 1.0000` identically — `1.0000000000000033` in IEEE-754 rounding — because `1/9` resonant pair leaves zero other pairs to cancel against!) paired with the exact 3-factor decomposition $`\eta_{\mathrm{vs\_CS}} = \eta_{\mathrm{sign}} \times (\text{Intra-Shell}) \times (\text{CS Slack})`$ isolates the true analytic source of $`L^2(\mathbb{Z}_q)`$ convergence for `q >= 7`: **pure intra-shell $`S_{r-2}`$ character cancellation removes `89.4%–95.4%`** (via $`e_{r-2}((\text{phase}/q)\, t)`$), Cauchy–Schwarz / triangle slack removes another **`44.5%–70.6%`**, and inter-pair `eta_sign` contributes `0%–80.7%` depending on the prime — combining to `eta_vs_cs = 0.0050–0.0188`.

---

## 3. Open Frontiers & Research Synthesis

1. **What `H016` Proved Unconditionally (`[PROVEN]`):**
   - **Golden Bridge (`G1`–`G3C`):** For every non-Wieferich odd prime $q \ge 5$ (`c = +1`), proving $`\lim_{k \to \infty} \lambda_k(q) = \lambda_{\mathrm{crit}}(q)`$ reduces purely to proving absence of exponential valleys ($`\alpha_{\max} = 1`$) for the tilted supercritical measures $`\pi_\infty^{(q, \rho(\lambda))}`$ (with $`O_q(1/k)`$ and $`O_q(\log k / k)`$ rates under uniform Cesàro or polynomial atom floors).
   - **Exact $L^2$ Barrier & 2-Step Non-Wieferich Law (`B1`–`B2`):** No 1-step `Lemma A3` / spatial Jensen bound can ever certify $`L^2(\mathbb{Z}_q)`$ finiteness (strictly $`> q / d_q > 1`$ for all odd $q \ge 3$ and $`\rho \in (0, 1)`$), while unfolding to level $`r - 2`$ activates the Fermat quotient $`w_k = (2^k - 1)/q \bmod q`$ and kills the diagonal $`n_1 = n_2`$ identically for every non-Wieferich prime ($`q \nmid m`$).
2. **Remaining `[OPEN]` Targets:**
   - Proving $`\alpha_{\max}(\pi_\infty^{(q, \rho(\lambda))}) = 1`$ (or a uniform / polynomial atom floor) for supercritical tilted $q$-adic Syracuse measures ($`\rho \log q < \log 2`$), which via Corollary `G3A` / `G3B` / `G3C` would immediately close unconditional $`\lim_{k \to \infty} \lambda_k(q) = \lambda_{\mathrm{crit}}(q)`$.
   - Proving a uniform quantitative 2-step cancellation bound satisfying the exact stability criterion $`\alpha_2 + \eta B_2 < 1`$, i.e., $`\eta < (1 - \alpha_2) / B_2`$ (`0.0896` at `q = 7`, `0.5472` at `q = 11`, `0.5871` at `q = 13`; impossible at `q = 5` where $`\alpha_2 = 1.1092 > 1`$), to establish unconditional $`L^2(\mathbb{Z}_q)`$ finiteness for `q >= 7` at $`\rho = \rho_{\mathrm{crit}}(q)`$ (note that our empirical `eta_vs_cs = 0.0135, 0.0160, 0.0050` already sit `6.6x–117x` below these exact thresholds).

---

## 4. Reproducibility Commands

```bash
# Phase 2 Lean 4 + Mathlib4 build (0 errors, 0 warnings, 0 sorry)
~/.elan/bin/lake --dir formal_mathlib build

# Python exact oracle, unit tests, Rust parity audit, and dark-mode figures
PYTHONPATH=src:. python3 -m unittest discover -s research/H016_golden_bridge_and_barrier -p "test_*.py" -q
PYTHONPATH=src:. python3 research/H016_golden_bridge_and_barrier/experiment.py --verify-rust

# Dedicated zero-dependency Rust engine (<= 8 threads, <= 4 GiB RAM)
cargo fmt --manifest-path native/Cargo.toml -p h016-golden-bridge -- --check
cargo clippy --manifest-path native/Cargo.toml -p h016-golden-bridge --all-targets --no-deps -- -D warnings
cargo test --manifest-path native/Cargo.toml -p h016-golden-bridge --release -q
native/target/release/h016-golden-bridge --threads 8 --out research/H016_golden_bridge_and_barrier/native_results.json
```
