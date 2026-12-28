# H017 Results — Non-Wieferich Spine Spreading, Exact `L^∞` Spike Blow-Up No-Go, and Constructive `CoreWitnessQ` Reductions to the Generalized Prime Krasikov–Lagarias Golden Bridge

- **Status:** `CLOSED` *(Track 1 `PROVEN` in `Mathlib4 v4.37.1` — `1,457` lines, `22` public theorems + `19` public lemmas = `41` proved public declarations, `6,453` Lake jobs, `0` errors, `0` warnings, `0` `sorry`, `41/41` `#print axioms` strictly inside `[propext, Classical.choice, Quot.sound]`; Track 2 `H017-a` `L1_MIXING_SUPPORTED` in `12/12` sweeps with `R^2 = 0.995–1.000`, while `Linf_SHORTCUT` splits sharply at the exact newly proven threshold `lam_inf(q) = q / (q - 1) < lam_crit(q)` — `SUPPORTED` at `q = 11, 13 mid`, decaying at `0.900` (`INCONCLUSIVE`) at `q = 7 mid`, and `REFUTED` in `9/9` sweeps with `q * rho(lam) > 1` matching `q * rho(lam)` within `0.017%–0.139%` in all `8/8` `sub90/crit` sweeps and `0.835%` at `q = 5 mid`; `H017-b` `0` antitone violations and `0` Theorem `S1` spreading violations across all `12` sweeps with `PERSISTENT_CYLINDER_SUPPORTED` in `6/12` sweeps at `m = 2` and `4/12` at `m = 4`)*
- **Specification:** [HYPOTHESIS.md](HYPOTHESIS.md)
- **Prior-Art Non-Duplication Boundary (`2026-12-28`):**
  - Stage 0b four-portal-family sweep plus GitHub `.lean` code search and Tier-0 remote inspection confirmed **`[OPEN / NO PRIOR PROOF FOUND IN CHECKED VENUES: arXiv, HAL, OSF, ResearchGate, Zenodo, Preprints.org, rStation, Lean4Human, Reddit r/Collatz, GitHub]`** for tilted $q$-adic Syracuse atom floors ($q \ge 5$, $`\rho \log q < \log 2`$), non-Wieferich spine spreading, `CoreWitnessQ`, the $`\lambda_\infty(q) = q / (q - 1)`$ $`L^\infty`$ blow-up no-go theorem, and generalized prime KL convergence $`\lambda_k(q) \to \lambda_{\mathrm{crit}}(q)`$.
  - Explicitly excluded and not duplicated: `q = 3` works (`neljaouh/uniform-syracuse-atoms-lean` `SHA e4a195f873`, `Abd0r/syracuse-tilted-fourier-decay` `SHA 1f23e11f3b`, `anotb/collatz-density` `SHA 39759688d4`, `u/fourier_wren`, `AxiomMath`, `msharpe248`, `Menta2357`, `LeanPool`), Chronopoulos (Aug 2026), and external Tier-0 unverified `EvanOman/collatz-lean` (`SHA 7817f37928`, up to `Wave 298`, including `Wave 252` biased Fourier decay). Rumbo A ($`L^2(\mathbb{Z}_q)`$ multi-step Fourier cancellation for $q \ge 7$) remains strictly excluded and reserved for `H018`.
- **Artifacts:**
  - Exact Python Oracle, Parity Auditor & Plotter: [experiment.py](experiment.py) | [test_experiment.py](test_experiment.py) | [results_summary.json](results_summary.json)
  - Dedicated Zero-Dependency Rust Engine (`h017-spine-mixing`): [lib.rs](../../native/crates/h017-spine-mixing/src/lib.rs) | [math.rs](../../native/crates/h017-spine-mixing/src/math.rs) | [spine_mixing.rs](../../native/crates/h017-spine-mixing/src/spine_mixing.rs) | [json.rs](../../native/crates/h017-spine-mixing/src/json.rs) | [main.rs](../../native/crates/h017-spine-mixing/src/main.rs) | [native_results.json](native_results.json)
  - Phase 2 Lean 4 (`Mathlib4 v4.37.1`) Formalization: [H017SpineSpreadingAndCoreWitness.lean](../../formal_mathlib/CollatzAnalytic/H017SpineSpreadingAndCoreWitness.lean) | [CollatzAnalytic.lean](../../formal_mathlib/CollatzAnalytic.lean)
  - Figures: [fig1_h017a_fiber_tv_dichotomy.png](figures/fig1_h017a_fiber_tv_dichotomy.png) | [fig2_h017b_cylinder_persistence_and_spreading.png](figures/fig2_h017b_cylinder_persistence_and_spreading.png)

---

## Executive Verdict Summary

| Track / Sub-Hypothesis | Verdict | Tag | Core Finding |
| :--- | :--- | :--- | :--- |
| **Track 1 — Pillars 1A–1E (`S1`–`S2`, `M1`–`M2`, `B_G3A`–`B_G3B`, `E1`–`E2`, & `E1-NoGo`)** | **`PROVEN`** | `[PROVEN]` | `1` Lean 4 module (`1,457` lines, `22` public theorems + `19` public lemmas = `41` proved public declarations; `6,453` Lake jobs, `0` errors, `0` warnings, `0` `sorry`, all `41/41` `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`; `formal/`, `src/collatz_lab/`, and `h013`–`h016` crates untouched). Proves exact non-Wieferich spine spreading (no primitive-root assumption), monotone limit dichotomy, Fekete–`C1_q` obstruction, quantifier-exact `G3A`/`G3B` bridges, `L^∞` shortcut (`E1`), generalized `CoreWitnessQ` (`E2`), **and** the unconditional `L^∞` spike blow-up no-go theorem above $`\lambda_\infty(q) = q / (q - 1) < \lambda_{\mathrm{crit}}(q)`$. |
| **`H017-a` — Fiber Mixing Dichotomy ($`L^1`$ vs. $`L^2`$ vs. $`L^\infty`$)** | **`L1_MIXING_SUPPORTED` (`12/12`); `Linf_SHORTCUT_SUPPORTED` (`2/12`), `INCONCLUSIVE` (`1/12`), `Linf_SHORTCUT_REFUTED` (`9/12`)** | `[EMPIRICAL]` | Across all `12` `(q, regime)` sweeps (`q = 5: r <= 12`, `q = 7: r <= 10`, `q = 11: r <= 8`, `q = 13: r <= 8`), $`\mathrm{TV}_1^{(1)}(r)`$ decays cleanly with `R^2 = 0.995–1.000` (`p_1 = 2.63–3.17` in `mid`, `0.85–1.55` in `sub90`, `0.65–1.32` in `crit`), including at `q = 5 sub90/crit` where $`L^2`$ diverges ($`\alpha_2 = 1.0209, 1.1092 > 1`$). Simultaneously, $`\mathrm{TV}_1^{(\infty)}(r)`$ exhibits an exact phase transition at $`q\rho(\lambda) = 1`$: contracting in `q = 11, 13 mid` (`0.763`, `0.698`) and `q = 7 mid` (`0.900`), while diverging exponentially in all `9/9` sweeps with $`q\rho(\lambda) > 1`$ — matching $`q\rho(\lambda)`$ within `0.017%–0.139%` (`3–4` digits) in all `8` `sub90/crit` sweeps and `0.835%` (`1.1185` vs. `1.1092`) in `q = 5 mid`, directly triggering the unconditional Lean 4 proof of Pillar 1E. |
| **`H017-b` — Monotone Minimum, Cylinder Persistence & Theorem `S1` Certification** | **`0` Antitone / `0` `S1` Violations; `PERSISTENT_CYLINDER_SUPPORTED` (`6/12` at `m = 2`, `4/12` at `m = 4`)** | `[EMPIRICAL]` | Every level across all `12` sweeps satisfies $`m_r \le m_{r - 1} \le C_1(q, \lambda) < 1`$ and Theorem `S1`'s certified spine-spreading lower bound $`\beta_{\mathrm{sp}}^{\mathrm{exact}}(m, r) \le m_r`$ (`0` violations in `f64` with `1e-12` log10 tolerance and `0` zero-slack violations in `66` exact `Fraction` checks). Fixed cylinders at `m = 4` maintain floors `3.55x–64.31x` above global $`m_r`$ (`0.134–0.640`, reaching `34%–168%` of $`C_1`$), while `CYLINDER_DECAY_WARNING` in near-critical `q = 5` (and concurrent `decay_warning_flag` on finite `r <= 8` in `11/13 sub90/crit`) mirrors `H010`'s finite-depth transient at `q = 3` (`r <= 18`). |

---

## 1. Track 1 (`[PROVEN]`): `Mathlib4 v4.37.1` Formalization & Exact Parity

### 1.1 Lean 4 Formalization Audit (`formal_mathlib/CollatzAnalytic/H017SpineSpreadingAndCoreWitness.lean`)

- **Build & Hygiene:** `~/.elan/bin/lake --dir formal_mathlib build` succeeded (`6,453` jobs, `0` errors, `0` warnings; `Lean v4.37.1`, `Mathlib4 v4.37.1`). `formal/` (`Init`-only `v4.36.0`) remains `100%` untouched.
- **Forbidden-Axiom Sweep:** Regex grep for `sorry`, `axiom`, `admit`, `native_decide`, `unsafe`, and `implemented_by` returned `0` matches. Independent `#print axioms` verification across all **`41/41` public theorems and lemmas** returned `bad = 0`, strictly inside `[propext, Classical.choice, Quot.sound]`.

| Pillar | Key Verified Declarations (`CollatzAnalytic.*`) | Exact Proven Statement |
| :--- | :--- | :--- |
| **Pillar 1A (`S1`–`S2`)** | `projToQ_projToQ`, `projToQ_shiftQ_iter`, `tiltedDensity_q_fiber_avg_one`, `tiltedDensity_q_sum`, `tiltedDensity_q_pullback_ge`, `spine_spreading_single_level_of_exp`, `spine_spreading_single_level`, `spine_spreading_persistent` | For every non-Wieferich odd prime $q \ge 5$, $`\lambda > 1`$, $m \ge 1$, $`k \ge m + 1`$, $`e \in \mathrm{Fin}(d_q)`$, and cylinder $`u_0 \in \mathrm{Fin}(q^{m - 1})`$ with floor $`\kappa \ge 0`$ at level $`k - 1`$, every residue $`i \in \mathrm{Fin}(q^{k - 1})`$ obeys $`f_k^{(\lambda)}(i) \ge (1 - \lambda^{-d_q q^{k - 1}})^{-1}\lambda^{-d_q (q^m - 1) - e}\,q(1 - \lambda^{-1})\,\kappa`$. Any persistent cylinder spreads to the uniform bound $`\beta_{\mathrm{sp}}(q, \lambda, m, \kappa)`$ across **all** $k \ge 1$ (covering $`1 \le k \le m`$ via marginal pullback). |
| **Pillar 1B (`M1`–`M2`)** | `minTiltedDensity_q_antitone`, `exists_minTiltedDensity_q_limit`, `uniform_floor_iff_persistent_cylinder`, `two_le_dq_of_prime_five`, `C1_q_lt_one_of_prime_five`, `fekete_supermult_obstruction` | Proves $`m_k(q, \lambda)`$ is antitone with limit $`\ell(q, \lambda) \in [0, C_1(q, \lambda)]`$, exact equivalence $`\ell(q, \lambda) > 0 \iff \exists\text{ persistent cylinder}`$, strict bound $`C_1(q, \lambda) < 1`$ (since $`d_q \ge 2`$), and Fekete obstruction $`\delta_0 = -\log C_1 > 0`$ ruling out pure $`a_1^k`$ ($`a_1 \le C_1`$) certification of `G3A`. |
| **Pillar 1C (`B_G3A`–`B_G3B`)** | `tendsto_lambdaK_q_of_dynamic_cylinder`, `tendsto_lambdaK_q_of_persistent_cylinder`, `lambdaCrit_sub_lambdaK_q_le_inv_k_of_uniform_cylinder` | Discharges `H016` Corollary `G3A` with **no** uniformity in $\lambda$ from any dynamic cylinder schedule $`q^{m_{k - 1}} / k \to 0`$ with sub-exponential floor $`\kappa_{k - 1} \ge e^{-o(k)}`$ (or any fixed pointwise persistent cylinder) $`\implies \lambda_k(q) \to \lambda_{\mathrm{crit}}(q)`$; discharges `G3B` from a persistent cylinder uniform on $`[\lambda_0, \lambda_{\mathrm{crit}}(q))`$ $`\implies \lambda_{\mathrm{crit}}(q) - \lambda_k(q) \le M_q / k`$. |
| **Pillar 1D (`E1`–`E2`)** | `tvInf_q`, `abs_sub_tiltedDensity_q_telescope`, `persistent_cylinder_of_summable_linf_tv`, `tendsto_lambdaK_q_of_summable_linf_tv`, `CoreWitnessQ`, `persistent_cylinder_of_coreWitnessQ`, `tendsto_lambdaK_q_of_coreWitnessQ` | Proves both constructive cylinder-extraction paths: summable $`\mathrm{TV}_1^{(\infty)}`$ yields a persistent cylinder with $`\kappa = C_1 / 2`$, and any `CoreWitnessQ` (monotone lower approximants $`g_N \le f_{d_N}`$ with positive mean mark $`\mu_0`$ and summable pointwise increments) yields a persistent cylinder with $`\kappa = \mu_0 / 2`$ across **all** levels $`\ell \ge d_{N_0}`$ via marginal pullback, closing `G3A`. |
| **Pillar 1E (`E1-NoGo`, Discovered Mid-Experiment)** | `q_div_pred_lt_lamCrit`, `fixedSpike_q`, `projToQ_fixedSpike_q`, `branchExpQ_fixedSpike_q`, `tauQOfExp_fixedSpike_q`, `linf_spike_exponential_blowup`, `not_summable_tvInf_of_gt_q_div_pred`, `not_summable_tvInf_at_lamCrit` | Proves unconditionally that $`\lambda_\infty(q) := q / (q - 1) < \lambda_{\mathrm{crit}}(q)`$ for all real $q > 4$; along the projective $e = 0$ fixed point $`2(q - 2) x \equiv 1 - q \pmod{q^{k - 1}}`$, $`f_k^{(\lambda)}(i_{\ast}) \ge (q(1 - \lambda^{-1}))^{k - 1} C_1(q, \lambda)`$ blows up exponentially whenever $`\lambda > q / (q - 1)`$, proving $`\neg\,\mathrm{Summable}(\mathrm{tvInf\_q}\ q\ \lambda)`$ on the entire neighborhood $`(q/(q-1), \lambda_{\mathrm{crit}}(q)]`$ (and in particular at $`\lambda = \lambda_{\mathrm{crit}}(q)`$). |

### 1.2 Exact Python Oracle & Rust Bit-Parity Audit

- **Python Unit Tests (`test_experiment.py`):** `6/6` tests passed (`0.040 s`), verifying `66` exact `fractions.Fraction` Theorem `S1` checks (zero floating-point error across all active exponents $`e \in \mathrm{Fin}(d_q)`$ at `q = 5 r <= 4` and `q = 7 r <= 3`), exact marginal consistency, exact `L^∞` telescoping, Fekete–`C1_q` obstruction, `f64`-vs.-`Fraction` parity (`< 1e-13`), and exact `Fraction` exponential blow-up along `fixedSpike_q` (`linf_spike_exponential_blowup`).
- **Rust Bit-Parity (`experiment.py --verify-rust`):** Comparing pure-Python reference solvers against `native/crates/h017-spine-mixing` on overlapping ranges (`q = 5 r <= 5`, `q = 7 r <= 4`, `q = 11 r <= 3`, `q = 13 r <= 3` across `mid`, `sub90`, `crit` — `45` levels, `66` cylinder records, exact integer match on every `u_opt` and `u_fix`):
  - `max_err_scalar = 3.837e-16`
  - `max_err_cyl = 4.441e-16`
  - **`overall_max_err = 4.441e-16`** (`> 2,200x` tighter than `< 1e-12`, `0` antitone violations, `0` spreading violations).

---

## 2. Track 2 (`[EMPIRICAL]`): Quantitative Findings & Hardware Performance

### 2.1 Native Rust Engine Benchmarks (`native/crates/h017-spine-mixing`)

- **Configuration:** `native/target/release/h017-spine-mixing --threads 8 --out research/H017_spine_spreading_and_core_witness/native_results.json` (`#![forbid(unsafe_code)]`, `std` + `collatz-core` only; `6/6` crate tests including 0-ULP 1-vs.-4-vs.-8-thread parity, `113/113` workspace tests, `0` clippy warnings, `0` fmt diffs).
- **Measured Footprint:** Total wall-clock **`14,535.3 ms`** (`14.54 s`) across all `12` sweeps including **`q = 13` pushed to `r = 8`** ($`13^7 = 62{,}748{,}517`$ base residues); peak vector allocation **`515.69 MiB`** (`540,744,672 B`); OS peak RSS (`VmHWM`) **`537.19 MiB`** (`13.1%` of the `4 GiB` cap); `max_mass_err = 3.886e-16`; `max_marginal_err = 4.263e-14`; `antitone_violations = 0`; `spreading_violations = 0`.

### 2.2 `H017-a`: Fiber Oscillation Dichotomy ($`L^1`$ vs. $`L^2`$ vs. $`L^\infty`$) & Exact $`q\rho(\lambda)`$ Transition

![H017-a Fiber Mixing Dichotomy L1 vs L2 vs Linf](figures/fig1_h017a_fiber_tv_dichotomy.png)

| `q` | Regime | $`\lambda`$ | $`q\rho(\lambda)`$ | $`r_{\max}`$ | $`\mathrm{TV}_1^{(1)}`$ | Top-3 $`L^1`$ Ratios | $`p_1`$ (`R^2`) | $`\mathrm{TV}_1^{(2)}`$ | $`\mathrm{TV}_1^{(\infty)}`$ | Top-3 $`L^\infty`$ Ratios | $`L^1`$ Verdict | $`L^\infty`$ Verdict |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- | :--- |
| `5` | `mid` | `1.28508` | `1.1092` | `12` | `5.7984e-03` | `0.775, 0.777, 0.778` | `2.63` (`0.998`) | `9.3862e-03` | `4.9731e-01` | `1.108, 1.113, 1.118` | **`L1_MIXING_SUPPORTED`** | **`Linf_SHORTCUT_REFUTED`** |
| `5` | `sub90` | `1.51315` | `1.6956` | `12` | `6.7008e-02` | `0.919, 0.922, 0.924` | `0.85` (`0.999`) | `2.3063e-01` | `7.0882e+01` | `1.695, 1.696, 1.696` | **`L1_MIXING_SUPPORTED`** | **`Linf_SHORTCUT_REFUTED`** |
| `5` | `crit` | `1.57017` | `1.8156` | `12` | `9.3776e-02` | `0.937, 0.940, 0.942` | `0.65` (`1.000`) | `3.9805e-01` | `1.6033e+02` | `1.815, 1.816, 1.816` | **`L1_MIXING_SUPPORTED`** | **`Linf_SHORTCUT_REFUTED`** |
| `7` | `mid` | `1.14775` | `0.9011` | `10` | `4.7103e-03` | `0.684, 0.686, 0.687` | `3.17` (`0.997`) | `7.0718e-03` | `1.2542e-01` | `0.954, 0.914, 0.900` | **`L1_MIXING_SUPPORTED`** | `INCONCLUSIVE` |
| `7` | `sub90` | `1.26594` | `1.4705` | `10` | `4.3413e-02` | `0.846, 0.851, 0.856` | `1.36` (`0.999`) | `1.0453e-01` | `7.4763e+00` | `1.469, 1.469, 1.470` | **`L1_MIXING_SUPPORTED`** | **`Linf_SHORTCUT_REFUTED`** |
| `7` | `crit` | `1.29549` | `1.5967` | `10` | `6.0142e-02` | `0.870, 0.876, 0.881` | `1.11` (`0.999`) | `1.6619e-01` | `1.5282e+01` | `1.596, 1.596, 1.596` | **`L1_MIXING_SUPPORTED`** | **`Linf_SHORTCUT_REFUTED`** |
| `11` | `mid` | `1.07270` | `0.7455` | `8` | `9.5001e-04` | `0.623, 0.623, 0.622` | `3.02` (`0.995`) | `1.2599e-03` | `1.4242e-02` | `0.751, 0.759, 0.763` | **`L1_MIXING_SUPPORTED`** | **`Linf_SHORTCUT_SUPPORTED`** |
| `11` | `sub90` | `1.13086` | `1.2729` | `8` | `9.1460e-03` | `0.791, 0.795, 0.799` | `1.46` (`0.996`) | `1.5129e-02` | `4.9277e-01` | `1.271, 1.271, 1.272` | **`L1_MIXING_SUPPORTED`** | **`Linf_SHORTCUT_REFUTED`** |
| `11` | `crit` | `1.14540` | `1.3964` | `8` | `1.3517e-02` | `0.819, 0.824, 0.828` | `1.24` (`0.997`) | `2.3940e-02` | `9.4415e-01` | `1.392, 1.398, 1.394` | **`L1_MIXING_SUPPORTED`** | **`Linf_SHORTCUT_REFUTED`** |
| `13` | `mid` | `1.05756` | `0.7076` | `8` | `5.8827e-04` | `0.610, 0.607, 0.605` | `3.17` (`0.995`) | `7.7636e-04` | `8.7235e-03` | `0.707, 0.823, 0.698` | **`L1_MIXING_SUPPORTED`** | **`Linf_SHORTCUT_SUPPORTED`** |
| `13` | `sub90` | `1.10361` | `1.2205` | `8` | `6.2123e-03` | `0.782, 0.784, 0.785` | `1.55` (`0.996`) | `1.0219e-02` | `3.2842e-01` | `1.219, 1.218, 1.220` | **`L1_MIXING_SUPPORTED`** | **`Linf_SHORTCUT_REFUTED`** |
| `13` | `crit` | `1.11513` | `1.3421` | `8` | `9.2793e-03` | `0.810, 0.814, 0.816` | `1.32` (`0.996`) | `1.6370e-02` | `6.4015e-01` | `1.341, 1.340, 1.342` | **`L1_MIXING_SUPPORTED`** | **`Linf_SHORTCUT_REFUTED`** |

- **Key Mechanistic Discovery (`H017-a` -> Pillar 1E):**
  - The empirical ratio $`\mathrm{TV}_1^{(\infty)}(r) / \mathrm{TV}_1^{(\infty)}(r - 1)`$ locks onto the exact analytic multiplier $`q\rho(\lambda) = q(1 - \lambda^{-1})`$ within `0.017%–0.139%` (`3–4` significant digits) across all `8` `sub90/crit` sweeps (and within `0.835%` at `q = 5 mid`, `1.1185` vs. `1.1092`), equaling $`\lambda_{\mathrm{crit}}(q)^{\log_2 q - 1} > 1`$ at criticality. This directly exposed the projective $e = 0$ fixed-point spike $`2(q - 2)x \equiv 1 - q \pmod{q^{k - 1}}`$, which we immediately proved unconditionally in Lean 4 as **Pillar 1E (`linf_spike_exponential_blowup` & `not_summable_tvInf_of_gt_q_div_pred`)**.
  - Crucially, **every single sweep (`12/12`) supports $`L^1`$ fine-scale mixing** ($`\mathrm{TV}_1^{(1)}(r)`$ strictly decreasing with $`R^2 = 0.995\text{–}1.000`$), even in **both** `q = 5 sub90` and `q = 5 crit` where both $`L^\infty`$ and $`L^2`$ diverge ($`\mathrm{TV}_1^{(2)}`$ rises strictly from `r = 4` to `r = 12` in `q = 5 sub90` with top-3 ratio `1.0103` matching $`\sqrt{\alpha_2} = 1.0104`$ for $`\alpha_2 = 1.0209 > 1`$, and more sharply in `q = 5 crit` where $`\alpha_2 = 1.1092 > 1`$, while $`\mathrm{TV}_1^{(1)}`$ continues decaying steadily).

### 2.3 `H017-b`: Fixed-Cylinder Persistence & Theorem `S1` Spine-Spreading Certification

![H017-b Cylinder Floor Persistence and Theorem S1 Spreading Bounds](figures/fig2_h017b_cylinder_persistence_and_spreading.png)

| `q` | Regime | $`r_{\max}`$ | $`C_1`$ | $`m_{r_{\max}}`$ | $`\kappa_{\mathrm{fix}}(2, r_{\max})`$ | $`\kappa_{\mathrm{fix}}(4, r_{\max})`$ | $`\kappa^{\ast}(4, r_{\max})`$ | `S1 (m=1)` vs. $`\log_{10} m_r`$ | `m = 2` Verdict | `m = 4` Verdict |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- | :--- |
| `5` | `mid` | `12` | `0.3503` | `0.05031` | `0.1372` (`u=1`) | `0.4505` (`u=41`) | `0.4505` (`u=41`) | `-2.99` vs `-1.30` | `INCONCLUSIVE` | **`PERSISTENT_CYLINDER`** |
| `5` | `sub90` | `12` | `0.4191` | `0.00457` | `0.0239` (`u=1`) | `0.1991` (`u=41`) | `0.1991` (`u=41`) | `-4.94` vs `-2.34` | `CYLINDER_DECAY_WARNING` | `CYLINDER_DECAY_WARNING` |
| `5` | `crit` | `12` | `0.4346` | `0.00228` | `0.0139` (`u=1`) | `0.1466` (`u=41`) | `0.1466` (`u=41`) | `-5.45` vs `-2.64` | `CYLINDER_DECAY_WARNING` | `CYLINDER_DECAY_WARNING` |
| `7` | `mid` | `10` | `0.3802` | `0.06825` | `0.2359` (`u=0`) | `0.6395` (`u=28`) | `0.6395` (`u=28`) | `-2.28` vs `-1.17` | **`PERSISTENT_CYLINDER`** | **`PERSISTENT_CYLINDER`** |
| `7` | `sub90` | `10` | `0.4143` | `0.00692` | `0.0578` (`u=0`) | `0.2422` (`u=89`) | `0.3807` (`u=28`) | `-3.79` vs `-2.16` | `CYLINDER_DECAY_WARNING` | `INCONCLUSIVE` |
| `7` | `crit` | `10` | `0.4223` | `0.00367` | `0.0377` (`u=0`) | `0.1853` (`u=89`) | `0.3029` (`u=28`) | `-4.21` vs `-2.44` | `CYLINDER_DECAY_WARNING` | `INCONCLUSIVE` |
| `11` | `mid` | `8` | `0.1344` | `0.04422` | `0.0946` (`u=7`) | `0.1677` (`u=1101`) | `0.1677` (`u=1101`) | `-4.53` vs `-1.35` | **`PERSISTENT_CYLINDER`** | `INCONCLUSIVE` |
| `11` | `sub90` | `8` | `0.1635` | `0.01095` | `0.0442` (`u=7`) | `0.1492` (`u=1189`) | `0.1615` (`u=1137`) | `-7.18` vs `-1.96` | **`PERSISTENT_CYLINDER`** | `CYLINDER_DECAY_WARNING` |
| `11` | `crit` | `8` | `0.1709` | `0.00717` | `0.0339` (`u=7`) | `0.1340` (`u=569`) | `0.1521` (`u=1137`) | `-7.87` vs `-2.14` | **`PERSISTENT_CYLINDER`** | `CYLINDER_DECAY_WARNING` |
| `13` | `mid` | `8` | `0.1113` | `0.03842` | `0.0802` (`u=3`) | `0.1363` (`u=861`) | `0.1363` (`u=861`) | `-5.06` vs `-1.42` | `INCONCLUSIVE` | **`PERSISTENT_CYLINDER`** |
| `13` | `sub90` | `8` | `0.1353` | `0.00973` | `0.0465` (`u=3`) | `0.1499` (`u=1459`) | `0.1544` (`u=1667`) | `-8.07` vs `-2.01` | **`PERSISTENT_CYLINDER`** | **`PERSISTENT_CYLINDER`** |
| `13` | `crit` | `8` | `0.1415` | `0.00632` | `0.0374` (`u=3`) | `0.1496` (`u=1459`) | `0.1496` (`u=1459`) | `-8.86` vs `-2.20` | **`PERSISTENT_CYLINDER`** | `CYLINDER_DECAY_WARNING` |

- **Scientific Takeaway of `H017-b`:**
  - Notice that at `q = 5`, the winning `m = 4` cylinder `u = 41` (`41 mod 5 = 1`, `41 mod 25 = 16`, `6 * 41 = 246 == 1 - 5 mod 125`) is **precisely `fixedSpike_q 5 4`**, where local mass accumulates around the $e = 0$ fixed point (yielding a floor `64.3x` higher than global $`m_{12}`$ even at `crit`!). Yet its finite-depth floor still declines gently across `r = 5..12` (`CYLINDER_DECAY_WARNING`), illustrating why even high-mass cylinders cannot certify a uniform floor by finite-depth inspection alone and require `CoreWitnessQ` stabilization from $`L^1`$ mixing.
  - Across `q = 11` and `q = 13`, fixed `m = 2` cylinders (`u = 7` and `u = 3 = fixedSpike_q 13 2`) trigger **`PERSISTENT_CYLINDER_SUPPORTED`** in `sub90` and `crit` (`6/12` sweeps at `m = 2`, `4/12` at `m = 4`), with `m = 4` floors exceeding the global mean $`C_1`$ (`0.1496 > 0.1415` at `q = 13 crit`). Note transparently that on finite ranges `r <= 8`, `4` of those `m = 2` sweeps (`11 sub90/crit`, `13 sub90/crit`) and `1` `m = 4` sweep (`13 sub90`) also raise `decay_warning_flag = true` in `results_summary.json` (rising ratios `>= 0.92` alongside a negative 4-point log-linear slope `< -0.05`), reinforcing that finite-depth checks are empirical diagnostics rather than asymptotic proofs.

---

## 3. Open Frontiers & Research Synthesis

1. **What `H017` Proved Unconditionally (`[PROVEN]`):**
   - **Complete Non-Wieferich Spreading & `CoreWitnessQ` Interface:** Closing unconditional convergence $`\lim_{k \to \infty} \lambda_k(q) = \lambda_{\mathrm{crit}}(q)`$ for every non-Wieferich odd prime $q \ge 5$ (`c = +1`) reduces completely to constructing a `CoreWitnessQ` for each fixed $`\lambda \in (1, \lambda_{\mathrm{crit}}(q))`$ (or a dynamic cylinder with $`q^{m_{k - 1}} / k \to 0`$ and sub-exponential floor) on the base coset, with $`O_q(1/k)`$ rate whenever the cylinder is uniform on $`[\lambda_0, \lambda_{\mathrm{crit}}(q))`$.
   - **Sharp $`L^\infty`$ & Fekete Obstructions (`M2` & Pillar 1E):** Pure Fekete supermultiplicativity ($`m_k \le C_1 < 1`$) can never discharge `G3A`, and the direct $`L^\infty`$ shortcut (`E1`) **provably fails** on the entire interval $`(q / (q - 1), \lambda_{\mathrm{crit}}(q)]`$ due to exponential blow-up $`(q(1 - \lambda^{-1}))^{k - 1} C_1`$ along `fixedSpike_q`. Thus **`CoreWitnessQ` smoothing via balanced prefix families (`E2`) is mathematically unavoidable** to reach $`\lambda_{\mathrm{crit}}(q)`$ for every prime $q \ge 5$ (even for $q \ge 7$ where $`\alpha_2 < 1`$).
2. **Remaining `[OPEN]` Targets (Cleanly Separated Queue):**
   - **`H018` (Rumbo A, previously queued):** Proving a uniform quantitative 2-step intra-shell $`S_{r - 2}`$ cancellation bound $`\eta < (1 - \alpha_2) / B_2`$ to establish unconditional $`L^2(\mathbb{Z}_q)`$ finiteness for $q \ge 7$ at $`\rho = \rho_{\mathrm{crit}}(q)`$.
   - **`H019+` (Rumbo B Completion):** Constructing concrete tilted balanced-prefix families `SelectedPrefixes_q` (converting high-order $`L^1`$ fine-scale mixing $`O(m^{-A})`$ into `CoreWitnessQ`) and establishing unconditional $`L^1`$ fine-scale mixing (tilted $q \ge 5$ analogue of Tao `Prop. 1.14`) — plus Tier-2 cloud verification of external `Wave 252` biased superpolynomial Fourier decay if ever referenced.

---

## 4. Reproducibility Commands

```bash
# Phase 2 Lean 4 + Mathlib4 build (6,453 jobs, 0 errors, 0 warnings, 0 sorry)
~/.elan/bin/lake --dir formal_mathlib build

# Python exact rational Fraction oracle, unit tests, Rust parity audit, and dark-mode figures
PYTHONPATH=src:. python3 -m unittest discover -s research/H017_spine_spreading_and_core_witness -p "test_*.py" -q
PYTHONPATH=src:. python3 research/H017_spine_spreading_and_core_witness/experiment.py --verify-rust

# Dedicated zero-dependency Rust engine (<= 8 threads, <= 4 GiB RAM)
cargo fmt --manifest-path native/Cargo.toml -p h017-spine-mixing -- --check
cargo clippy --manifest-path native/Cargo.toml -p h017-spine-mixing --all-targets --no-deps -- -D warnings
cargo test --manifest-path native/Cargo.toml -p h017-spine-mixing --release -q
native/target/release/h017-spine-mixing --threads 8 --out research/H017_spine_spreading_and_core_witness/native_results.json

# GitHub MathJax / CommonMark audit (0 static, 0 live GitHub issues)
python3 tests/test_markdown_mathjax.py --live-github research/H017_spine_spreading_and_core_witness/HYPOTHESIS.md research/H017_spine_spreading_and_core_witness/results.md
```
