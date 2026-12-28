# H017 — Non-Wieferich Spine Spreading, Monotone Minimum Dichotomy, and Constructive `CoreWitness_q` Reductions to the Generalized Prime Krasikov–Lagarias Golden Bridge

- **Status:** `CLOSED` *(Track 1 `PROVEN` in `Mathlib4 v4.37.1` — `41` proved public declarations including mid-experiment Pillar 1E `L^inf` blow-up no-go, `0` `sorry`; Track 2 `H017-a` `L1_MIXING_SUPPORTED` in `12/12` sweeps while `Linf_SHORTCUT` splits at `q * rho(lam) = 1`; `H017-b` `0` antitone and `0` `S1` spreading violations)*
- **Origin:** Unitary Rumbo B attack on Open Frontier #1 of [H016](../H016_golden_bridge_and_barrier/results.md): closing unconditional convergence $`\lim_{k \to \infty} \lambda_k(q) = \lambda_{\mathrm{crit}}(q)`$ (and quantitative $`O_q(1/k)`$ rates) for non-Wieferich odd primes $q \ge 5$ (`c = +1`) by discharging the open linear atom-floor inputs (`G3A` / `G3B`) of the Golden Bridge already formalized in `formal_mathlib/CollatzAnalytic/H016GoldenBridgeAndBarrier.lean`.
- **Explicit Scope Boundary:** Strictly excludes Rumbo A (multi-step Fourier cancellation for $`L^2(\mathbb{Z}_q)`$ finiteness at $q \ge 7$, reserved for `H018`, which fails structurally at $q = 5$ where $`\alpha_2 = 1.1092 > 1`$). Preserves `formal/` (`Init`-only `v4.36.0`), `src/collatz_lab/`, and native crates `h013`–`h016` completely untouched.
- **Epistemic Scope:** Strictly separates `[PROVEN]` Track 1 Lean 4 theorems (`formal_mathlib/CollatzAnalytic/H017SpineSpreadingAndCoreWitness.lean`, `Mathlib4 v4.37.1`, `0` external dependencies) from `[OPEN]` / `[EMPIRICAL]` Track 2 diagnostic sweeps (`H017-a` and `H017-b`).

---

## 0. Stage 0b Multi-Portal & Tier-0 Non-Duplication Audit (`2026-12-28`)

A full four-portal-family sweep (`arXiv`/`HAL`/`OSF`/`ResearchGate`, `Zenodo`/`Preprints.org`, `rStation`/`Lean4Human`/`r/Collatz`, and GitHub `.lean` code search) plus Tier-0 remote inspection of the active watchlist established **`[OPEN / NO PRIOR PROOF FOUND IN CHECKED VENUES: arXiv, HAL, OSF, ResearchGate, Zenodo, Preprints.org, rStation, Lean4Human, Reddit r/Collatz, GitHub]`** for tilted $q$-adic Syracuse atom floors ($q \ge 5$, $`\rho \log q < \log 2`$), non-Wieferich spine spreading, $`\alpha_{\max} = 1`$, and generalized prime KL convergence $`\lambda_k(q) \to \lambda_{\mathrm{crit}}(q)`$:

1. **Checked `q = 3` prior art (excluded, not duplicated):**
   - N. El Jaouhari (`neljaouh/uniform-syracuse-atoms-lean`, `SHA e4a195f873`, Lean `v4.30.0-rc2`, `0` `sorry`, `0` `native_decide`; Zenodo `10.5281/zenodo.24143728`): proves uniform Syracuse atom floors and `q = 3` KL $`O(1/k)`$ strictly at $q = 3$, $`\rho = 1/2`$, using primitivity of $2 \bmod 3^{m+1}$ (`BoundedInverse` + `Criterion`) and Tao's `Prop. 1.14` $`L^1`$ mixing (`SelectedCoreWitness`). For $q \ge 5$, $2$ is not generally a primitive root mod $q$ (e.g., $`d_7 = 3 < 6`$ leaves `4/7` dead classes in `tauQ`), so `H017` replaces primitivity with non-Wieferich cyclic-spine transitivity (`shiftQ_orbit_surj`) and branch bijectivity (`tauQOfExp_bijective`).
   - S. A. R. Ali (`Abd0r/syracuse-tilted-fourier-decay`, `SHA 1f23e11f3b`, Zenodo `24605430`), `u/fourier_wren` (rStation Paper 14 v3), R. Banthia (`anotb/collatz-density`, `SHA 39759688d4`, `k4/interval.tex` §3.1 finite 5-step exceptional-set squaring), `AxiomMath/CollatzPositiveDensity` (`c2e1f71e5a`), `msharpe248/collatz` (`ec8174b567`), `Menta2357/collatz-classical` (`ccc561db3a`), and `LeanPool/lean-pool` (`KrasikovGen`) — all restricted to `q = 3` or finite certificates.
2. **Checked `q >= 5` external work (excluded, not duplicated):**
   - A. D. Chronopoulos (Aug 2026, Preprints.org `10.20944/preprints202608.0627.v1`): unbiased $`\rho = 1/2`$ singularity only.
   - `EvanOman/collatz-lean` (`SHA 7817f37928`, up to `Wave 298`, `14` commits past `c143f83e` / `Wave 285`, external Tier-0 unverified): `Wave 252` claims biased superpolynomial pointwise Fourier decay $`O_A(m^{-A})`$ for odd $q \ge 3$ with $`\rho \log q < \log 2`$; `Wave 286`–`298` treat `q = 3` tilted $L^p$ / clopen surjectivity (`Wave 292`) and `q`-adic tree–walk duality / Wieferich branching collapse (`Wave 293`), with **zero** theorems on tilted `q >= 5` atom floors, spine spreading, `CoreWitness_q`, $`\alpha_{\max} = 1`$, or `q >= 5` KL convergence. `H017` does not duplicate `Wave 252`.

---

## 1. Track 1 (`[PROVEN]` Target) — Lean 4 + `Mathlib4 v4.37.1` (`H017SpineSpreadingAndCoreWitness.lean`)

Single standalone module `formal_mathlib/CollatzAnalytic/H017SpineSpreadingAndCoreWitness.lean` (exported in `formal_mathlib/CollatzAnalytic.lean`, zero `sorry`, zero custom axioms, `#print axioms` strictly inside `[propext, Classical.choice, Quot.sound]`), importing `H016GoldenBridgeAndBarrier`.

Throughout, let $q \ge 5$ be a non-Wieferich odd prime ($`q^2 \nmid (2^{d_q} - 1)`$, $`d_q := \mathrm{ord}_q(2)`$), $`\lambda > 1`$, and let the top-level rescaled base-coset tilted density be

```math
f_k^{(\lambda)}(i) := \mathrm{tiltedDensity\_q}(q, k, k, \lambda, i) = q^{k - 1}\,\mathrm{rhoTilted}(q, 1 - \lambda^{-1}, k)(i), \qquad i \in \mathrm{Fin}(q^{k - 1}),\quad k \ge 1,
```

with level-1 value $`C_1(q, \lambda) = (1 - \lambda^{-1}) / (1 - \lambda^{-d_q})`$, level minimum $`m_k(q, \lambda) := \min_i f_k^{(\lambda)}(i)`$, and modular projection $`\mathrm{proj}_{k, m}(i) := i \bmod q^{m - 1}`$ (`projToQ`).

### Pillar 1A — Exact Non-Wieferich Spine Spreading (`S1`–`S2`)

- **Lemma `projToQ_shiftQ_iter` & Marginal Pullback (`tiltedDensity_q_fiber_avg_one` & `tiltedDensity_q_pullback_ge`):** For $`2 \le m \le k`$ and $t \in \mathbb{N}$, $`\mathrm{proj}_{k, m}(S^t i) = S^t(\mathrm{proj}_{k, m}(i))`$; for any $`1 \le m \le k`$ and $`r \in \mathrm{Fin}(q^{m - 1})`$, $`f_m^{(\lambda)}(r)`$ equals the exact average of $`f_k^{(\lambda)}(z)`$ over the $`q^{k - m}`$ lifts $z$ projecting to $r$ (iterating `rhoTilted_marginal_consistent`).
- **Theorem S1 (`spine_spreading_single_level_of_exp` & `spine_spreading_single_level`):** For every $m \ge 1$, $k \ge m + 1$, $`\lambda > 1`$, cylinder $`u_0 \in \mathrm{Fin}(q^{m - 1})`$, branch exponent $`e \in \mathrm{Fin}(d_q)`$, and $`\kappa \ge 0`$, if $`f_{k - 1}^{(\lambda)}(y) \ge \kappa`$ for all $`y \in \mathrm{Fin}(q^{k - 2})`$ with $`\mathrm{proj}_{k - 1, m}(y) = u_0`$, then for **every** $`i \in \mathrm{Fin}(q^{k - 1})`$:

```math
f_k^{(\lambda)}(i) \;\ge\; \frac{1}{1 - \lambda^{-d_q q^{k - 1}}}\,\lambda^{-d_q (q^m - 1) - e}\,q\,(1 - \lambda^{-1})\,\kappa \;\ge\; \lambda^{-d_q (q^m - 1) - e}\,q\,(1 - \lambda^{-1})\,\kappa.
```

Setting $e = 0$ yields the sharp spreading constant $`\beta_{\mathrm{sp}}(q, \lambda, m, \kappa) := \lambda^{-d_q (q^m - 1)}\,q\,(1 - \lambda^{-1})\,\kappa`$, valid for every non-Wieferich prime $q \ge 5$ regardless of dead leaves (`q7_dead_leaves`, etc.).
- **Theorem S2 (`spine_spreading_persistent`):** If $`(m, u_0, \kappa)`$ ($m \ge 1$, $`\kappa > 0`$) is a **persistent positive cylinder** — i.e., $`\forall \ell \ge m,\; \forall y \in \mathrm{Fin}(q^{\ell - 1}),\; \mathrm{proj}_{\ell, m}(y) = u_0 \implies f_\ell^{(\lambda)}(y) \ge \kappa`$ — then for **every** $k \ge 1$ and **every** $`i \in \mathrm{Fin}(q^{k - 1})`$,

```math
f_k^{(\lambda)}(i) \;\ge\; \beta_{\mathrm{sp}}(q, \lambda, m, \kappa) \;>\; 0,
```

where $k \ge m + 1$ follows from Theorem S1 and $`1 \le k \le m`$ follows with the exact same constant by marginal pullback from level $m + 1$.

### Pillar 1B — Monotone Minimum Dichotomy & Fekete–`C1_q` Obstruction (`M1`–`M2`)

- **Theorem M1 (`minTiltedDensity_q_antitone`, `exists_minTiltedDensity_q_limit`, `uniform_floor_iff_persistent_cylinder`):** The sequence $`k \mapsto m_k(q, \lambda)`$ is antitone on $k \ge 1$ with $`0 < m_k(q, \lambda) \le C_1(q, \lambda)`$. Hence the exact limit $`\ell(q, \lambda) := \lim_{k \to \infty} m_k(q, \lambda) \in [0, C_1(q, \lambda)]`$ exists unconditionally, and $`\ell(q, \lambda) > 0`$ holds if and only if there exists a persistent positive cylinder on the base coset.
- **Theorem M2 (`C1_q_lt_one_of_prime_five` & `fekete_supermult_obstruction`):** Because $`d_q \ge 2`$ for every odd prime $q \ge 5$, $`C_1(q, \lambda) < 1`$ strictly for all $`\lambda > 1`$, hence $`m_k(q, \lambda) \le C_1(q, \lambda) < 1`$ for all $k \ge 1$. Consequently, letting $`\delta_0 := -\log C_1(q, \lambda) > 0`$, any pure Fekete supermultiplicative lower bound $`a_k = a_1^k`$ with $`0 < a_1 \le C_1(q, \lambda)`$ satisfies $`a_k < e^{-\delta k}`$ for every $`\delta \in (0, \delta_0)`$ and every $k \ge 1$, formally proving that supermultiplicativity alone cannot discharge `G3A` without a separate sub-exponential base-scale input.

### Pillar 1C — Quantifier-Exact Bridges into `H016` Golden Bridge (`B_G3A` & `B_G3B`)

- **Theorem `B_G3A` (`tendsto_lambdaK_q_of_dynamic_cylinder` & `tendsto_lambdaK_q_of_persistent_cylinder` — No Uniformity in $\lambda$):** If for each fixed $`\lambda \in (1, \lambda_{\mathrm{crit}}(q))`$ there exist sequences $`m_k \ge 1`$ satisfying $`q^{m_{k - 1}} / k \to 0`$ (permitting dynamically growing cylinder depths $`m_k \le \log_q k - \omega(1)`$, strictly weaker than $`o(\log k)`$), cylinders $`u_k \in \mathrm{Fin}(q^{m_k - 1})`$, and floors $`\kappa_k > 0`$ satisfying $`\forall \delta > 0,\; \exists K,\; \forall k \ge K,\; e^{-\delta k} \le \kappa_k`$ such that $`f_k^{(\lambda)}(y) \ge \kappa_k`$ whenever $`\mathrm{proj}_{k, m_k}(y) = u_k`$, then Corollary `G3A` of `H016` yields $`\lim_{k \to \infty} \lambda_k(q) = \lambda_{\mathrm{crit}}(q)`$. In particular, a persistent positive cylinder for each fixed $`\lambda \in (1, \lambda_{\mathrm{crit}}(q))`$ (with no uniformity in $\lambda$) immediately closes $`\lim_{k \to \infty} \lambda_k(q) = \lambda_{\mathrm{crit}}(q)`$.
- **Theorem `B_G3B` (`lambdaCrit_sub_lambdaK_q_le_inv_k_of_uniform_cylinder` — Exact $`O_q(1/k)`$ Rate):** If there exist $`\lambda_0 \in (1, \lambda_{\mathrm{crit}}(q))`$, $m \ge 1$, and $`\kappa > 0`$ such that every $`\lambda \in [\lambda_0, \lambda_{\mathrm{crit}}(q))`$ admits a persistent cylinder $`u_0(\lambda) \in \mathrm{Fin}(q^{m - 1})`$ with floor $`\kappa`$, then Theorem S2 gives the uniform lower bound $`\beta_0 := (\lambda_{\mathrm{crit}}(q))^{-d_q (q^m - 1)}\,q\,(1 - \lambda_0^{-1})\,\kappa > 0`$ for **all** $k \ge 1$ and $`\lambda \in [\lambda_0, \lambda_{\mathrm{crit}}(q))`$, discharging `H016` Corollary `G3B` directly to prove $`\lambda_{\mathrm{crit}}(q) - \lambda_k(q) \le M_q / k`$ for all $k \ge 2$.

### Pillar 1D — Constructive Cylinder-Extraction Criteria (`E1` & `E2`)

Because summable $`L^1`$ fiber total variation alone does not rule out dense measure-zero holes (fat Cantor counterexample), cylinder extraction is formalized via two sharp pointwise stabilization criteria:

- **Theorem E1 (`persistent_cylinder_of_summable_linf_tv` & `tendsto_lambdaK_q_of_summable_linf_tv`):** Define the one-step $`L^\infty`$ fiber oscillation

```math
\mathrm{TV}_1^{(\infty)}(q, \lambda, k) := \max_{i \in \mathrm{Fin}(q^k)} \left\lvert f_{k + 1}^{(\lambda)}(i) - f_k^{(\lambda)}\big(\mathrm{proj}_{k + 1, k}(i)\big) \right\rvert.
```

If $`\sum_{k = 1}^{\infty} \mathrm{TV}_1^{(\infty)}(q, \lambda, k) < \infty`$, then choosing $`K_0`$ with tail strictly below $`C_1(q, \lambda) / 2`$ and any residue $`u_0 \in \mathrm{Fin}(q^{K_0 - 1})`$ attaining $`f_{K_0}^{(\lambda)}(u_0) \ge C_1(q, \lambda)`$ (guaranteed since the mean of $`f_{K_0}`$ equals $`C_1`$) yields a persistent positive cylinder at depth $`K_0`$ with explicit floor $`\kappa = C_1(q, \lambda) / 2`$.
- **Structure `CoreWitnessQ` & Theorem E2 (`persistent_cylinder_of_coreWitnessQ` & `tendsto_lambdaK_q_of_coreWitnessQ`):** Generalized $q \ge 5$ tilted analogue of El Jaouhari's `CoreWitness`: a monotone schedule of depths $`d_N \to \infty`$ ($`d_N \ge 1`$), lower approximants $`g_N : \mathrm{Fin}(q^{d_N - 1}) \to \mathbb{R}`$ with $`g_N \le f_{d_N}^{(\lambda)}`$, positive mean mark $`q^{-(d_N - 1)} \sum_i g_N(i) \ge \mu_0 > 0`$, and summable pointwise increments $`\lvert g_{N + 1}(z) - g_N(\mathrm{proj}(z)) \rvert \le \Delta_N`$ ($`\sum_N \Delta_N < \infty`$). Proves unconditionally that any `CoreWitnessQ` produces a persistent positive cylinder at depth $`d_{N_0}`$ with floor $`\kappa = \mu_0 / 2`$ across **all** levels $`\ell \ge d_{N_0}`$ (covering intermediate levels $`d_{N_0} \le \ell < d_N`$ via marginal consistency), isolating the exact remaining `[OPEN]` analytic input (`SelectedPrefixes_q` + high-order $`L^1`$ mixing).

---

## 2. Track 2 (`[OPEN]` / `[EMPIRICAL]` Target) — Fiber Mixing Dichotomy & Cylinder-Floor Diagnostics (`H017-a` & `H017-b`)

Implemented via an exact Python oracle (`experiment.py`, `test_experiment.py`) cross-checked to `< 1e-12` against a dedicated zero-dependency Rust engine (`native/crates/h017-spine-mixing/`, `#![forbid(unsafe_code)]`, `std` + `collatz-core`, `<= 8` threads, `<= 4 GiB` RAM cap; estimated peak `< 550 MiB` RSS across all four primes).

- **Exact Base-Coset Sweep Ranges:** `q = 5: r = 1..12` ($`48.8\text{M}`$), `q = 7: r = 1..10` ($`40.4\text{M}`$), `q = 11: r = 1..8` ($`19.5\text{M}`$), `q = 13: r = 1..8` ($`62.7\text{M}`$ — adding an 8th level over `H016` while keeping peak pair buffers `< 520 MiB`), evaluated at `mid`, `sub90`, and `crit` tilts matching `H016`.
- **`H017-a` — Fiber Oscillation Dichotomy ($`L^1`$ vs. $`L^2`$ vs. $`L^\infty`$):** Measure at each level $r \ge 2$:

```math
\mathrm{TV}_1^{(p)}(r) := \left(\frac{1}{q^{r - 1}} \sum_{i = 0}^{q^{r - 1} - 1} \left\lvert f_r^{(\lambda)}(i) - f_{r - 1}^{(\lambda)}\big(\mathrm{proj}_{r, r - 1}(i)\big) \right\rvert^p\right)^{1/p} \quad (p \in \lbrace 1, 2 \rbrace),
```

alongside $`\mathrm{TV}_1^{(\infty)}(r)`$ and coarse-anchor $`L^1`$ drift $`\mathrm{TV}_{\mathrm{anchor}}^{(1)}(m_0, r)`$ ($`m_0 \in \lbrace 2, 3 \rbrace`$).
  - **Pre-Registered Empirical Diagnostic Thresholds (`[EMPIRICAL]`, finite-range screens, not asymptotic proofs):**
    - **`Linf_SHORTCUT_SUPPORTED`:** $`\mathrm{TV}_1^{(\infty)}(r)`$ decreases strictly over the top `4` levels with log-log decay slope $`p_\infty \ge 1.15`$ ($`R^2 \ge 0.90`$) or geometric contraction ratio $`\mathrm{TV}_1^{(\infty)}(r) / \mathrm{TV}_1^{(\infty)}(r - 1) \le 0.85`$ over the top `3` levels (indicating Theorem E1's direct $`L^\infty`$ shortcut is viable in that regime).
    - **`Linf_SHORTCUT_REFUTED`:** $`\mathrm{TV}_1^{(\infty)}(r)`$ is non-decreasing over the top `3` levels or exceeds $`1.5 \cdot \mathrm{TV}_1^{(\infty)}(r_{\max} - 3)`$ (confirming that dense spikes or unbounded $`L^\infty`$ fluctuations force `CoreWitnessQ` smoothing rather than raw Theorem E1).
    - **`L1_MIXING_SUPPORTED`:** $`\mathrm{TV}_1^{(1)}(r)`$ decreases strictly over the top `4` levels with ratio $`\le 0.95`$ and positive log-log decay slope $`p_1 \ge 0.50`$ ($`R^2 \ge 0.90`$); **`REFUTED`** if non-decreasing over the top `3` levels; **`INCONCLUSIVE`** otherwise.
- **`H017-b` — Optimal Cylinder Floors, Fixed-Cylinder Persistence, & Theorem S1 Verification:**
  - Verify antitone monotonicity $`m_r \le m_{r - 1} \le C_1(q, \lambda) < 1`$ (`0` violations up to `1e-13` rounding) and verify Theorem S1's exact spine-spreading lower bound $`\beta_{\mathrm{sp}}(m, r) \le m_r`$ across all cylinder depths $`m \in \lbrace 1, 2, 3, 4 \rbrace`$ ($`m < r`$).
  - Track both the adaptive optimal cylinder floor $`\kappa^{\ast}(m, r) := \max_{u \in \mathrm{Fin}(q^{m - 1})} \min_{z \mapsto u} f_r^{(\lambda)}(z)`$ and the **fixed-cylinder** persistence floor $`\kappa_{\mathrm{fix}}(m, r) := \min_{z \mapsto u^{\ast}(m, m + 1)} f_r^{(\lambda)}(z)`$ for the cylinder selected at level $m + 1$.
  - **Pre-Registered Empirical Diagnostic Thresholds (`[EMPIRICAL]`):** **`PERSISTENT_CYLINDER_SUPPORTED`** at depth $m$ if $`\kappa_{\mathrm{fix}}(m, r_{\max}) > 0.05 \cdot C_1(q, \lambda)`$ and top-3 persistence ratios $`\kappa_{\mathrm{fix}}(m, r) / \kappa_{\mathrm{fix}}(m, r - 1)`$ increase monotonically toward `1` with final ratio $`\ge 0.92`$; else **`CYLINDER_DECAY_WARNING`** if log-linear slope of $`\kappa^{\ast}(m, r)`$ over the top `4` levels is $`< -0.05`$ with $`R^2 \ge 0.95`$ (with an independent `decay_warning_flag` logged in `results_summary.json` whenever both criteria fire simultaneously); **`INCONCLUSIVE`** otherwise.
