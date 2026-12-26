# H016 — The Golden Bridge from Tilted Syracuse Atom Floors to Generalized Prime Krasikov–Lagarias Convergence and the Fermat-Quotient Multi-Step $L^2$ Barrier

- **Status:** `CLOSED` *(Track 1 `PROVEN` in `Mathlib4 v4.37.1` — `47` proved declarations, `0` `sorry`; Track 2 `H016-a (a1)` `INCONCLUSIVE` at finite `r <= 12` while `(a2)` separates `UNIFORM_FLOOR_SUPPORTED` in sub-critical interior from `POLYNOMIAL_DECAY_SUPPORTED` near `lam_crit`; `H016-b` identity verified to `<= 8.50e-16` with `eta_sign` `SUPPORTED_EMPIRICALLY` at `q = 13`, `INCONCLUSIVE` at `q = 5, 11`, and `REFUTED` at `q = 7`, while total Cauchy–Schwarz reduction reaches `eta_vs_cs = 0.0050–0.0188`)*
- **Origin:** Direct theoretical closure of the two open frontiers from [H015](../H015_generalized_kl_tilted_duality/results.md): (1) reducing unconditional convergence $`\lim_{k \to \infty} \lambda_k(q) = \lambda_{\mathrm{crit}}(q)`$ for non-Wieferich primes $q \ge 5$ to tilted-measure atom floors, and (2) characterizing the exact operator barrier behind the `> 1` 1-step triangle bound and the 2-step non-Wieferich Fermat-quotient orthogonality law extending `Lemma A3` of [H014](../H014_qadic_projective_measure/results.md).
- **Epistemic Scope:** Strictly separates `[PROVEN]` Track 1 Lean 4 theorems (`formal_mathlib/`, `Mathlib4 v4.37.1`) — including conditional convergence reductions and unconditional barrier/orthogonality laws — from `[OPEN]` Track 2 empirical diagnostics (`H016-a`, `H016-b`). Preserves `formal/`, `h013-kl-duality/`, `h014-adic-measure/`, and `h015-kl-tilted-dual/` completely untouched.

---

## 0. Stage 0b Multi-Portal Non-Duplication Audit (`2026-12-26`)

A full four-portal-family sweep (`arXiv`/`HAL`/`OSF`/`ResearchGate`, `Zenodo`/`Preprints.org`, `rStation`/`Lean4Human`/`r/Collatz`, and GitHub `.lean` code search + active watchlist check) established **`[OPEN / NO PRIOR PROOF FOUND IN CHECKED VENUES: arXiv, HAL, OSF, ResearchGate, Zenodo, Preprints.org, rStation, Lean4Human, r/Collatz, GitHub]`** for both H016 targets:

1. **Checked `q = 3` prior art (excluded, not duplicated):** Krasikov–Lagarias (2003, `arXiv:math/0205002`), `u/fourier_wren` (Oct 2026, rStation Paper 14 v3), N. El Jaouhari (Nov 2026, Zenodo `10.5281/zenodo.24143728`, `neljaouh/uniform-syracuse-atoms-lean`), S. A. R. Ali (Nov 2026, Zenodo `10.5281/zenodo.24605430`), L. Mazur (Sep 2026), I. Pang (`zenodo.25404243`), `lyapunov_weaver` (Nov 2026, `rstation.ai`), and J. Farrior & E. Sultanow (Dec 2026, `preprints.org`) — all restricted to `q = 3`.
2. **Checked `q >= 5` external repos (excluded, not duplicated):** A. D. Chronopoulos (Aug 2026, Preprints.org `10.20944/preprints202608.0627.v1`, unbiased singularity) and external Tier-0 unverified `EvanOman/collatz-lean` (pushed `2026-12-26`, up to `Wave285`, `SHA c143f83e`): `Wave246`–`Wave255` treat entropy / $L^k$ dimensions, slow unbiased Fourier lower bounds, biased Fourier decay for $`\rho \log q < \log 2`$, and non-`L^2` / non-`L^p` divergence for $`\alpha_p \ge 1`$, with **zero** theorems on generalized `q >= 5` KL convergence (`Wave19`–`Wave22` are `q = 3` only), unconditional $`L^2(\mathbb{Z}_q)`$ finiteness, the `tanh` 1-step barrier, or 2-step Fermat-quotient orthogonality.

---

## 1. Track 1 (`[PROVEN]` Target) — Lean 4 + `Mathlib4 v4.37.1` (`H016GoldenBridgeAndBarrier.lean`)

Single standalone module `formal_mathlib/CollatzAnalytic/H016GoldenBridgeAndBarrier.lean` (exported in `formal_mathlib/CollatzAnalytic.lean`, zero `sorry`, zero custom axioms, `#print axioms` strictly inside `[propext, Classical.choice, Quot.sound]`):

### Pillar 1 — The Multiscale Golden Bridge (`q >= 5` Non-Wieferich Primes, `c = +1`)

For every odd prime $q \ge 5$ satisfying the non-Wieferich hypothesis $`q^2 \nmid (2^{d_q} - 1)`$ ($`d_q := \mathrm{ord}_q(2)`$), every $`\lambda \in (1, \lambda_{\mathrm{crit}}(q))`$ with tilt $`\rho(\lambda) := 1 - \lambda^{-1} \in (0, 1)`$, and every level $m \ge 1$, define the rescaled base-coset tilted density lifted to $`[q^k]`$ ($m \le k$):

```math
f_m^{(\lambda)}(i) := q^{m - 1}\,\mathrm{rhoTilted}(q, \rho(\lambda), m)\big(\mathrm{proj}_m(i)\big), \qquad C_1(\lambda) := f_1^{(\lambda)} = \frac{1 - \lambda^{-1}}{1 - \lambda^{-d_q}}.
```

- **Theorem G1 (`exists_isFeasible_of_le_F_KL_q`):** For every $k \ge 2$, $`\lambda \in (1, 2]`$, and strictly positive $`c : \mathrm{Fin}(q^{k-1}) \to \mathbb{R}_{>0}`$, if $`\forall i,\; c(i) \le (F_{q, k, \lambda}\, c)(i)`$, then $`\tilde{c} := F_{q, k, \lambda}\, c`$ satisfies $`\tilde{c}(i) \le (G_{q, k, \lambda}\, \tilde{c})(i)`$ (by monotonicity of `f_KL_q`), yielding a normalized feasible vector for `IsFeasible_q` and hence $`\lambda \le \lambda_k(q)`$.
- **Theorem G2 (`F_KL_q_tilted_level_eq` & `golden_bridge_weighted_bound`):** For every $`\lambda \in (1, \lambda_{\mathrm{crit}}(q))`$, $k \ge 2$, and positive weights $`w_1, \dots, w_k > 0`$, the multiscale test vector $`c_k(i) := \sum_{m=1}^k w_m f_m^{(\lambda)}(i)`$ satisfies identically for every $`i \in \mathrm{Fin}(q^{k-1})`$:

```math
\big(F_{q, k, \lambda}\, c_k\big)(i) - c_k(i) \;\ge\; \sum_{m=2}^{k} \left(\frac{w_{m-1}}{\Phi_q(\lambda)} - w_m\right) f_m^{(\lambda)}(i) \;-\; w_1\, C_1(\lambda).
```

Whenever the right-hand side is nonnegative for all $i$, Theorem G1 immediately certifies $`\lambda \le \lambda_k(q)`$.
- **Corollary G3A (`tendsto_lambdaK_q_of_subexp_atom_floor` — No Valley Explosion, No Uniformity in $\lambda$):** Choosing geometric weights $`w_m = \Phi_q(\lambda)^{-(m-1)/2}`$, if for every fixed $`\lambda \in (1, \lambda_{\mathrm{crit}}(q))`$ the tilted densities avoid exponential valley explosion ($`\liminf_{k \to \infty} (\min_i f_k^{(\lambda)}(i))^{1/k} \ge 1`$, i.e., $`\alpha_{\max} = 1`$), then $`\lim_{k \to \infty} \lambda_k(q) = \lambda_{\mathrm{crit}}(q)`$ (and $`\lim_{k \to \infty} \gamma_k(q) = \gamma_{\mathrm{crit}}(q)`$).
- **Corollary G3B (`lambdaCrit_sub_lambdaK_q_le_inv_k` — Quantitative $`O_q(1/k)`$ Rate under Uniform Cesàro Floor):** Using strict concavity of $`\Phi_q`$ on $`[1, \lambda_{\mathrm{crit}}(q)]`$ (where $`\Phi_q'(\lambda_{\mathrm{crit}}(q)) > 0`$ and $`1 - \Phi_q(\lambda) \ge \Phi_q'(\lambda_{\mathrm{crit}}(q))(\lambda_{\mathrm{crit}}(q) - \lambda)`$) and uniform weights $`w_m = 1`$, if there exist $`\lambda_0 \in (1, \lambda_{\mathrm{crit}}(q))`$ and $`\beta > 0`$ such that $`\frac{1}{k-1}\sum_{m=2}^k f_m^{(\lambda)}(i) \ge \beta`$ for all $`\lambda \in [\lambda_0, \lambda_{\mathrm{crit}}(q))`$, $k \ge 2$, $i$, then there exists $`M_q > 0`$ such that $`\lambda_{\mathrm{crit}}(q) - \lambda_k(q) \le M_q / k`$ for all $k \ge 2$.
- **Corollary G3C (`lambdaCrit_sub_lambdaK_q_le_log_div_k` — Quantitative $`O_q(\log k / k)`$ Rate under Polynomial Floor):** Using geometric weights $`w_m = \Phi_q(\lambda)^{-(m-1)/2}`$, if there exist $`\lambda_0 \in (1, \lambda_{\mathrm{crit}}(q))`$, $`c > 0`$, and $`A \ge 0`$ such that $`\min_i f_k^{(\lambda)}(i) \ge c\, k^{-A}`$ for all $`\lambda \in [\lambda_0, \lambda_{\mathrm{crit}}(q))`$, $k \ge 2$, then there exists $`M_q > 0`$ such that $`\lambda_{\mathrm{crit}}(q) - \lambda_k(q) \le M_q \log k / k`$ for all $k \ge 2$.

### Pillar 2 — Universal 1-Step Operator Barrier & 2-Step Non-Wieferich Fermat-Quotient Orthogonality

- **Theorem B1 (`one_step_triangle_barrier_all_rho`):** For every odd integer $q \ge 3$ ($`d_q = \mathrm{ord}_q(2) \ge 2`$) and every real $`\rho \in (0, 1)`$, writing $`1 - \rho = e^{-x}`$ ($x > 0$),

```math
\alpha_2(q, \rho)\,\frac{1 + (1 - \rho)^{d_q}}{1 - (1 - \rho)^{d_q}} = \frac{q}{d_q} \cdot \frac{d_q \tanh(x / 2)}{\tanh(d_q x / 2)} \;>\; \frac{q}{d_q} \;>\; 1.
```

Hence no 1-step `Lemma A3` triangle bound (or spatial Jensen bound) can ever establish $`L^2(\mathbb{Z}_q)`$ finiteness for any odd $q \ge 3$ and any $`\rho \in (0, 1)`$.
- **Theorem B2 (`two_step_fermat_quotient_orthogonality` & `two_step_diag_vanishes_of_non_wieferich`):** Extending `H014FourierShells.lean`'s `shellIP` convention to general tilt $`\rho \in (0, 1)`$ for every odd $q \ge 3$, every level $r \ge 3$, and every multiple $`k = m d_q`$ ($m \ge 1$) with Fermat quotient $`w_k := (2^k - 1)/q`$, unfolding $`\phi_{r-1}`$ via its Neumann expansion ($`n_1, n_2 \ge 0`$) and summing over the $q$ top-digit lifts $`s = t + j q^{r-2}`$ ($`t \in S_{r-2}`$) annihilates every pair $`(n_1, n_2)`$ identically unless

```math
-2 w_k + 2^{-n_1} - 2^{-n_2} \equiv 0 \pmod{q}.
```

Because $`w_{m d_q} \equiv m w_{d_q} \pmod{q}`$, for every non-Wieferich odd prime $q$ the entire diagonal $`n_1 = n_2`$ vanishes identically whenever $`q \nmid m`$. For $`r \ge 4`$, the residual multiplicative shift $`2^{-k}`$ is preserved inside $`\phi_{r-2}(2^{-(k + n_1 + 1)} t)`$.

---

## 2. Track 2 (`[OPEN]` Target) — Falsifiable Empirical Diagnostics (`H016-a` & `H016-b`)

Implemented via an exact Python oracle (`experiment.py`, `test_experiment.py`) cross-checked to `< 1e-12` against a dedicated zero-dependency Rust engine (`native/crates/h016-golden-bridge/`, `#![forbid(unsafe_code)]`, `std` + `collatz-core`, `<= 8` threads, `<= 4 GiB` RAM cap; estimated peak `< 550 MiB`).

### `H016-a`: Tilted Atom-Floor Regime (`1A` vs. `1B` vs. `1C`) Across Supercritical $`\lambda \in (1, \lambda_{\mathrm{crit}}(q)]`$
- **Exact Base-Coset Ranges ($`O(q^{r-1})`$ memory):** `q = 5: r = 1..12` ($`48.8\text{M}`$), `q = 7: r = 1..10` ($`40.4\text{M}`$), `q = 11: r = 1..8` ($`19.5\text{M}`$), `q = 13: r = 1..7` ($`4.83\text{M}`$), evaluated at `3` tilt points per prime: `mid` ($`\lambda = (1 + \lambda_{\mathrm{crit}})/2`$), `sub90` ($`\lambda = 0.1 + 0.9\,\lambda_{\mathrm{crit}}`$), and `crit` ($`\lambda = \lambda_{\mathrm{crit}}(q)`$). Also certifies explicit Golden Bridge lower bounds $`\lambda_{\mathrm{geom}}(k), \lambda_{\mathrm{1line}}(k) \le \lambda_F(k) \le \lambda_k(q)`$ on overlapping small levels.
- **Pre-Registered Falsification Criteria (per `(q, regime)`):**
  Let $`\alpha_{\max}^{(r)} := 1 - \frac{\log(\min_i f_r^{(\lambda)}(i))}{r \log q}`$ and local increment $`\Delta_r := -\frac{\log(\min_i f_r) - \log(\min_i f_{r-1})}{\log q}`$:
  - **`(a1)` No Exponential Valley Explosion ($`\alpha_{\max} = 1`$, Corollary G3A input):** **`SUPPORTED_EMPIRICALLY`** iff $`\alpha_{\max}^{(r)}`$ decreases monotonically over the top `4` levels with $`\alpha_{\max}^{(r_{\max})} \le 1.05`$ and top-3 local increments $`\Delta_r < 0.05`$; **`REFUTED`** iff top-3 local increments are non-decreasing and $`\ge 0.10`$; **`INCONCLUSIVE`** otherwise.
  - **`(a2)` Uniform Floor (Corollary G3B) vs. Polynomial Decay (Corollary G3C):** Let $`\sigma_r := \min_i f_r / \min_i f_{r-1}`$ and fit log-log OLS $`\log(\min_i f_r) \approx c_0 - A \log r`$ over the top `4` levels. Classify **`UNIFORM_FLOOR_SUPPORTED`** iff top-3 $`\sigma_r`$ increase monotonically toward `1` with $`\sigma_{r_{\max}} \ge 0.92`$ and $`\min_i f_{r_{\max}} > 0.01`$; **`POLYNOMIAL_DECAY_SUPPORTED`** iff OLS satisfies $`R^2 \ge 0.95`$, $`A \in [0.25, 3.0]`$, and $`\sigma_{r_{\max}} < 0.92`$; **`INCONCLUSIVE`** otherwise.

### `H016-b`: Exact 2-Step Non-Wieferich Orthogonality & Destructive Sign-Cancellation Ratio
- **Exact Shell Ranges ($`O(q^r)`$ memory, `< 10 MiB`):** `q = 5: r = 3..6` ($`5^6 = 15{,}625`$), `q = 7: r = 3..5` ($`16{,}807`$), `q = 11: r = 3..4` ($`14{,}641`$), `q = 13: r = 3..4` ($`28{,}561`$), computing $`w_{m d_q} \bmod q = m w_{d_q} \bmod q`$ without `u128` overflow.
- **Pre-Registered Verification & Falsification Criteria:**
  - Exact 2-step identity residual `< 1e-12` and diagonal ($`n_1 = n_2`$) leakage `< 1e-13` at $`k = d_q, 2 d_q`$.
  - Sign-cancellation ratio across surviving resonant pairs $`\eta_{\mathrm{sign}}(q, r) := \lvert \mathrm{Re}\langle U^{d_q} h_r, h_r \rangle \rvert / \sum_{\text{res}} \lvert \mathrm{classTerm}_{i, j} \rvert`$: **`SUPPORTED_EMPIRICALLY`** for destructive inter-pair interference iff $`\eta_{\mathrm{sign}}(q, r_{\max}) \le 0.25`$ across `q = 5, 7, 11, 13`; **`REFUTED`** iff $`\eta_{\mathrm{sign}}(q, r_{\max}) \ge 0.75`$; **`INCONCLUSIVE`** otherwise.
  - Complementary 3-factor decomposition against the 2-step Cauchy–Schwarz upper bound $`\mathrm{CS}_2`$: $`\eta_{\mathrm{vs\_CS}} := \lvert \mathrm{Re}\langle U^{d_q} h_r, h_r \rangle \rvert / \mathrm{CS}_2 = \eta_{\mathrm{sign}} \cdot (\sum_{\text{res}} \lvert \mathrm{classTerm} \rvert / \sum \lvert t\text{-terms} \rvert) \cdot (\sum \lvert t\text{-terms} \rvert / \mathrm{CS}_2)`$, isolating inter-pair sign cancellation, pure intra-shell $`S_{r-2}`$ phase cancellation, and Cauchy–Schwarz/triangle slack.
