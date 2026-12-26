# H015 — Generalized Prime `q >= 5` Krasikov–Lagarias Hierarchy, Universal `q = 4` Transcritical Bifurcation, and Tilted-Measure Linearized Duality

- **Status:** `CLOSED` *(Track 1 `PROVEN` in `Mathlib4 v4.37.1` across `2` modules / `221` proved declarations; Track 2 `H015-a` and `H015-b` `SUPPORTED_EMPIRICALLY` across all four non-Wieferich primes `q = 5, 7, 11, 13`)*
- **Origin:** Stage 0b multi-portal literature sweep (`arXiv`/`HAL`/`OSF`/`ResearchGate`, `Zenodo`/`Preprints.org`, `rStation`/`Lean4Human`/`r/Collatz`, and direct GitHub `.lean` code search) extending [H013](../H013_kl_spine_duality/results.md) and [H014](../H014_qadic_projective_measure/results.md).
- **Epistemic Scope:** Strictly separates `[PROVEN]` Track 1 machine-checked Lean 4 theorems (`formal_mathlib/`, `Mathlib4 v4.37.1`) from `[OPEN]` Track 2 falsifiable empirical investigations (`H015-a` and `H015-b`). Preserves `formal/` (`Init`-only `v4.36.0`), `native/crates/h013-kl-duality/`, and `native/crates/h014-adic-measure/` completely untouched.

---

## 0. Stage 0b Prior-Art Audit & Non-Duplication Boundary

A full four-portal-family sweep plus coordinator GitHub `.lean` code search (completed `2026-12-26`) established the following prior-art boundary:

1. **`q = 3` KL hierarchy and `L^p` integrability (`[SATURATED]` — excluded):** `u/fourier_wren` (Oct 2026, rStation Paper 14 v3) and N. El Jaouhari (Nov 2026, Zenodo `10.5281/zenodo.24143728`, `neljaouh/uniform-syracuse-atoms-lean`) already proved the all-`k` `q = 3` KL hierarchy, $`\lambda_k(3) \to 2`$ with $`O(1/k)`$ upper bound, and exact `q = 3` $L^p$ integrability ($`p_{\ast} = 2`$). S. A. R. Ali (Nov 2026, Zenodo `10.5281/zenodo.24605430`) formalized tilted `q = 3` Fourier decay.
2. **External `q >= 5` Syracuse measure repos detected in Stage 0b (`[DO NOT DUPLICATE]`):**
   - A. D. Chronopoulos (Aug 2026, Preprints.org `10.20944/preprints202608.0627.v1`) proved unbiased `q >= 5` mutual singularity and similarity dimension $`2 / \log_2 q`$ on paper (first formalized in Lean 4 in our [H014](../H014_qadic_projective_measure/results.md)).
   - `EvanOman/collatz-lean` (commit `e7008a06327316edbbddc69b5fdcf9c5bfd69b01`, pushed `2026-12-26`, Lean `v4.36.0`, Tier 0 header/grep inspected — **external unverified** in our local kernel) contains `Wave246`–`Wave255` claiming exact entropy dimension $`D_1(\mu_q) = \min(1, 2/\log_2 q)`$, exact $`L^k`$ Rényi dimension $`D_k(\mu_q)`$ for $k > 1$, slow Fourier lower bound $`\dim_F(\mu_q) = 0`$, biased $`q`$-adic Fourier decay for $`\rho \log q < \log 2`$, and universal non-`L^2` / non-`L^p` divergence for $`\alpha_p(q, \rho) \ge 1`$. Its KL modules (`Wave19`–`Wave22`) cover `q = 3` only.
3. **Genuinely Open Core of `H015` (`[OPEN / NO PRIOR PROOF FOUND IN CHECKED VENUES: arXiv, HAL, OSF, ResearchGate, Zenodo, Preprints.org, rStation, Lean4Human, r/Collatz, GitHub]`):**
   - No paper or Lean repository in any checked venue formalizes the generalized non-Wieferich prime `q >= 5` Krasikov–Lagarias hierarchy (`T1–T4`, `T5b`), proves the universal real `q > 4` transcritical bifurcation, proves the exact linearized-operator duality $`A_{q, k, \lambda_{\mathrm{crit}}} \leftrightarrow \pi_\infty^{(q, \rho_{\mathrm{crit}})}`$, proves the universal supercritical tilt inequality $`\rho_{\mathrm{crit}}(q)\log q < \log 2`$ and closed-form $L^2$ diagonal threshold $`q_2 = 3 + 2\sqrt{2}`$, or tests convergence $`\lim_{k \to \infty} \lambda_k(q) = \lambda_{\mathrm{crit}}(q)`$ and off-diagonal phase cancellation of $`\pi_\infty^{(q, \rho_{\mathrm{crit}})}`$ across $`q_2`$.
   - `H015` explicitly **prunes** any generic biased Fourier decay or generic non-`L^p` divergence theorems already covered by `Wave252`/`Wave253`/`Wave255`.

---

## 1. Exact Mathematical Setup (`c = +1`, Odd Primes `q >= 5`)

For any real $q > 4$, define the generalized Krasikov–Lagarias balance function

```math
\Phi_q(\lambda) := \frac{q(\lambda - 1)}{\lambda^{\log_2 q}}, \qquad \Phi_q(2^\gamma) = q^{1 - \gamma}(2^\gamma - 1).
```

Let $`\gamma_{\mathrm{crit}}(q) \in (0, 1)`$ denote the unique root of $`\Phi_q(2^\gamma) = 1`$ (equivalently $`2^\gamma - 1 = q^{\gamma - 1}`$), with critical eigenvalue $`\lambda_{\mathrm{crit}}(q) := 2^{\gamma_{\mathrm{crit}}(q)} \in (1, 2)`$, critical geometric tilt parameter

```math
\rho_{\mathrm{crit}}(q) := 1 - 2^{-\gamma_{\mathrm{crit}}(q)} = 1 - \lambda_{\mathrm{crit}}(q)^{-1} \in (0, 1/2),
```

and diagonal $L^2$ multiplier

```math
\alpha_2(q, \rho) := \frac{q \rho}{2 - \rho}.
```

For an odd prime $q \ge 5$ with multiplicative order $`d_q := \mathrm{ord}_q(2)`$ satisfying the **non-Wieferich** condition $`q^2 \nmid (2^{d_q} - 1)`$ (holding for `q = 5, 7, 11, 13, 17, ...`, explicitly excluding Wieferich primes such as `1093, 3511` and composite odd moduli), consider the active branching coset at level $k \ge 2$ for $qn + 1$ (`c = +1`):

```math
[q^k] := \{ m \in \mathbb{Z}/q^k\mathbb{Z} : 2m \equiv 1 \pmod{q} \}, \qquad \lvert [q^k] \rvert = q^{k-1}.
```

By LTE, multiplication by $`2^{d_q}`$ generates a single transitive spine cycle of length $`q^{k-1}`$ on $`[q^k]`$ whose fibers over $`[q^{k-1}]`$ sit at uniform stride $`q^{k-2}`$. Residue classes modulo $q$ outside the cyclic subgroup $`\langle 2 \rangle \subset (\mathbb{Z}/q\mathbb{Z})^\times`$ (when $`d_q < q - 1`$, e.g. `q = 7, 17`) act as dead leaves (`b_shift = 0`).

For any $`\rho \in (0, 1)`$, the tilted finite-level $q$-adic Syracuse distribution $`\pi_r^{(q, \rho)}`$ on $`\mathbb{Z}/q^r\mathbb{Z}`$ solves

```math
\pi_r^{(q, \rho)}(y) = (1 - \rho)\,\pi_r^{(q, \rho)}(2y) + \begin{cases} \rho\,\pi_{r-1}^{(q, \rho)}\!\left(\dfrac{(2y \bmod q^r) - 1}{q}\right) & \text{if } 2y \equiv 1 \pmod{q}, \\ 0 & \text{otherwise}, \end{cases}
```

with rescaled $L^2$ energy $`L_r(q, \rho) := q^r \sum_{y \in \mathbb{Z}/q^r\mathbb{Z}} \pi_r^{(q, \rho)}(y)^2`$, shell increment $`\Delta L_r(q, \rho) := L_r(q, \rho) - L_{r-1}(q, \rho)`$, and off-diagonal phase defect

```math
\varepsilon_r(q, \rho) := \frac{\Delta L_r(q, \rho)}{\alpha_2(q, \rho)\,\Delta L_{r-1}(q, \rho)} - 1.
```

---

## 2. Track 1 (`[PROVEN]` Target) — Lean 4 + `Mathlib4 v4.37.1` Formalization

Two new modules in `formal_mathlib/CollatzAnalytic/` (zero `sorry`, zero custom axioms, `#print axioms` strictly inside `[propext, Classical.choice, Quot.sound]`):

1. **`H015BifurcationAndTiltedDual.lean` (Universal Real `q > 4` Analytic Theory):**
   - **Theorem B1 (`existsUnique_gammaCrit` & `phiBalance_gt_one_of_mem_Ioo`):** For every real $q > 4$, $`\gamma \mapsto \log \Phi_q(2^\gamma)`$ is strictly concave on $`(0, \infty)`$, there exists a unique $`\gamma_{\mathrm{crit}}(q) \in (0, 1)`$ solving $`\Phi_q(2^\gamma) = 1`$ (equivalently $`2^\gamma - 1 = q^{\gamma - 1}`$), and $`\Phi_q(\lambda) > 1`$ for all $`\lambda \in (\lambda_{\mathrm{crit}}(q), 2)`$.
   - **Theorem B2 (`phiBalance_eq_one_iff_renyiUb_eq_one` & `gammaCrit_renyiUb_eq_one`):** For every real $q > 4$ and $k \in (0, 1)$, $`\Phi_q(2^k) = 1 \iff \frac{\log(2^k - 1)}{(k - 1)\log q} = 1`$, unifying the `H013` transcritical wall with the sub-unit Rényi crossing of `H014`.
   - **Theorem B3 (`rhoCrit_mul_log_lt_log_two`):** For every real $q > 4$, $`\rho_{\mathrm{crit}}(q)\log q < \log 2`$ strictly (proving that the critical tilt always lands inside the supercritical/smooth regime despite the unbiased $`\rho = 1/2`$ measure being singular).
   - **Theorem B4 (`alpha2_rhoCrit_eq_one_iff`):** For real $q > 4$, $`\alpha_2(q, \rho_{\mathrm{crit}}(q)) = 1 \iff q = q_2 := 3 + 2\sqrt{2}`$ (at $`\gamma = 1/2`$, $`\rho = 1 - 1/\sqrt{2}`$), with $`\alpha_2 > 1`$ on $`(4, q_2)`$ (`q = 5`) and $`\alpha_2 < 1`$ on $`(q_2, \infty)`$ (explicitly instantiated at `q = 5, 7, 11`, with `q = 13` and all larger primes covered by `alpha2_rhoCrit_lt_one_of_gt`). Note: this explicitly does NOT claim `L^2`-finiteness from the triangle bound alone, since $`\alpha_2(1 + \varepsilon_{\mathrm{tri}}) > 1`$ for all odd primes.

2. **`H015PrimeKLHierarchy.lean` (All Non-Wieferich Primes `q >= 5`, `c = +1`):**
   - **Theorem K1 (`orderOf_two_pow_dq_zmod_prime_pow`):** Universal LTE proof that for every odd prime $q \ge 5$ with $`q^2 \nmid (2^{d_q} - 1)`$ and every $k \ge 2$, $`\mathrm{ord}_{q^k}(2^{d_q}) = q^{k-1}`$ (certified explicitly for `q = 5, 7, 11, 13, 17`).
   - **Theorem K2 (`T1–T4` & `T5b` for general non-Wieferich primes `q >= 5`):** Exact folded KL operator $`\mathcal{F}_{q, k, \lambda}`$ on $`\mathrm{Fin}(q^{k-1}) \to \mathbb{R}`$, attainment and uniqueness of $`\lambda_k(q) \in (1, \lambda_{\mathrm{crit}}(q))`$, exact normalized fiber-oscillation identity $`\sum \mathrm{osc}_k / (\frac{1}{q}\sum c) = 1 - \Phi_q(\lambda_k(q))`$ (`T5b`), unconditional ceiling $`\lambda_k(q) < \lambda_{\mathrm{crit}}(q)`$ for all $k \ge 2$, and strict monotonicity $`\lambda_k(q) < \lambda_{k+1}(q)`$.
   - **Theorem K3 (`A_KL_q_rhoTilted_fixed` — Exact Linearized `A`-Duality):** Explicit construction of the finite tilted Syracuse distribution $`\pi_k^{(q, \rho)}`$ on $`\mathbb{Z}/q^k\mathbb{Z}`$ and proof that at $`\rho = \rho_{\mathrm{crit}}(q)`$ its base-coset restriction is the unique fixed point of the **linearized** fiber-average operator $`A_{q, k, \lambda_{\mathrm{crit}}}`$ (explicitly distinguished from the nonlinear `min`-operator $`G_{q, k, \lambda_{\mathrm{crit}}}`$).

---

## 3. Track 2 (`[OPEN]` Target) — Falsifiable Empirical Sub-Hypotheses

Implemented via a pure-Python exact `Fraction` oracle (`experiment.py`, `test_experiment.py`) cross-checked to `< 1e-12` against a dedicated zero-dependency Rust engine (`native/crates/h015-kl-tilted-dual/`, `#![forbid(unsafe_code)]`, `<= 8` threads, `<= 4 GiB` RAM cap).

### `H015-a`: Convergence of the Generalized Prime KL Hierarchy $`\gamma_k(q) \to \gamma_{\mathrm{crit}}(q)`$
- **Question (`[OPEN]`):** Does $`\lim_{k \to \infty} \gamma_k(q) = \gamma_{\mathrm{crit}}(q)`$ hold for `q = 5` ($`\gamma_{\mathrm{crit}} = 0.650919`$), `q = 7` ($`0.373501`$), `q = 11` ($`0.195852`$), and `q = 13` ($`0.157208`$), or does the nonlinear `min` operator stall strictly below $`\gamma_{\mathrm{crit}}(q)`$?
- **Exact Scaling Ranges:** `q = 5: k = 2..11` ($`N_{11} = 9{,}765{,}625`$), `q = 7: k = 2..9` ($`N_9 = 5{,}764{,}801`$), `q = 11: k = 2..7` ($`N_7 = 1{,}771{,}561`$), `q = 13: k = 2..6` ($`N_6 = 371{,}293`$).
- **Pre-Registered Falsification Criteria (per prime $`q \in \{5, 7, 11, 13\}`$):**
  Let $`g_{\mathrm{obs}}(q) := \gamma_{\mathrm{crit}}(q) - \gamma_{k_{\max}}(q)`$, $`\Delta\gamma_k := \gamma_k - \gamma_{k-1}`$, and $`r_k := \Delta\gamma_k / \Delta\gamma_{k-1}`$. Over the top `4` increments compute:
  1. Conservative geometric tail $`\mathrm{tail}_{\mathrm{geo}} = \Delta\gamma_{k_{\max}} \cdot r_{k_{\max}} / (1 - r_{k_{\max}})`$ (when $`r_{k_{\max}} < 1`$).
  2. Guarded midpoint power-law tail $`\mathrm{tail}_{\mathrm{alg}}`$ from log-log OLS $`\Delta\gamma_k \approx C k^{-\alpha}`$ (valid only when $`R^2 \ge 0.95`$ and $`\alpha > 1`$).
  - **`REFUTED` (evidence of strict sub-critical ceiling):** iff the top `3` ratios $`r_k`$ are monotonically non-increasing with $`r_k \le 0.85`$, the power-law fit satisfies $`R^2 \ge 0.95`$ and $`\alpha \ge 1.5`$, and $`\max(\mathrm{tail}_{\mathrm{geo}}, \mathrm{tail}_{\mathrm{alg}}) \le 0.25\, g_{\mathrm{obs}}(q)`$ leaving residual gap $`\ge 0.015`$.
  - **`SUPPORTED_EMPIRICALLY` (consistent with $`\gamma_k \to \gamma_{\mathrm{crit}}`$):** iff $`\gamma_k`$ is strictly increasing, `T5b` error `< 1e-11`, $`1 - \Phi_q(\lambda_k)`$ decreases monotonically with log-log OLS $`R^2 \ge 0.95`$ and exponent $`\beta_\Phi \in [0.5, 1.5]`$, and the guarded algebraic tail (or geometric tail when $`r_k`$ is increasing) covers $`\ge 0.50\, g_{\mathrm{obs}}(q)`$.
  - **`INCONCLUSIVE`:** otherwise (e.g. $`\alpha \le 1`$, $`R^2 < 0.95`$, or conflicting tails).

### `H015-b`: Off-Diagonal Phase Cancellation and $L^2$ Dichotomy of $`\pi_\infty^{(q, \rho_{\mathrm{crit}})}`$ Across $`q_2 = 3 + 2\sqrt{2}`$
- **Question (`[OPEN]`):** Does off-diagonal phase cancellation drive $`\lvert \varepsilon_r(q, \rho_{\mathrm{crit}}) \rvert \to 0`$ so that $`\Delta L_r / \Delta L_{r-1} \to \alpha_2(q, \rho_{\mathrm{crit}})`$, yielding $L^2$ divergence at `q = 5` ($`\alpha_2 = 1.1092 > 1`$) and overcoming the triangle ceiling (`> 1`) to yield effective $L^2$ finiteness at `q = 7, 11, 13` ($`\alpha_2 = 0.9011, 0.7455, 0.7076 < 1`$)?
- **Exact Scaling Ranges:** `q = 5: r = 1..12` ($`N_{12} = 48.8\text{M}`$), `q = 7: r = 1..10` ($`N_{10} = 40.4\text{M}`$), `q = 11: r = 1..8` ($`N_8 = 19.5\text{M}`$), `q = 13: r = 1..7` ($`N_7 = 4.83\text{M}`$).
- **Pre-Registered Falsification Criteria:**
  - **`q = 5` ($`\alpha_2 > 1`$):** **`SUPPORTED_EMPIRICALLY`** (for $L^2$ divergence) iff $`L_r`$ increases monotonically, the top `3` shell ratios satisfy $`\Delta L_r / \Delta L_{r-1} > 1.05`$, and $`\lvert \varepsilon_r \rvert < 10^{-2}`$ at `r = 12`; **`REFUTED`** iff all top `3` ratios are `< 1.00`; **`INCONCLUSIVE`** otherwise.
  - **`q in {7, 11, 13}` ($`\alpha_2 < 1`$):** **`SUPPORTED_EMPIRICALLY`** (for off-diagonal cancellation & effective $L^2$ finiteness) iff the top `3` shell ratios satisfy $`\Delta L_r / \Delta L_{r-1} \le 0.95`$ (strictly below `1`, beating the `> 1` triangle bound) and $`\lvert \varepsilon_r \rvert < 5 \times 10^{-2}`$ at $`r_{\max}`$; **`REFUTED`** iff all top `3` ratios are `>= 1.00`; **`INCONCLUSIVE`** otherwise.
