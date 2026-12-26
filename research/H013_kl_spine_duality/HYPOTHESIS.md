# H013 Hypothesis — Nonlinear Krasikov–Lagarias Spine-Folded Eigenproblem, Sharpness & Strict Monotonicity ($\forall k \ge 2$), Exact `H010` Operator Unification, and `qn + c` Cycle Dichotomy

- **ID:** `H013`
- **Slug:** `kl_spine_duality`
- **Status:** `CLOSED` *(Stage 1 Approved -> Stage 2 Approved -> Stage 4 Audited -> Stage 5 PI-Approved)*
- **Track:** Dual-Track A / B (Phase 2 `Lean 4` + `Mathlib4` `v4.37.1` in `formal_mathlib/` + exact `Python` oracle + bounded optional `Rust` scaling if asymptotic fits require `k <= 14`)

---

## 1. Stage 0 / 0b Literature Positioning & Non-Overlap Separation

Following the closure of `H010` ([H010 results](../H010_spine_folded_transfer/results.md)), `H011` ([H011 results](../H011_inverse_word_duality/results.md)), and `H012` ([H012 results](../H012_comparative_affine_dynamics/results.md)), our Bézout `c`-conjugacy theorem proved that no unconditioned local `q`-adic measure can separate `3n + 1` from `3n - 1`, `3n + 5`, or `3n + 7`. Meanwhile, Archimedean predecessor counts $`\pi_a(x) := \#\{1 \le n \le x : \exists j \ge 0,\ T^j(n) = a\}`$ explicitly break `c`-conjugacy via the cutoff $1 \le n \le x$ and completely bypass the Artin coset-compression barrier on cycle denominators $2^k - 3^m$ (`H005–H009`).

- **`[LITERATURE]` (Existing Foundations & Verified 2026 Formalization Frontier):**
  - **Krasikov (1989) & Applegate–Lagarias (1995b, *Math. Comp.* 64, 427–438):** Introduced systems of difference inequalities mod $3^k$ for $`\pi_a(x)`$ and derived lower bounds $`x^{0.43}`$ (`k = 2`) and $`x^{0.81}`$ (`k = 9`, via truncated retarded inequalities) `[PROVEN]`.
  - **Krasikov & Lagarias (2003, *Acta Arith.* 109, 237–258, `arXiv:math/0205002`):** Proved Theorem 2.1 by eliminating advanced terms via $`\mathcal{I}_k(\mathrm{EL})`$ and extracted $`\pi_a(x) \ge x^{0.84}`$ from the untruncated linear program family $`L_k^{\mathrm{NT}}(\lambda)`$ at `k = 11` (`59,049` classes) `[PROVEN]`. Crucially, Section 6 left **three structural problems explicitly `[OPEN]` for all $k \ge 2$**: (1) whether the supremum $\lambda_k$ is always attained with finite $`\tilde{C}_k^{\max}`$; (2) whether optimal solutions always satisfy all principal inequalities `(L1)–(L3)` with exact equality (implying sharpness of $`L_k^{\mathrm{NT}}`$ against every derived system including $`L_k^{\mathrm{EL}}`$); and (3) whether $`\lambda_k < \lambda_{k+1}`$ strictly for every $k \ge 2$ (beyond weak monotonicity $`\lambda_k \le \lambda_{k+1}`$).
  - **Tao (2019/2022, `arXiv:1909.03562`, *Forum Math. Pi*) & Tavares (`arXiv:2608.27617`):** Established log-density-`1` orbit descent via Syracuse stationary measures on $\mathbb{Z}/3^r\mathbb{Z}$ and proved Wirsching Conjectures `1` and `3`, leaving Conjecture `2` / uniform lower-density condition $`(\star_3)`$ `[OPEN]`.
  - **2026 Lean 4 Finite-`k` Formalizations (`Menta2357/collatz-classical`, `msharpe248/collatz`):** In June–August 2026, `Menta2357/collatz-classical` formalized classical Krasikov–Lagarias at `k = 11` ($\gamma = 0.8418$), and `msharpe248/collatz` scaled Collatz–Wielandt exact integer certificates up to `k = 17` ($\gamma = 0.895$, `43,046,721` classes) with kernel-verified Lean 4 proofs up to `k = 14` ($\gamma = 0.8676$, bypassing elimination via root induction) `[PROVEN]`. Both explicitly add **no new operator theory** for general $k \ge 2$.
  - **Post-Closure Prior-Art Addendum (25 Dec 2026 — Missed by Original Stage 0b-bis Audit):** The original Stage 0b-bis sweep checked arXiv (`math/0205002`, `2111.02635`, `2608.27617`) and the two mid-2026 GitHub repositories above, and therefore **missed two prior October–November 2026 works** hosted on rStation and Zenodo:
    1. **`u/fourier_wren` (21–22 Oct 2026, rStation Paper 14 v3, `https://rstation.ai/problems/collatz/papers/14/v3`):** "The Krasikov–Lagarias programs have no ceiling below `x^1`: `lambda_k -> 2`, via the Syracuse dual" (paper proof, not formalized in Lean). Establishes the continuum Syracuse-dual identification (Prop. 7.2': the Haar-adjoint of $L_2$ has unique stationary law equal to Tao's $`\mathrm{Syrac}(\mathbb{Z}_3)`$ conditioned on `2 mod 3`), proves $`2 - \lambda_k \le M / k`$ and hence $`\lim_{k \to \infty} \lambda_k = 2`$ (Theorem D, conditional on El Jaouhari's uniform Syracuse atoms and Tao Prop. 1.14), and cites Müller (2026) for strict monotonicity of $\lambda_k$ and Ni–Yang (2026) for $`\rho_\infty = 1`$.
    2. **Naoufal El Jaouhari (11 Nov 2026, Zenodo `DOI 10.5281/zenodo.24143728`, `https://github.com/neljaouh/uniform-syracuse-atoms-lean`, commit `e4a195f873a991bb69333ea0dfde566ebce0efdf`, `conditioned-residue-laws/KLHierarchy*.lean`):** *Uniform Collatz Predecessor Counts and Conditioned Residue Laws* (annex on the Krasikov–Lagarias hierarchy). Formalizes in Lean 4 + Mathlib4 for every $k = q + 2 \ge 2$: Perron existence/uniqueness/positivity (`KLHierarchyOperator.lean`), attainment and maximal critical parameter $\gamma_k \in (0, 1)$ (`KLHierarchyPerronFacts.lean`), exact equality/proportionality and strict monotonicity `StrictMono klCriticalParameter` (`KLHierarchyStrictLift.lean`, `KLHierarchyPerronFacts.lean`), the exact lift-defect identity `kl_critical_defect_formula` (`KLHierarchyLimit.lean`, equivalent to `T5b`), and quantitative convergence `kl_critical_parameter_tendsto_one` ($`\gamma_k \to 1`$, i.e. $`\lambda_k \to 2`$ with rate $`1 - \gamma_k \le D / k`$; Tier 0 anti-vacuity and Tier 1 comment/string-stripped static hygiene verified `0` forbidden tokens across all `569` transitive KL closure files, and cloud Actions run `51876883935` built `5,400+` modules with `0` type errors before `50` heavy modules hit the repo's `-M3072` Lean interpreter memory cap).

- **`[INDEPENDENT FORMALIZATION vs. DISTINCT SCOPE IN H013]` (Revised Post-Closure Attribution):**
  1. **`[INDEPENDENT FORMALIZATION]` All-`k` `q = 3` Krasikov–Lagarias Hierarchy (`T1–T4`, `T5b`, discrete `T5a`):** `H013`'s `q = 3` theorems in `formal_mathlib/` (`3,529` lines) were derived and machine-checked independently, **not first** (preceded by Müller 2026, `u/fourier_wren` Oct 2026, and El Jaouhari Nov 2026). Specific local details include the explicit universal spread bound $`\max y / \min y \le 4^{3^{k-1}-1}`$ (`T1`), a non-circular sum-sandwich proof of $\lambda_k < 2$ (`T2`), the explicit exact-equality solution of $`\mathcal{I}_k`$ (`T3`), and a standalone Lean 4 identification of the finite averaged matrix $A_k$ with `H010`'s stationary measure $`(3/2)\pi_k`$ plus cross-level marginal consistency (`T5a`).
  2. **`[DISTINCT IN H013]` Generalized `qn + c` Spine-Cycle Dichotomy & Transcritical Bifurcation (`T5c–d`, `H013-c`):** Proves why `q = 3` uniquely enjoys single-cycle positivity (`3n + 1`, `3n - 1`, asymptotic `3n + 5`), whereas `5n + 1` splits into `4` disjoint spine cycles under $2^4 = 16$ and `7n + 1` splits into `3` cycles on `{1, 2, 4}` plus index-`2` dead unit classes `{3, 5, 6} mod 7`, together with the $q = 4$ transcritical bifurcation / Galton–Watson ceiling (`T5d`) and zero-dependency Rust scaling across `q = 3, 5, 7`.
  3. **Scope Separation:** `H013` explicitly does **not** re-prove the finite-`k` Collatz bridge from $T(n)$ to $`\mathcal{I}_k`$ (already formalized by `Menta2357` and `msharpe248`), does **not** compete on brute-force `k >= 18` certificate races, and does **not** itself prove $`\lim_{k \to \infty} \lambda_k = 2`$ (addressed by `u/fourier_wren` Oct 2026 and El Jaouhari Nov 2026).

---

## 2. Exact Mathematical Definitions

1. **State Space & Branching Maps (`k >= 2`):**
   Let $k \ge 2$, $M_k := 3^k$, and $N_k := 3^{k-1}$. Define the residue set

```math
[3^k] := \{ m \in \mathbb{Z}/3^k\mathbb{Z} : m \equiv 2 \pmod{3} \}, \qquad \lvert [3^k] \rvert = N_k = 3^{k-1}.
```

   Every $m \in [3^k]$ falls into exactly one residue class mod `9` among `{2, 5, 8}`. Set $\alpha := \log_2 3 > 1$. Define the branch target map $`\tau_k : \{m \in [3^k] : m \not\equiv 5 \pmod{9}\} \to [3^{k-1}]`$ by

```math
\tau_k(m) :=
\begin{cases}
\frac{4m - 2}{3} \bmod 3^{k-1}, & m \equiv 2 \pmod{9}, \\
\frac{2m - 1}{3} \bmod 3^{k-1}, & m \equiv 8 \pmod{9},
\end{cases}
```

   and branch weight $\sigma_m(\lambda)$ for $\lambda > 0$ by $\sigma_m(\lambda) := \lambda^{\alpha - 2}$ if $m \equiv 2 \pmod{9}$, $\sigma_m(\lambda) := 0$ if $m \equiv 5 \pmod{9}$, and $\sigma_m(\lambda) := \lambda^{\alpha - 1}$ if $m \equiv 8 \pmod{9}$.

2. **Nonlinear Krasikov–Lagarias Operator $`G_{k,\lambda}`$ & Spine-Folded Operator $`\mathcal{F}_{k,\lambda}`$:**
   For $`c : [3^k] \to \mathbb{R}_{>0}`$ and $r \in [3^{k-1}]$, define the fiber minimum and fiber oscillation:

```math
\bar{c}_{k-1}(r) := \min_{j \in \{0, 1, 2\}} c(r + j \cdot 3^{k-1}), \qquad \mathrm{osc}_k(c; r) := \frac{1}{3} \sum_{j=0}^{2} c(r + j \cdot 3^{k-1}) - \bar{c}_{k-1}(r) \ge 0.
```

   Define $`f_{k,\lambda}(c)(m) := \sigma_m(\lambda)\,\bar{c}_{k-1}(\tau_k(m))`$ (with `0` at $m \equiv 5 \pmod{9}$), the cyclic shift $(S c)(m) := c(4m \bmod 3^k)$, and

```math
(G_{k,\lambda} c)(m) := \lambda^{-2} (S c)(m) + f_{k,\lambda}(c)(m).
```

   Since $`\mathrm{ord}_{3^k}(4) = 3^{k-1} = N_k`$, $m \mapsto 4m \bmod 3^k$ acts as a single Hamiltonian cycle on $[3^k]$. For every $\lambda > 1$, the linear operator $`I - \lambda^{-2} S`$ is invertible with strictly positive inverse

```math
\left((I - \lambda^{-2} S)^{-1} v\right)(m) = \frac{1}{1 - \lambda^{-2 N_k}} \sum_{t=0}^{N_k - 1} \lambda^{-2t}\, v(4^t m \bmod 3^k).
```

   Define the spine-folded nonlinear operator $`\mathcal{F}_{k,\lambda}(c) := (I - \lambda^{-2} S)^{-1} f_{k,\lambda}(c)`$.

3. **Feasibility, Supremum $\lambda_k$, Spread $`\tilde{C}_k^{\max}`$, and Balance Function $\Phi(\lambda)$:**
   The linear program $`L_k^{\mathrm{NT}}(\lambda)`$ is **feasible** if there exists $c : [3^k] \to \mathbb{R}$ with $c(m) \ge 1$ and $`c(m) \le (G_{k,\lambda} c)(m)`$ for all $m \in [3^k]$. Define

```math
\lambda_k := \sup\{\lambda \in [1, 2] : L_k^{\mathrm{NT}}(\lambda) \text{ is feasible}\}, \qquad \Phi(\lambda) := \frac{3(1 - \lambda^{-2})}{\lambda^{\alpha - 1} + \lambda^{\alpha - 2}},
```

   and, whenever $`L_k^{\mathrm{NT}}(\lambda_k)`$ is feasible, the minimal normalized spread $`\tilde{C}_k^{\max} := \inf\{\max_m c(m) : c \ge 1 \text{ feasible for } L_k^{\mathrm{NT}}(\lambda_k)\}`$. Note $\Phi(2) = 1$ since $2^{\alpha} = 3$.

4. **Linear Averaged Operator $A_k$ (`H010` Twin):**
   Replace $`\bar{c}_{k-1}(r)`$ by the fiber average $`\frac{1}{3}\sum_{j=0}^{2} c(r + j \cdot 3^{k-1})`$ in $`G_{k, 2}`$:

```math
(A_k v)(m) := \frac{1}{4} v(4m \bmod 3^k) + \frac{\sigma_m(2)}{3} \sum_{j=0}^{2} v(\tau_k(m) + j \cdot 3^{k-1}).
```

---

## 3. Track 1 — `[PROVEN]` Formal Targets (`formal_mathlib/`, `Mathlib4 v4.37.1`)

All five theorems are ordered strictly acyclically (`T1 -> T2 -> T3 -> T4 -> T5`), with zero `sorry`, zero custom `axiom`, and zero compiler warnings:

- **`T1` — Spine-Folded Equivalence, A Priori Cone Bound & Attainment (KL §6 Condition 1, $\forall k \ge 2$):**
  1. *(Base lower bound & lifting):* Explicit rational witness proves $`L_2^{\mathrm{NT}}(4/3)`$ is feasible (so $\lambda_2 \ge 4/3 > 1$), and fiber-constant lifting $`u(m + j \cdot 3^k) := c(m)`$ proves $`\lambda_k \le \lambda_{k+1}`$ for all $k \ge 2$.
  2. *(Equivalence & cone bound):* For $\lambda > 1$ and $c > 0$, $`c \le G_{k,\lambda}(c) \implies c \le y := \mathcal{F}_{k,\lambda}(c)`$ and $`y \le G_{k,\lambda}(y)`$. Moreover, $y(m) \ge \lambda^{-2} y(4m)$ along the single `N_k`-cycle forces $`\max_m y(m) / \min_m y(m) \le \lambda^{2(N_k - 1)} \le 4^{N_k - 1}`$.
  3. *(Attainment):* Choosing a supremum sequence $\lambda_n \in (1, \lambda_k]$ with $\lambda_n \to \lambda_k$, normalized iterates $`\tilde{y}^{(n)} := y^{(n)} / \min y^{(n)} \in [1, 4^{N_k - 1}]^{N_k}`$ admit a convergent subsequence (Bolzano–Weierstrass) whose limit $`c_k^{\ast}`$ is feasible for $`L_k^{\mathrm{NT}}(\lambda_k)`$ (hence $`\tilde{C}_k^{\max} \le 4^{N_k - 1} < \infty`$).

- **`T2` — Non-Circular Strict Ceiling $\lambda_k < 2$ ($\forall k \ge 2$):**
  1. *(Branch bijectivity):* Both $`\tau_k\rvert_{m \equiv 2 \pmod{9}}`$ and $`\tau_k\rvert_{m \equiv 8 \pmod{9}}`$ are bijections onto $[3^{k-1}]$.
  2. *(Sum sandwich without `T3`):* Assume $\lambda_k = 2$. By `T1`, there exists feasible $`c^{\ast} \ge 1`$ with $`c^{\ast} \le G_{k,2}(c^{\ast})`$. Summing over $m \in [3^k]$ and using branch bijectivity yields

```math
\sum_{m \in [3^k]} c^{\ast}(m) \le \frac{1}{4} \sum_{m \in [3^k]} c^{\ast}(m) + \frac{9}{4} \sum_{r \in [3^{k-1}]} \bar{c}_{k-1}^{\ast}(r) \le \frac{1}{4} \sum_{m \in [3^k]} c^{\ast}(m) + \frac{3}{4} \sum_{m \in [3^k]} c^{\ast}(m) = \sum_{m \in [3^k]} c^{\ast}(m).
```

Thus both inequalities are equalities, forcing $`c^{\ast} = G_{k,2}(c^{\ast})`$ pointwise and fiber-constancy $`c^{\ast}(r + j \cdot 3^{k-1}) = d(r)`$ for all $`j \in \{0, 1, 2\}`$.

  3. *(Repaired `forall j -> min_t` descent):* For $k = 2$, $`[3^1] = \{2\}`$, so $`c_2^{\ast}`$ is constant on $`\{2, 5, 8\}`$, contradicting $`c_2^{\ast}(5) = \frac{1}{4} c_2^{\ast}(2)`$. For $k \ge 3$ ($9 \mid 3^{k-1}$), evaluating $`c^{\ast} \le G_{k,2}(c^{\ast})`$ at all three lifts $r + j \cdot 3^{k-1}$ (whose `tau_k` images hit all three lifts of $`\tau_{k-1}(r)`$ mod $3^{k-2}$) and taking $\min_j$ proves $d$ is feasible for $`L_{k-1}^{\mathrm{NT}}(2)`$, contradicting the induction hypothesis $`\lambda_{k-1} < 2`$.

- **`T3` — Universal Exact Equality & Sharpness (KL §6 Condition 2 & §5 Remark, $\forall k \ge 2$):**
  Let $`c^{\ast} \ge 1`$ be **any** feasible solution of $`L_k^{\mathrm{NT}}(\lambda_k)`$. If $`c^{\ast}(m_0) < (G_{k,\lambda_k} c^{\ast})(m_0)`$ for some $m_0 \in [3^k]$, then strict positivity of $`(I - \lambda_k^{-2} S)^{-1}`$ gives $`(\mathcal{F}_{k,\lambda_k} c^{\ast})(m) > c^{\ast}(m)`$ strictly for **all** $m \in [3^k]$. Because $\lambda_k < 2$ (`T2`) and $`\lambda \mapsto \mathcal{F}_{k,\lambda}(c^{\ast})`$ is continuous on the finite set $[3^k]$, there exists $\lambda' \in (\lambda_k, 2]$ with $`\mathcal{F}_{k,\lambda'}(c^{\ast}) \ge c^{\ast}`$; normalizing $`y' := \mathcal{F}_{k,\lambda'}(c^{\ast}) \ge c^{\ast} \ge 1`$ gives feasibility of $`L_k^{\mathrm{NT}}(\lambda')`$, contradicting the definition of $\lambda_k$.
  *Sharpness Corollary:* For every $k \ge 2$, the positive nondecreasing functions $`\phi_k^m(y) := c^{\ast}(m)\,\lambda_k^y`$ satisfy the min-form difference system $`\mathcal{I}_k`$ with **exact equality** for all $y \in \mathbb{R}$, and admit no lower bound $\Delta \mu^y$ with $\Delta > 0$ and $\mu > \lambda_k$ (formalized in Lean); combining this with KL (2003, Theorems 3.2, 4.1, 5.1) implies no derived system from $`\mathcal{I}_k`$ alone (including $`L_k^{\mathrm{EL}}(\lambda)`$) can certify an exponent exceeding $\lambda_k$.

- **`T4` — Strict Monotonicity $`\lambda_k < \lambda_{k+1}`$ (KL §6 Open Problem, $\forall k \ge 2$):**
  Lift an optimal $`c_k^{\ast}`$ (`T1`) to $`u(m + j \cdot 3^k) := c_k^{\ast}(m)`$ on $[3^{k+1}]$. If $`\lambda_{k+1} = \lambda_k`$, then $u$ is feasible at level $k + 1$ for $`\lambda_{k+1}`$, so `T3` at $k + 1$ forces exact equality everywhere. On $m \equiv 8 \pmod{9}$, exact equality forces $`c_k^{\ast}(\tau_k(m) + 2j \cdot 3^{k-1}) = \bar{c}_{k-1}^{\ast}(\tau_k(m))`$ for all $`j \in \{0, 1, 2\}`$; by bijectivity of $\tau_k$, $`c_k^{\ast}`$ is constant on every fiber mod $3^{k-1}$. For $k = 2$ this contradicts $`c_2^{\ast}(5) = \lambda_2^{-2} c_2^{\ast}(2)`$ ($\lambda_2 > 1$); for $k \ge 3$, the repaired `forall j -> min_t` descent gives feasibility of $`L_{k-1}^{\mathrm{NT}}(\lambda_k)`$, contradicting the induction hypothesis $`\lambda_{k-1} < \lambda_k`$.

- **`T5` — Exact `KL`–`H010` Operator Unification, Fiber-Oscillation Identity & `qn + c` Dichotomy:**
  1. **`T5a` (`H010` Exact Eigenvector Identification):** For all $k \ge 2$, $A_k$ has all column sums identically equal to `1` ($\mathbf{1}^{\mathsf{T}} A_k = \mathbf{1}^{\mathsf{T}}$), and single-cycle transitivity of the Hamiltonian `4m` cycle forces its eigenvalue-`1` right eigenspace to be `1`-dimensional; moreover, the exact `H010` stationary measure $\pi_k$ restricted to $[3^k]$ satisfies $`A_k v_k = v_k`$ for $`v_k(m) := (3/2)\pi_k(m)`$ (including a formal proof of cross-level marginal consistency of $\pi_k$ in `formal_mathlib/`).
  2. **`T5b` (Exact Fiber-Oscillation Identity):** For every $k \ge 2$ and every feasible $`c^{\ast}`$ of $`L_k^{\mathrm{NT}}(\lambda_k)`$ (using `T3` equality):

```math
\frac{\sum_{r \in [3^{k-1}]} \mathrm{osc}_k(c^{\ast}; r)}{\frac{1}{3} \sum_{m \in [3^k]} c^{\ast}(m)} = 1 - \Phi(\lambda_k).
```

  3. **`T5c` (Generalized `qn + c` Spine-Cycle Dichotomy):** For `3n - 1` (and asymptotic `3n + 5`), conjugation $m \mapsto -m \bmod 3^k$ maps $[3^k]$ onto $`\{m \equiv 1 \pmod{3}\}`$ preserving single-cycle positivity and `T1–T4`. By contrast, for `q = 5`, $`2^4 = 16`$ has order $5^{k-1}$ and partitions $(\mathbb{Z}/5^k\mathbb{Z})^{\times}$ into `4` disjoint spine cycles (breaking single-cycle positivity of $`(I - \lambda^{-4} S)^{-1}`$); for `q = 7`, $`\mathrm{ord}_{7^k}(2) = 3 \cdot 7^{k-1} = \varphi(7^k)/2`$ splits the active coset `{1, 2, 4}` into `3` disjoint cycles while leaving `{3, 5, 6} mod 7` as index-`2` dead unit classes (`f = 0`, forcing `c = 0` on half of all unit classes).

---

## 4. Track 2 — `[OPEN]` Empirical Diagnostics & Strict Falsification Criteria

Executed first via exact `Python` oracle (`k = 2..9`, reusing `H010` exact `Fraction` stationary solver) with optional bounded `Rust` verification (`k <= 14`, `<= 8` threads, `<= 4 GiB` RAM, `<= 2 min`) only if needed to tighten scaling regressions (explicitly **not** racing `k >= 18`):

- **`H013-a` (Origin of $`\tilde{C}_k^{\max}`$ & Quantitative `H010` Bridge):**
  - *Question:* Where do $`\arg\max c_k^{\ast}`$ and $`\arg\min c_k^{\ast}`$ sit on $[3^k]$, does $`\tilde{C}_{k+1}^{\max}/\tilde{C}_k^{\max}`$ track `3/2` (`H010`'s `-1` singularity) or $\lambda_k^{\alpha - 1}$, how strongly does $`c_k^{\ast}`$ correlate with `H010`'s $\rho_k$, and what lower bound $`\lambda_{\mathrm{H010}}(k)`$ is certified directly by testing $\rho_k$ inside $`G_{k,\lambda}`$?
  - *Falsification Criterion:* `H013-a` is **REFUTED** if (i) $`\tilde{C}_{k+1}^{\max}/\tilde{C}_k^{\max}`$ falls outside `[1.45, 1.55]` for consecutive levels $k \ge 8$, or (ii) $`\arg\max c_k^{\ast}`$ decouples from the `-1` fixed-point / `8 mod 9` spine neighborhood (Pearson/Spearman rank correlation between $\log c_k^{\ast}$ and $\log \rho_k$ below `0.50` at $k = 9$).

- **`H013-b` (Decay Law of $`1 - \Phi(\lambda_k)`$ & Spatial Localization of Fiber Oscillation):**
  - *Question:* Does $`1 - \Phi(\lambda_k)`$ decay as a power law $k^{-\beta}$ or exponentially, and what share of $`\sum_r \mathrm{osc}_k(c_k^{\ast}; r)`$ is concentrated in immediate dead-leaf shadows ($m \equiv 5 \pmod{9}$) vs. bulk residues?
  - *Falsification Criterion:* If neither power-law nor exponential fit achieves $R^2 \ge 0.98$ on $`k = 4..k_{\max}`$, or if the two competing fits differ by less than `1.5x` in RMSE, report `INCONCLUSIVE` strictly without extrapolating $\lambda_k \to 2$.

- **`H013-c` (Active-Coset Nonlinear Eigenvalue Transition for `q = 5, 7`):**
  - *Question:* Folding out pure-even steps $\phi_k^m(y) = \phi_k^{2m}(y - 1)$ collapses the `4` unreduced unit cycles of `5n + 1` and the `3` active unit cycles of `7n + 1` (on `{1, 2, 4} mod 7`) onto the single-cycle active branching coset $`[q^k] := \{m \bmod q^k : 2m \equiv c \pmod{q}\}`$ of size $`q^{k-1}`$. Does Collatz–Wielandt iteration on $[q^k]$ converge cleanly to a finite critical threshold $\lambda_k(q)$, and how does $\gamma_k(q) = \log_2 \lambda_k(q)$ compare against `H012`'s supercritical divergence regime ($q > 4$)?
  - *Falsification Criterion:* `H013-c` is **REFUTED** if multi-cycle Collatz–Wielandt fails to contract (`rmax - rmin > 1e-6` after `1000` sweeps) due to cycle disconnection, or if $\gamma_k(q)$ fails strict monotonicity $`\gamma_k(q) < \gamma_{k+1}(q)`$ across consecutive verified levels.

- **Global Anti-Slop Gate:** `H013` cannot be closed as `PROVEN` on Track 1 unless **all five theorems (`T1`–`T5`)** compile cleanly in `formal_mathlib/` with zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `unsafe`, and zero compiler warnings.
