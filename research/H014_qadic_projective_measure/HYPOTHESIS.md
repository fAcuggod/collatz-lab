# H014 Hypothesis — Analytic Measure Theory of Projective `q`-Adic Syracuse Limits: `q >= 5` Mutual Singularity, Hausdorff Dimension, and Universal `d_q`-Orthogonal Fourier Shells

- **ID:** `H014`
- **Slug:** `qadic_projective_measure`
- **Status:** `CLOSED` *(Pruned after Stage 0b multi-portal prior-art audit to exclude `q = 3` `L^p` / `L^2` divergence subsumed by El Jaouhari Nov 2026; Track 1 `PROVEN` in `Mathlib4 v4.37.1` across `3` modules; Track 2 `H014-b` & `H014-c` verified in Python & zero-dependency Rust)*
- **Track:** Dual-Track A / B (Phase 2 `Lean 4` + `Mathlib4` `v4.37.1` in `formal_mathlib/`; `formal/` `Init`-only `v4.36.0` untouched; exact `Python` stdlib oracle + zero-dependency `Rust` crate `native/crates/h014-adic-measure`)

---

## 1. Stage 0 / 0b Multi-Portal Literature Positioning & Non-Overlap Separation

Following the closure of `H010` ([H010 results](../H010_spine_folded_transfer/results.md)), `H012` ([H012 results](../H012_comparative_affine_dynamics/results.md)), and `H013` ([H013 results](../H013_kl_spine_duality/results.md)), `H014` moves from finite-level residue chains on $`\mathbb{Z}/q^r\mathbb{Z}`$ to the analytic measure theory of the projective limit probability measure $`\pi_\infty^{(q)} = \varprojlim \pi_r^{(q)}`$ on the profinite ring of `q`-adic integers $`\mathbb{Z}_q`$ for odd $q \ge 3$ (prime or composite), focusing strictly on non-overlapping `q >= 5` measure geometry (`Theorem A1`, `H014-b`) and universal $`d_q = \mathrm{ord}_q(2)`$-orthogonal Fourier shell theory (`Lemma A3`, `H014-c`).

- **`[LITERATURE]` (Verified Multi-Portal Stage 0b Baseline & Prior-Art Attribution):**
  - **N. El Jaouhari (11 Nov 2026, Zenodo [`10.5281/zenodo.24143728`](https://doi.org/10.5281/zenodo.24143728), [`neljaouh/uniform-syracuse-atoms-lean`](https://github.com/neljaouh/uniform-syracuse-atoms-lean), Lean 4 + Mathlib4):** Completely resolves the `q = 3` integrability and absolute-continuity picture in Lean 4: proves uniform atom lower bounds (`MainTheoremA`), absolute continuity $`\pi_\infty^{(3)} \ll \mu_3`$ (`MainTheoremB`), exact $L^p$ integrability threshold `MemLp f q unitHaar <-> q < 2` ($`p_{\ast} = 2`$ exact, `paper_exact_integrability`), $`f \log f \in L^1`$, strong $L^q$ convergence for $1 < q < 2$, and subcritical Rényi limits. **Scope consequence:** Because El Jaouhari already formalized strictly stronger `q = 3` integrability theorems, `H014` deliberately **excludes** `q = 3` $L^2$ divergence and $L^p$ moment diagnostics (keeping `q = 3` solely as the critical baseline for `Lemma A3` / `H014-c` Fourier shells).
  - **A. D. Chronopoulos (10 Aug 2026, Preprints.org [`DOI 10.20944/preprints202608.0627.v1`](https://doi.org/10.20944/preprints202608.0627.v1), paper proof, no Lean formalization):** Studies generalized Collatz-type maps $`T_{a,b,q_{\mathrm{div}}}(n) = (an + b) / q_{\mathrm{div}}^{v_{q_{\mathrm{div}}}(an+b)}`$ (our $qn + 1$ corresponds to $`(a, b, q_{\mathrm{div}}) = (q, 1, 2)`$). Proves a Purity Theorem (each invariant measure is purely absolutely continuous or purely singular w.r.t. Haar), shows that drift and dimension thresholds coincide iff $`q_{\mathrm{div}} = 2`$, computes the similarity dimension $`\dim_S = H(\nu_2) / \log q = 2 / \log_2 q`$ and Rényi spectrum, and concludes unconditional mutual singularity vs. Haar for all $q \ge 5$ with $`q_{\mathrm{div}} = 2`$. **Gap / non-overlap:** Chronopoulos provides no Lean 4 formalization, does not construct an explicit Borel full-measure set $`S \subseteq \mathbb{Z}_q`$ certifying Hausdorff dimension $`\dim_H(S) \le 2 / \log_2 q`$ for both prime and composite odd $q \ge 5$, and does not treat Fourier shell functional equations or $`d_q`$-orthogonality.
  - **Tao (2022, *Forum Math. Pi*, `arXiv:1909.03562`, Prop. 1.17) & S. A. R. Ali (28 Nov 2026, Zenodo [`10.5281/zenodo.24605430`](https://doi.org/10.5281/zenodo.24605430), [`Abd0r/syracuse-tilted-fourier-decay`](https://github.com/Abd0r/syracuse-tilted-fourier-decay), Lean 4 + Mathlib4):** Tao proves the superpolynomial Rajchman property $`\sup_{t \in S_r} \lvert \phi_3(t) \rvert \ll_A r^{-A}`$ for `q = 3`, and Ali formalizes uniform polynomial pointwise Fourier decay for supercritical tilted `3`-adic Syracuse measures ($\alpha > \log_2 3$). Both address `q = 3` only; neither proves `Lemma A3`'s exact $`d_q = \mathrm{ord}_q(2)`$ shell orthogonality, `S_{r-1}` Neumann reduction, or `q >= 5` exponential shell bounds.
  - **Other 2026 `q = 3` and `2`-adic references checked (`arXiv`, `HAL`, `OSF`, `ResearchGate`, `Zenodo`, `Preprints.org`, `rStation`, `Lean4Human`, `GitHub`):** Tavares (`arXiv:2608.27617`), Yuan Si (May 2026, Zenodo, `collatz-affine-model`), `u/jivatmanx` & `u/lyapunov_weaver` (rStation, `q = 3`), `IgnatiusPang/collatz-ccchallenge` (`q = 3`, `n = 1, 2`), and `moreisee/collatz-conjecture-lean` (`2`-adic Terras Hausdorff dimension on $`\mathbb{Z}_2`$) are all disjoint from `q >= 5` projective measures on $`\mathbb{Z}_q`$ and `Lemma A3`.
  - **Local `collatz-lab` baseline (`H010`, `H012`, `H013`):** `H012` proved finite-level $`\Delta D_{\mathrm{KL},q}(r) > 1 - 2/\log_2 q > 0`$ (implying a nonzero singular component $`\pi_\infty^{(q)} \not\ll \mu_q`$) and $`L_r > (q/3)^{r-1} L_1`$ for odd $q \ge 5$. `H013` formalized `piH010` on `Fin (3^k)` in `formal_mathlib/CollatzAnalytic/H013H010Unification.lean`.

- **`[NEW IN H014]` (Original Contributions After Multi-Portal Scope Pruning):**
  1. **Theorem A1 (`[PROVEN]` in Lean 4 + `Mathlib4`, all odd $q \ge 5$, prime or composite):** First machine-checked Lean 4 formalization of the projective `q`-adic Syracuse probability measure $`\pi_\infty^{(q)}`$ on the profinite ultrametric ring $`\mathbb{Z}_q = \varprojlim \mathbb{Z}/q^r\mathbb{Z}`$ (prime or composite odd $q \ge 3$), exact affine stationarity $`X \stackrel{d}{=} (q X + 1) / 2^G`$, exact marginal consistency $`\mathrm{proj}_{r\ast}\pi_\infty^{(q)} = \pi_r^{(q)}`$ (with uniqueness via `r`-step nilpotency), and for every odd $q \ge 5$, an explicit Borel full-measure set $`S \subseteq \mathbb{Z}_q`$ certifying pure **mutual singularity** $`\pi_\infty^{(q)} \perp \mu_q`$ (formalizing the `(q, 2)` singularity proved in preprint by Chronopoulos, Aug 2026) together with the explicit **Hausdorff dimension upper bound** $`\dim_H(S) \le 2 / \log_2 q < 1`$.
  2. **Lemma A3 (`[PROVEN]` in Lean 4 + `Mathlib4`, all odd $q \ge 3$; `[NO PRIOR PROOF FOUND IN CHECKED VENUES]`):** Exact universal level-`r` energy cross-identity $`L_r - (q/3) L_{r-1} = \frac{2}{3}\int f_{r-1}(z) f_r(qz+1)\,d\mu_q`$ implying $`L_r \ge (q/3)^r`$, exact Fourier functional equation on $`\mathbb{Z}[1/q]/\mathbb{Z}`$, Parseval shell decomposition, exact Neumann phase-defect expansion $`\Delta L_r = (q/3)\,\Delta L_{r-1}(1 + \varepsilon_r(q))`$, an exact $`d_q = \mathrm{ord}_q(2)`$-orthogonality vanishing theorem killing every shift with $`d_q \nmid k`$ and reducing every surviving shift strictly to the prior shell $`S_{r-1}`$, sharpened multiplicative-order shell bounds $`\frac{q}{3}(1 \mp \frac{2}{2^{d_q}-1})\,\Delta L_{r-1}`$ (proving unconditional exponential shell growth $`\Delta L_r \ge (25/21)\,\Delta L_{r-1}`$ for all odd $q \ge 5$), and the unconditional Rényi-2 upper bound $`D_2(q, r) \le \log_2 3 / \log_2 q`$.
  3. **Track 2 (`[OPEN]` empirical frontier):** Dual-tail coding-collision entropy gap & full differential Rényi dimension spectrum for $q = 5, 7$ (`H014-b`), plus exponential phase decorrelation & finite-window Fourier shell decay/localization for supercritical $q = 5, 7$ contrasted with the critical $q = 3$ baseline (`H014-c`).

---

## 2. Exact Mathematical Definitions

1. **Profinite Ring $`\mathbb{Z}_q`$, Ultrametric $`d_q`$, and Haar Measure $`\mu_q`$ (Odd $q \ge 3$):**
   For any odd integer $q \ge 3$ (prime or composite), define the commutative ring

```math
\mathbb{Z}_q := \left\{ x \in \prod_{r=0}^{\infty} \mathbb{Z}/q^r\mathbb{Z} : \forall r \ge 0,\; \mathrm{cast}_{r+1,r}(x_{r+1}) = x_r \right\} \subset \prod_{r=0}^{\infty} \mathbb{Z}/q^r\mathbb{Z},
```

   with projection ring homomorphisms $`\mathrm{proj}_r(x) := x_r \in \mathbb{Z}/q^r\mathbb{Z}`$ and unit $`2^{-1} \in \mathbb{Z}_q^{\times}`$. Base-`q` expansion defines a bijection $`\mathrm{toDigits} : \mathbb{Z}_q \xrightarrow{\sim} \mathbb{N} \to \mathrm{Fin}\,q`$ with inverse $`\mathrm{ofDigits}(d)_r = \sum_{i=0}^{r-1} d_i q^i \bmod q^r`$. Equip $`\mathbb{Z}_q`$ with the canonical `q`-adic ultrametric

```math
d_q(x, y) :=
\begin{cases}
0, & x = y, \\
q^{-\inf\{n \ge 0 : (\mathrm{toDigits}\,x)_n \neq (\mathrm{toDigits}\,y)_n\}}, & x \neq y.
\end{cases}
```

   Under $`d_q`$, $`\mathrm{toDigits}`$ is an isometric homeomorphism onto the compact second-countable product space $`\mathbb{N} \to \mathrm{Fin}\,q`$, every level-`r` cylinder $`C_{r, a} := \{x \in \mathbb{Z}_q : x_r = a\}`$ satisfies $`\mathrm{diam}(C_{r, a}) = q^{-r}`$, and the Haar probability measure $`\mu_q := (\mathrm{ofDigits})_{\ast}\!\left(U_{\mathrm{Fin}\,q}^{\otimes \mathbb{N}}\right)`$ satisfies $`\mu_q(C_{r, a}) = q^{-r} = \mathrm{diam}(C_{r, a})^1`$, normalizing the ambient Hausdorff dimension to $`\dim_H(\mathbb{Z}_q, d_q) = 1`$.

2. **Geometric Product Law, Coding Map $`\Phi_q`$, and Projective Limit $`\pi_\infty^{(q)}`$:**
   Let $`\nu_{\mathrm{geom}}`$ be the probability measure on $`\mathbb{N}`$ with $`\nu_{\mathrm{geom}}(\{k\}) = 2^{-(k+1)}`$ (coding valuations $`g_i(k) := k_i + 1 \ge 1`$ with $`\mathbb{E}[g_i] = 2`$ and $`\mathrm{Var}(g_i) = 2`$), and set $`\mathbb{P} := \nu_{\mathrm{geom}}^{\otimes \mathbb{N}}`$ on $`\Omega := \mathbb{N} \to \mathbb{N}`$. Define $`\Phi_q : \Omega \to \mathbb{Z}_q`$ at each level $r \ge 0$ by the finite sum

```math
(\Phi_q(k))_r := \sum_{n=0}^{r-1} q^n \cdot 2^{-\sum_{i=0}^{n} (k_i + 1)} \pmod{q^r}, \qquad \pi_\infty^{(q)} := (\Phi_q)_{\ast}\mathbb{P}.
```

   Since $`q^r \equiv 0 \pmod{q^r}`$, $`\Phi_q(k) \in \mathbb{Z}_q`$ is well-defined, continuous, measurable, and equals the convergent `q`-adic series $`\sum_{n \ge 0} q^n / 2^{g_0 + \dots + g_n}`$. Let $`\pi_r^{(q)} := (\mathrm{proj}_r)_{\ast}\pi_\infty^{(q)}`$ on $`\mathbb{Z}/q^r\mathbb{Z}`$, level-`r` Radon–Nikodym density $`f_r(z) := q^r \pi_r^{(q)}(z_r)`$ ($`f_0 \equiv 1`$), quadratic energy $`L_r := \int_{\mathbb{Z}_q} f_r(z)^2\, d\mu_q(z) = q^r \sum_{y} \pi_r^{(q)}(y)^2`$ ($`L_0 = 1`$), and shell increment $`\Delta L_r := L_r - L_{r-1}`$ ($r \ge 1$).

3. **Fourier Transform, Shells $`S_r`$, and Rényi Entropies:**
   Identify the Pontryagin dual $`\widehat{\mathbb{Z}_q} \cong \mathbb{Z}[1/q]/\mathbb{Z} = \bigcup_{r \ge 0} q^{-r}\mathbb{Z}/\mathbb{Z}`$, with shells $`S_r := \{a \in \mathbb{Z}/q^r\mathbb{Z} : q \nmid a\}`$ ($`\lvert S_r \rvert = (q - 1) q^{r-1}`$, $r \ge 1$) and Fourier transform

```math
\phi_q(a / q^r) := \int_{\mathbb{Z}_q} e^{2\pi i a z_r / q^r}\, d\pi_\infty^{(q)}(z) = \sum_{y \in \mathbb{Z}/q^r\mathbb{Z}} \pi_r^{(q)}(y)\, e^{2\pi i a y / q^r}.
```

   For $`\alpha \ge 0`$, define the base-`q` Rényi entropy $`H_{\alpha, q}(\pi_r^{(q)})`$, cumulative Rényi dimension $`D_\alpha(q, r) := H_{\alpha, q}(\pi_r^{(q)}) / r`$, and differential Rényi rate $`d_\alpha(q, r) := H_{\alpha, q}(\pi_r^{(q)}) - H_{\alpha, q}(\pi_{r-1}^{(q)})`$:

```math
H_{\alpha, q}(\pi_r) :=
\begin{cases}
\log_q \lvert \mathrm{supp}(\pi_r) \rvert, & \alpha = 0, \\
-\sum_{\pi_r(y) > 0} \pi_r(y) \log_q \pi_r(y), & \alpha = 1, \\
\frac{1}{1 - \alpha} \log_q \sum_{\pi_r(y) > 0} \pi_r(y)^{\alpha}, & \alpha \notin \{0, 1\}.
\end{cases}
```

   Note that $`d_1(q, r) = 1 - \Delta D_{\mathrm{KL}, q}(r)`$ and $`d_2(q, r) = 1 - \log_q(L_r / L_{r-1})`$.

---

## 3. Track 1 (`[PROVEN]` Targets in `formal_mathlib/`, `Mathlib4 v4.37.1`)

All three modules live in `formal_mathlib/CollatzAnalytic/` (`0 sorry`, `0 warnings`, axioms strictly within `{propext, Classical.choice, Quot.sound}`); `formal/` (`Init`-only `v4.36.0`) remains completely untouched.

### Theorem A1 (`H014ZAdicCore.lean` & `H014ProjectiveSingularity.lean` — Stationarity, Mutual Singularity & Hausdorff Dimension)
For every odd integer $q \ge 3$ (prime or composite):
1. **Exact Affine Stationarity & Marginal Consistency:** Letting $`\mathrm{step}(k, x) := (q x + 1) \cdot 2^{-(k + 1)}`$,
   $`\mathrm{step}_{\ast}(\nu_{\mathrm{geom}} \otimes \pi_\infty^{(q)}) = \pi_\infty^{(q)}`$. For every $r \ge 0$, $`(\mathrm{proj}_r)_{\ast}\pi_\infty^{(q)} = \pi_r^{(q)}`$ is the unique stationary probability measure of the level-`r` Syracuse kernel $`T_r^{(q)}`$ (uniqueness follows from `r`-step nilpotency $`q^r = 0`$ in $`\mathbb{Z}/q^r\mathbb{Z}`$, requiring no primality hypothesis). At $q = 3$, $`\pi_r^{(3)}`$ coincides with `H013H010Unification.piH010 r` for every $r \ge 1$.
2. **Mutual Singularity & Explicit Hausdorff Dimension Bound ($\forall$ odd $q \ge 5$):** Using typical prefixes $`A_r(\delta) := \{k \in \mathbb{N}^r : \sum_{i=0}^{r-1} (k_i + 1) \le \lfloor (2 + \delta) r \rfloor\}`$ with subset-injection cardinality $`\lvert A_r(\delta) \rvert \le 2^{\lfloor (2 + \delta) r \rfloor}`$, Chebyshev on the subsequence $`r_n = (n + 1)^2`$ ($n \in \mathbb{N}$), first Borel–Cantelli (`measure_limsup_atTop_eq_zero`), $`\delta_m = (\log_2 q - 2)/(m + 1)`$, and `hausdorffMeasure_le_liminf_sum`, there exists a Borel measurable set $`S \subseteq \mathbb{Z}_q`$ such that

```math
\pi_\infty^{(q)} \perp \mu_q, \qquad \pi_\infty^{(q)}(S) = 1, \qquad \mu_q(S) = 0, \qquad \dim_H(S) \le \frac{2}{\log_2 q} < 1,
```

   relative to $`d_q`$ (in particular $`\dim_H(\pi_\infty^{(5)}) \le 2/\log_2 5 < 0.86136`$ and $`\dim_H(\pi_\infty^{(7)}) \le 2/\log_2 7 < 0.71242`$). *Attribution:* Pure mutual singularity vs. Haar and similarity dimension $`\dim_S = 2 / \log_2 q`$ for `(q, 2)` were proved in preprint (unformalized) by Chronopoulos (Aug 2026, Preprints.org `10.20944/preprints202608.0627.v1`); `H014` contributes the first Lean 4 + `Mathlib4` formalization (prime and composite odd $q \ge 5$) and explicit Hausdorff-dimension covering bound $`\dim_H(S) \le 2 / \log_2 q`$.

### Lemma A3 (`H014FourierShells.lean` — Universal Cross-Identity, Fourier Functional Equation, $`d_q`$-Orthogonality & Sharpened Shell Bounds)
For every odd $q \ge 3$ with multiplicative order $`d_q := \mathrm{ord}_q(2) \ge 2`$ ($`d_q \ge 3`$ for all odd $q \ge 5$):
1. **Universal Level-`r` Cross-Identity & Exponential Energy Floor ($\forall$ odd $q \ge 3$, $\forall r \ge 1$):**

```math
L_r - \frac{q}{3} L_{r-1} = \frac{2}{3} \int_{\mathbb{Z}_q} f_{r-1}(z)\, f_r(q z + 1)\, d\mu_q(z) \ge 0 \implies L_r \ge \left(\frac{q}{3}\right)^r.
```

2. **Exact Fourier Functional Equation ($\forall t \in \mathbb{Z}[1/q]/\mathbb{Z}$):**

```math
\phi_q(t) - \frac{1}{2}\,\phi_q(2^{-1} t) = \frac{1}{2}\, e^{2\pi i (2^{-1} t)}\,\phi_q(q \cdot 2^{-1} t).
```

3. **Parseval Decomposition & Triangle Shell Bounds:** $`\Delta L_r = \sum_{t \in S_r} \lvert \phi_q(t) \rvert^2`$ ($r \ge 1$), with $`(q - 1)/9 \le \Delta L_1 \le q - 1`$ and $`(q/9)\,\Delta L_{r-1} \le \Delta L_r \le q\,\Delta L_{r-1}`$ for all $r \ge 2$ (in particular $`\Delta L_r > 0`$ for all $r \ge 1$).
4. **Exact Neumann Expansion, $`d_q`$-Orthogonality Vanishing & Sharpened Bounds ($\forall r \ge 2$):** Defining the unitary shift $(U g)(t) := g(2^{-1} t)$ and $`h_r(t) := e^{2\pi i (2^{-1} t)}\,\phi_q(q \cdot 2^{-1} t)`$ on $`\ell^2(S_r)`$,

```math
\Delta L_r = \frac{q}{3}\,\Delta L_{r-1}\big(1 + \varepsilon_r(q)\big), \qquad \varepsilon_r(q) := 2 \sum_{k=1}^{\infty} 2^{-k}\,\frac{\mathrm{Re}\,\langle U^k h_r, h_r \rangle_{\ell^2(S_r)}}{\lVert h_r \rVert_{\ell^2(S_r)}^2}.
```

   Translation invariance $`t \mapsto t + j/q`$ on $`S_r`$ annihilates $`\langle U^k h_r, h_r \rangle = 0`$ whenever $`d_q \nmid k`$, and for $`k = m d_q`$ (with $`b_k := (2^k - 1)/q \in \mathbb{Z}_{>0}`$) reduces the inner product strictly to the prior shell $`S_{r-1}`$:

```math
\mathrm{Re}\,\langle U^k h_r, h_r \rangle = q\,\mathrm{Re} \sum_{s \in S_{r-1}} e^{-2\pi i\, 2^{-k} b_k s}\,\phi_q(2^{-k} s)\,\overline{\phi_q(s)} \qquad (d_q \mid k).
```

   Consequently, for every odd $q \ge 3$ and every $r \ge 2$:

```math
\lvert \varepsilon_r(q) \rvert \le \frac{2}{2^{d_q} - 1}, \qquad \frac{q}{3}\left(1 - \frac{2}{2^{d_q} - 1}\right)\Delta L_{r-1} \le \Delta L_r \le \frac{q}{3}\left(1 + \frac{2}{2^{d_q} - 1}\right)\Delta L_{r-1}.
```

   Specifically: `q = 3` ($`d_3 = 2`$) gives $`[\frac{1}{3}, \frac{5}{3}]`$; `q = 5` ($`d_5 = 4`$) gives $`[\frac{13}{9}, \frac{17}{9}]`$; `q = 7` ($`d_7 = 3`$) gives $`[\frac{5}{3}, 3]`$; and every odd $q \ge 5$ obeys unconditional exponential shell growth $`\Delta L_r \ge \frac{25}{21}\,\Delta L_{r-1}`$.
5. **Unconditional Rényi-2 Upper Bound ($\forall$ odd $q \ge 5$):** From $`L_r \ge (q/3)^r`$, $`D_2(q, r) = 1 - r^{-1}\log_q L_r \le \log_2 3 / \log_2 q`$ (`<= 0.68261` for `q = 5`, `<= 0.56458` for `q = 7`).

---

## 4. Track 2 (`[OPEN]` Empirical Sub-Hypotheses, Falsifiers & Compute Architecture)

### Compute Architecture & Resource Budget (Workflow v2: `<= 8` threads, `<= 4 GiB` RAM)
- **Exact Python Oracle (`research/H014_qadic_projective_measure/experiment.py`):** Pure stdlib `int` / `fractions.Fraction` solver verifying Theorem A1 stationarity, nilpotency, marginal consistency, and Lemma A3's universal cross-identity (`q = 3: r <= 4`, `q = 5: r <= 3`, `q = 7: r <= 2`, `q = 9: r <= 2`) plus IEEE `f64` verification of Lemma A3 Fourier functional equation, $`d_q`$-orthogonality, and Neumann series (`q = 3: r <= 5`, `q = 5: r <= 4`, `q = 7: r <= 3`, `q = 9: r <= 3`, `q = 15: r <= 2`), plus `--verify-rust` bit-parity auditor and `2` dark-mode Matplotlib figures via `collatz_lab.viz._style`.
- **Zero-Dependency Rust Engine (`native/crates/h014-adic-measure`, `std` + `collatz-core` only):**
  - Spine-folded spatial solver $`O(q^{r-1})`$ in `f64` (storing current + prior level): `q = 5: r <= 12` (`0.44 GiB`), `q = 7: r <= 10` (`0.34 GiB`), plus lightweight `q = 3: r <= 18` spatial $\Delta L_r$ baseline for `H014-c` (`1.28 GiB`).
  - In-place radix-`q` Cooley–Tukey `complex128` FFT: `q = 3: r <= 16` (`656.8 MiB`), `q = 5: r <= 11` (`745.1 MiB`), `q = 7: r <= 9` (`615.7 MiB`) — peak RSS `< 1.6 GiB` (`< 40%` of the `4 GiB` cap).
  - Because Lemma A3 expresses $`\varepsilon_r^{\mathrm{Neumann}}(q)`$ purely through the level-`(r - 1)` FFT on $`S_{r-1}`$, exact `< 1e-12` parity against $`\varepsilon_r^{\mathrm{spatial}}(q) = \frac{\Delta L_r}{(q/3)\Delta L_{r-1}} - 1`$ is verified over **`q = 5: r = 2..12`** (full range), **`q = 7: r = 2..10`** (full range), and the critical baseline **`q = 3: r = 2..17`** (`r = 18` spatial-only).

### `H014-b` (`[OPEN]` — Strict Coding-Collision Entropy Gap & Full Rényi Dimension Spectrum for $q = 5, 7$)
- **Observables (`q = 5: r = 1..12`, `q = 7: r = 1..10`):** Full Rényi spectrum $`D_\alpha(q, r)`$ and differential $`d_\alpha(q, r)`$ over $`\alpha \in \{0, 0.25, 0.5, 0.75, 1.0, 1.25, 1.5, 1.75, 2.0\}`$ (noting $`d_0(q, r) = 1`$ for $r \ge 2$ since $`\lvert \mathrm{supp}(\pi_r^{(q)}) \rvert = d_q q^{r-1}`$ for $`q \in \{5, 7\}`$, and $`D_\alpha`$ is guaranteed non-increasing in $\alpha$ by Jensen while finite-`r` monotonicity of differential $`d_\alpha`$ is `[OPEN]` empirical).
- **Consistency check with `H012`:** Verify $`\lvert d_2(q, r_{\max}) - \log_q 3 \rvert \le 0.001`$ (equivalent to `H012`'s $`L_r / L_{r-1} \to q/3`$).
- **Dual-Tail Estimator for `(b1)` on differential $`d_1(q, r) = 1 - \Delta D_{\mathrm{KL}, q}(r)`$:** Set $`\Delta_r := d_1(q, r) - d_1(q, r-1)`$, $`\lambda_r := \Delta_r / \Delta_{r-1}`$, and observed gap $`g_{\mathrm{obs}}(q) := 2/\log_2 q - d_1(q, r_{\max})`$. Compute BOTH:
  - **Geometric Aitken tail** (valid only when $`\Delta_r > 0`$, $`0 < \lambda_r < 0.85`$, and $`\lambda_r`$ is **non-increasing** over the last `3` levels): $`\mathrm{tail}_{\mathrm{geo}} := \Delta_{r_{\max}}\,\lambda_{r_{\max}} / (1 - \lambda_{r_{\max}})`$.
  - **Algebraic tail cross-check** (fitting $`\Delta_r \approx c\,r^{-(\beta + 1)}`$ on the top `4` levels with `R^2 >= 0.95`): midpoint-corrected discrete tail $`\mathrm{tail}_{\mathrm{alg}} := c / (\beta\, (r_{\max} + 0.5)^{\beta})`$ for $`\beta > 0`$.
- **3-Way Verdict Criteria:**
  1. **(b1) Strict coding-collision gap:** `SUPPORTED_EMPIRICALLY` iff $`g_{\mathrm{obs}}(5) \ge 0.010`$, $`g_{\mathrm{obs}}(7) \ge 0.0015`$, geometric criteria pass ($`\Delta_r > 0`$, $`0 < \lambda_r < 0.85`$, non-increasing), algebraic fit has $`\beta \ge 1`$ (`R^2 >= 0.95`), and $`\max(\mathrm{tail}_{\mathrm{geo}}, \mathrm{tail}_{\mathrm{alg}}) \le 0.20 \cdot g_{\mathrm{obs}}(q)`$; `REFUTED` iff BOTH the geometric lower-bound tail and well-fit (`R^2 >= 0.95`, $`\beta \ge 1`$) algebraic tail unanimously push the extrapolated gap $`2/\log_2 q - \widehat{d}_1(q)`$ to `<= 1e-3` (`q = 5`) / `<= 5e-4` (`q = 7`) or exceed `0.50 * g_obs`; `INCONCLUSIVE` iff oscillating ($`\Delta_{r_{\max}} \le 0`$ or $`\lambda_{r_{\max}} \le 0`$), geometric and algebraic tails disagree, $`\beta < 1`$, `R^2 < 0.95`, or conservative tail lies in `(0.20, 0.50] * g_obs`.
  2. **(b2) Strict multifractality across $`\alpha \in [0, 2]`$:** `SUPPORTED_EMPIRICALLY` iff $`d_0 > d_{0.5} > d_1 > d_{1.5} > d_2`$ at $`r_{\max}`$ for both $q = 5, 7$ with $`d_1(q, r_{\max}) - d_2(q, r_{\max}) \ge 0.10`$; `REFUTED` otherwise.

### `H014-c` (`[OPEN]` — Exponential Phase Decorrelation & Finite-Window Fourier Shell Decay for $`q \in \{5, 7\}`$ vs. Critical $q = 3$ Baseline)
- **Observables:**
  - *(c1)* Spatial phase defect $`\varepsilon_r^{\mathrm{spatial}}(q)`$ (`q = 5: r = 2..12`, `q = 7: r = 2..10`, critical baseline `q = 3: r = 2..18`) and Lemma A3 $`S_{r-1}`$ Neumann parity (`< 1e-12` on `q = 5: r = 2..12`, `q = 7: r = 2..10`, `q = 3: r = 2..17`).
  - *(c2)* Strictly framed as a **finite-window quantitative Fourier shell decay & localization study** (never claiming asymptotic proof or refutation of the Rajchman property): $`M_\infty(q, r) := \sup_{t \in S_r} \lvert \phi_q(t) \rvert`$, exact Parseval lower bound $`\mathrm{RMS}_r(q) := \sqrt{\Delta L_r / ((q-1) q^{r-1})}`$, localization ratio $`R_r(q) := M_\infty(q, r) / \mathrm{RMS}_r(q)`$, and both power-law ($`C r^{-\kappa_q}`$) and exponential ($`C \beta_q^r`$) fits over the top `6` shells (`q = 5: r <= 11`, `q = 7: r <= 9`, critical baseline `q = 3: r <= 16`).
- **3-Way Verdict Criteria:**
  1. *(c1) Summable exponential phase decorrelation:* `SUPPORTED_EMPIRICALLY` iff fitted $`\theta_q \le 0.70`$, $`\lvert \varepsilon_r(q) \rvert \le 10^{-3}`$ by `r = 14 / 10 / 8` (`q = 3 / 5 / 7`), and Neumann parity `< 1e-12`; `REFUTED` iff $`\lvert \varepsilon_r(q) \rvert > 10^{-3}`$ across the top `4` levels or non-summable; `INCONCLUSIVE` in between.
  2. *(c2) Finite-window Fourier shell decay:*
     - `q in {5, 7}` (`[OPEN]` finite-window diagnostic): `SUPPORTED_EMPIRICALLY` (rapid finite-window decay) iff $`M_\infty(q, r)`$ decreases monotonically on the top `4` shells, $`M_\infty(q, r_{\max}) < 0.10`$, and $`\kappa_q > 1.0`$ (or $`\beta_q < 0.92`$); `REFUTED` (rapid finite-window decay only) iff non-monotone on top `4` shells or $`M_\infty(q, r_{\max}) \ge 0.15`$ with $`\kappa_q < 0.5`$; `INCONCLUSIVE` in between.
     - `q = 3` (critical baseline; Tao 2022 Prop. 1.17 already `[PROVEN]` superpolynomial decay): `SUPPORTED_EMPIRICALLY` (finite-window exponential regime) iff on `r = 11..16`, $`\beta_3 \le 0.85`$ and $`M_\infty(3, 16) < 0.02`$; `REFUTED` (exponential finite-window sub-hypothesis only) iff $`\beta_3 > 0.90`$ or $`M_\infty(3, 16) \ge 0.05`$; `INCONCLUSIVE` in between.
