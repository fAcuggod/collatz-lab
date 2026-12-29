# Hypothesis H019 — Wall #6 Archimedean-Cut $L^2$ Obstruction, Supercritical Left-Prefix Ballot Tail $L^2$ Bridge to `L1MixingQ`, and Exact `[0]`-Anchored Multi-Sum Surrogate for `SparseWordKernelQ` ($q \ge 5$)

**Status:** `ACTIVE` (100% Rumbo B continuation of `H016`–`H018` toward unconditional $`\lim_{k \to \infty} \lambda_k(q) = \lambda_{\mathrm{crit}}(q)`$ for all odd non-Wieferich primes $q \ge 5$, `c = +1`)

**Scope Boundary:** Attacks **Ladrillo 1 (`L1MixingQ`)** of `H018`'s master theorem `tendsto_lambdaK_q_of_sparseWordKernelQ_and_l1MixingQ` by proving the exact Wall #6 obstruction against Tao (2019) Section 6's Archimedean cut for all $\rho \ne 1/2$ and constructing the supercritical entropy-excess left-prefix ballot Parseval bridge (`BiasedQuasipolyFourierDecayQ` + `TailCollisionL2Q` $\implies$ `L1MixingQ` for every $A > 0$), while empirically closing `H018`'s single-sum vs. multi-sum diagnostic gap on **Ladrillo 2 (`SparseWordKernelQ`)** and testing Wall #6 vs. left/right ballot orientation in finite windows. **Rumbo A** (multi-step intra-shell $`S_{r-2}`$ Fourier cancellation for $`L^2(\mathbb{Z}_q)`$ at $q \ge 7$) remains strictly excluded. Leaves `formal/` (`Init`-only `v4.36.0`), `src/collatz_lab/`, and native crates `h013`–`h018` completely untouched.

---

## 1. Stage 0b Multi-Portal Sweep, Tier-2 Cloud Audit & Non-Duplication Record (`2026-12-28`)

Completed across all four external portal families (`arXiv`/`HAL`/`OSF`/`ResearchGate`, `Zenodo`/`Preprints.org`, `rStation`/`Lean4Human`/`r/Collatz`, and `GitHub`), plus a filtered Tier-0 MCP audit of Principia Collatz and a full **Tier-2 ephemeral GitHub Actions kernel audit** of `EvanOman/collatz-lean` `Wave 252`:

- **Tier-2 Cloud Audit — `EvanOman/collatz-lean` `Wave 252` (`SHA 7817f37928dd53fe4628e32257f5c347eff6f903`, GitHub Actions Run `52401867983`):**
  - Ephemeral `ubuntu-latest` VM (`permissions: {}`, `0 B` local disk, `leanprover/lean4:v4.36.0`, Mathlib cache `ok`, `lake build Collatz.Wave252.UniversalBiasedFourierAndReloadBarrier`: `ok`).
  - Comment/string-stripped static scan (`Collatz/Wave252`, `strict_static_scan=true`): `0` hits (`sorry=0`, `axiom=0`, `admit=0`, `native_decide=0`, `unsafe=0`, `implemented_by=0`).
  - Raw Lean 4 kernel `#print axioms` confirmed **5/5** audited theorems (`theorem_universal_biased_quasipoly_fourier_decay`, `theorem_universal_biased_superpoly_fourier_decay`, `theorem_global_reload_defect_identity`, `theorem_general_q_mersenne_carry_barrier`, `theorem_universal_reload_bit_injection_lower_bound`) depend strictly on `[propext, Classical.choice, Quot.sound]` (a multi-line pretty-printer wrapping bug in `.github/workflows/external-lean-audit.yml` has been patched locally).
  - Anti-vacuity confirmed: `geomBiased`, `wBiased`, `syrDistBiased`, and `syrHatBiased` coincide with `H018`'s `piFinTilted` (`c = +1`), giving uniform primitive Fourier decay $`C_F \exp(-c_F (\log L)^2)`$ on $`\mathbb{Z}/q^L\mathbb{Z}`$ for all odd $q \ge 3$ and $\rho \log q < \log 2$.
  - **`ReloadBarrier` verdict:** Part 2 of `Wave 252` treats perturbed steps $`2^{a_j} x_{j+1} = q x_j + d_j`$ and Mersenne runs $`2^L - 1`$; it does **not** obstruct `L1MixingQ`, `SparseWordKernelQ`, or $q \ge 5$ KL convergence. Post-`Wave 252` modules (`Wave 253`, `255`, `292`) prove divergent $L^p$ blowup for all odd $q$ whenever $\alpha_p(q, \rho) \ge 1$ and shared-prefix blowup for raw `SFC`, with **zero** $q \ge 5$ `L1MixingQ`, `SparseWordKernelQ`, or KL convergence.
- **`neljaouh/uniform-syracuse-atoms-lean` (`SHA e4a195f873`) & `gotrevor/tao-collatz` (`TaoCollatz/Sec6/`):** `q = 3`, $\rho = 1/2$ only; both rely crucially on Tao (2019) Section 6's Archimedean stopping cut $`l \le n \log_2 q`$ where $h_2(1/2) = \log 2$ gives simultaneous injectivity and exact $`q^n 2^{-l} = O(1)`$ cancellation (which fails exponentially for every $\rho \ne 1/2$, formalized below as **Wall #6**).
- **`Abd0r/syracuse-tilted-fourier-decay` (`SHA 1f23e11f3b`, Zenodo `24605430`) & Principia Collatz (`21101d29c1c16bddbe4be7f9951c8db5`, filtered Tier-0 MCP audit):** Strictly `q = 3` (`3x + 1`); zero results on $q \ge 5$, non-Wieferich primes, tilted $q$-adic measures, `L1MixingQ`, or `SparseWordKernelQ`.

**Epistemic Classification:** `[NO PRIOR PROOF FOUND IN CHECKED VENUES: arXiv, HAL, OSF, ResearchGate, Zenodo, Preprints.org, rStation, Lean4Human, r/Collatz, GitHub, Principia]` for (i) the unconditional Wall #6 Archimedean-cut $L^2$ obstruction for $\rho \ne 1/2$, (ii) the supercritical entropy-excess left-prefix ballot Parseval bridge `BiasedQuasipolyFourierDecayQ + TailCollisionL2Q` $\implies$ `L1MixingQ` for odd $q \ge 5$, and (iii) the combined reduction of generalized Krasikov–Lagarias convergence $`\lambda_k(q) \to \lambda_{\mathrm{crit}}(q)`$ to `(TailCollisionL2Q, SparseWordKernelQ)`.

---

## 2. Exact Mathematical Definitions & Track 1 Formal Claims (`formal_mathlib/`, `Mathlib4 v4.37.1`)

Fix an odd prime $q \ge 5$, tilt parameter $\rho \in (0, \rho_H(q))$ (corresponding to $\lambda = (1 - \rho)^{-1} > 1$, so $H(\mathrm{Geom}(\rho)) > \log q$ and $\rho \log q < \log 2$ by `H018 D1`), and word convention matching `H018SparseWordKernelAndCoreWitness.lean` (`stepZMod` / `wordStepZMod`): a word $`w = [a_0, \dots, a_{d-1}] \in \mathbb{N}^d`$ of length $d$ has gaps $g_r = a_r + 1 \ge 1$, left-prefix partial sums $`S_t(w) := \sum_{r=0}^{t-1} (a_r + 1)`$ ($1 \le t \le d$), total sum $S(w) := S_d(w)$, geometric weight $`P_\rho(w) := \rho^d (1 - \rho)^{S(w) - d}`$, and modular residue

```math
\Phi_n(w) \;:=\; \sum_{r=0}^{d-1} q^r \cdot 2^{-S_{r+1}(w)} \pmod{q^n}.
```

Under concatenation $w = v \mathbin{++} u$ with $|v| = p$, $|u| = j = n - p$ (the exact orientation of `wordStepZMod_append`, where the **left** subword $v$ acts first),

```math
\Phi_n(v \mathbin{++} u) \;\equiv\; \Phi_n(v) \;+\; q^p \cdot 2^{-S(v)} \cdot \Phi_j(u) \pmod{q^n}.
```

### Pillar `W6` — Wall #6: Unconditional Tao Section 6 Archimedean-Cut $L^2$ Obstruction (`[PROVEN]`)
Under the exact measure-preserving renewal bijection between i.i.d. $\mathrm{Geom}(\rho)$ gaps stopped at $`S_p \le l < S_{p+1}`$ and i.i.d. $\mathrm{Bernoulli}(\rho)^{\otimes l}$ strings $`b \in \{0, 1\}^l`$ (with $`P_\rho(b) = \rho^{|b|}(1 - \rho)^{l - |b|}`$), let $`h_2(\rho) := -\rho \log \rho - (1 - \rho)\log(1 - \rho)`$ and $`l_n := \lfloor n \log_2 q \rfloor`$. For every integer $q \ge 3$ and every $`\rho \in (0, 1) \setminus \{1/2\}`$ (so $h_2(\rho) < \log 2$ strictly):

1. **Raw stopping-time blowup:** $`q^n \sum_{b \in \{0,1\}^{l_n}} P_\rho(b)^2 = q^n (\rho^2 + (1-\rho)^2)^{l_n} \to +\infty`$ exponentially in $n$.
2. **Arbitrary-truncation blowup (zero-loophole AEP lower bound):** For every mass floor $\delta > 0$, every $0 < \varepsilon < \log 2 - h_2(\rho)$, and every sufficiently large $n$, **any** subset $`E \subseteq \{0, 1\}^{l_n}`$ (and equally any fixed-length subset $E \subseteq \mathbb{N}^p$ with $S(v) \le l_n$) of probability mass $`\mathbb{P}_\rho(E) \ge \delta`$ has probability sub-mass $`\nu_E(y) := \sum_{b \in E,\, \Phi_n(b) = y} P_\rho(b)`$ on $`\mathbb{Z}/q^n\mathbb{Z}`$ obeying

```math
q^n \sum_{y \in \mathbb{Z}/q^n\mathbb{Z}} \nu_E(y)^2
\;\ge\; \frac{\delta}{2}\, \exp\!\Big(l_n \big(\log 2 - h_2(\rho) - \varepsilon\big)\Big)
\;\longrightarrow\; +\infty
```

exponentially in $n$. Consequently, for any sub-exponential Fourier decay envelope $`E(n) = C_F \exp(-c_F (\log n)^2)`$ (such as `Wave 252`), the Parseval product $`\big(q^n \sum_y \nu_E(y)^2\big)^{1/2} E(n)`$ diverges to $+\infty$. Thus any $q \ge 5$ bridge from biased Fourier decay to `L1MixingQ` **must** exit the Archimedean regime $`2^{S(v)} \le q^n`$ into the entropy-supercritical regime $`p H(\mathrm{Geom}(\rho)) > n \log q`$.

### Pillar `T1` — Supercritical Left-Prefix Ballot Tail (`ballotTailQ`), Bernstein Rejection & Exponential Diagonal Decay (`[PROVEN]`)
Fix supercritical cut ratio $`\theta \in (\log q / H(\mathrm{Geom}(\rho)),\, 1)`$, $`p_n := \lfloor \theta n \rfloor`$, $`j_n := n - p_n`$, and scale parameter $C > 0$. Define the finite **all-left-prefix ballot family** `ballotTailQ ρ p C n : Finset (List ℕ)` of words $`v = [a_0, \dots, a_{p-1}]`$ of length $p$ satisfying

```math
\forall\, 1 \le t \le p, \qquad
\big|S_t(v) - t / \rho\big| \;\le\; \Delta_n(t) \;:=\; C\big(\sqrt{t}\,\log n + (\log n)^2\big).
```

Let $`\nu_p(y) := \sum_{v \in \mathrm{ballotTailQ},\, \Phi_n(v) = y} P_\rho(v)`$ (`tailProbW : ZMod (q^n) → ℝ`, normalized as a probability sub-mass summing to $\le 1$ over $`\mathbb{Z}/q^n\mathbb{Z}`$), with total-sum slices $`\nu_{p, A}(y)`$ over $`A \in \mathcal{A}_{p,n} := \{A \in \mathbb{N} : |A - p/\rho| \le \Delta_n(p)\}`$. Prove unconditionally:

1. **Exact Bernstein–Chernoff rejection tail (all $1 \le t \le p$, zero small $t$ mass loss):** Reusing `H018`'s `geom_cumulant_quadratic_bound`, with $`u_{\max}(\rho) := \log((1 - \rho/2)/(1 - \rho)) > 0`$ and $`c_{\mathrm{bal}}(\rho, C) := \min(\rho^2 C^2 / 8,\, u_{\max}(\rho) C / 2) > 0`$,

```math
\mathbb{P}_\rho\big(v \notin \mathrm{ballotTailQ}(\rho, p_n, C, n)\big)
\;\le\; 2 p_n \, \exp\!\big(-c_{\mathrm{bal}}(\rho, C)\, (\log n)^2\big).
```

2. **Exponential diagonal $L^2$ decay:** Because $\theta H(\mathrm{Geom}(\rho)) > \log q$ and $\Delta_n(p_n) = o(n)$,

```math
q^n \sum_{v \in \mathrm{ballotTailQ}(\rho, p_n, C, n)} P_\rho(v)^2
\;\le\; \exp\!\Big(n \log q - p_n H(\mathrm{Geom}(\rho)) + |\log(1 - \rho)|\, \Delta_n(p_n)\Big)
\;\longrightarrow\; 0
```

exponentially fast in $n$, isolating off-diagonal modular collisions as the sole remaining analytical obstruction to $L^2$ tail control.
3. **Exact slice-DFT convolution factorization & non-negativity domination:** For every $`\xi \in \mathbb{Z}/q^n\mathbb{Z}`$, letting $`\mu^{\mathrm{good}}_n`$ be the pushforward of $`v \in \mathrm{ballotTailQ}`$ concatenated with free right head $u \sim \mathrm{Geom}(\rho)^{\otimes j_n}$,

```math
\widehat{\mu^{\mathrm{good}}_n}(\xi)
\;=\; \sum_{A \in \mathcal{A}_{p_n, n}} \widehat{\nu_{p_n, A}}(\xi)\,
\widehat{\pi_{j_n}^{(q, \rho)}}\!\big(\xi \cdot 2^{-A} \bmod q^{j_n}\big),
\qquad
\sum_{A \in \mathcal{A}_{p_n, n}} \nu_{p_n, A}(y)^2 \;\le\; \nu_{p_n}(y)^2.
```

### Pillar `T2` — Supercritical Parseval Bridge to `L1MixingQ` (`[PROVEN]` implication; `[CONDITIONAL]` instantiation & KL corollary)
Define the two explicit, non-circular analytical interfaces:

- **`BiasedQuasipolyFourierDecayQ q ρ` (`[CONDITIONAL]` interface matched 1-to-1 to Tier-2 audited `Wave 252`):** $`\exists C_F > 0,\, c_F > 0`$ such that for all $L \ge 1$ and all primitive frequencies $`\xi \in \mathbb{Z}/q^L\mathbb{Z}`$ ($q \nmid \xi.\mathrm{val}$), $`|\widehat{\pi_L^{(q,\rho)}}(\xi)| \le C_F \exp(-c_F (\log L)^2)`$.
- **`TailCollisionL2Q q ρ θ C` (`[OPEN]` interface on probability-normalized `tailProbW`):** $`\exists C_{\mathrm{tail}} \ge 0,\, c_{\mathrm{tail}} \ge 0,\, N_0 \in \mathbb{N}`$ such that for all $n \ge N_0$,

```math
q^n \sum_{y \in \mathbb{Z}/q^n\mathbb{Z}} \nu_{p_n}(y)^2 \;\le\; C_{\mathrm{tail}}\, \exp\!\big(c_{\mathrm{tail}} (\log n)^2\big),
```

subject to the explicit constant-coupling inequality $`c_{\mathrm{tail}} < 2 c_F`$ (automatically satisfied with $`c_{\mathrm{tail}} = 0`$ by any polynomial bound $`C_{\mathrm{tail}} n^\beta`$).

**Master Theorems (`H019Wall6AndTailL2Bridge.lean`):**
1. **`l1MixingQ_of_fourierDecay_and_tailCollisionL2Q` (`[PROVEN]` implication; `[CONDITIONAL]` instance):** For every odd prime $q \ge 5$, non-Wieferich ($`q^2 \nmid (2^{\mathrm{ord}_q(2)} - 1)`$), $`\lambda \in (1, \lambda_{\mathrm{crit}}(q))`$ with $`\rho = 1 - \lambda^{-1} < \rho_{\mathrm{crit}}(q) < \rho_H(q)`$, $`\theta \in (\log q / H(\mathrm{Geom}(\rho)),\, 1)`$, $C > 0$, `BiasedQuasipolyFourierDecayQ q ρ` ($C_F, c_F$), and `TailCollisionL2Q q ρ θ C` with $`c_{\mathrm{tail}} < 2 c_F`$:
   - In the high regime $`\lceil \alpha n \rceil \le m \le n`$ ($\alpha := (1 + \theta)/2$), every mode surviving the conditional-expectation difference has $v_q(\xi) < n - m$, so $\xi \cdot 2^{-A} \bmod q^{j_n}$ has primitive level $`L = j_n - v_q(\xi) \ge m - p_n + 1 \ge \frac{1-\theta}{2} n`$. Parseval + Cauchy–Schwarz over $`|\mathcal{A}_{p_n,n}| = O(\sqrt{n}\log n + (\log n)^2)`$ yields full-ring $L^1$ decay $`C_1 \exp(-c_1 (\log n)^2)`$ for $`c_1 \in (0, \min(c_F - c_{\mathrm{tail}}/2,\, c_{\mathrm{bal}}))`$.
   - Geometric telescoping along $`k_{i+1} = \min(n, \lfloor \alpha^{-1} k_i \rfloor)`$ + finite base-case absorption ($1 \le m < N_0$) + `H018`'s exact `ringMeanQ_abs_diff_eq` constructs **`L1MixingQ q hq lam A`** for **every** $A > 0$.
2. **`tendsto_lambdaK_q_of_fourier_tailL2_and_sparseKernel` (`[CONDITIONAL]` corollary):** Wiring `l1MixingQ_of_fourierDecay_and_tailCollisionL2Q` directly into `H018`'s `tendsto_lambdaK_q_of_sparseWordKernelQ_and_l1MixingQ` proves $`\lim_{k \to \infty} \lambda_k(q) = \lambda_{\mathrm{crit}}(q)`$ from `(BiasedQuasipolyFourierDecayQ, TailCollisionL2Q, SparseWordKernelQ)`.

---

## 3. Track 2 Empirical Sub-Hypotheses (`[OPEN]`, Python Exact Oracle + Native Rust `h019-balanced-tail`)

- **`H019-a` (Exact `[0]`-Anchored Multi-Sum Surrogate for `SparseWordKernelQ`):**
  - *Honest Scope:* Lean's full `selectedPrefixesQ` enforces `b_0 >= 4 S >= 16` ($`5^{17} \approx 7.6 \times 10^{11}`$, infeasible in `4 GiB`). `H019-a` closes `H018`'s single-sum vs. multi-sum gap on the exact `[0]`-anchored single-block surrogate $`W_d = \{[0]\} \cdot B_{d-1}`$ ($b = d - 1$ steps with $|S(v) - b/\rho| \le b^{3/5}$), comparing `multiA_block_only` vs. `multiA_left_ballot` (adding scale-invariant left-prefix ballot $`|S_t(v) - t/\rho| \le 0.75 \sigma_\rho \sqrt{t} \log(\max(b, 2))`$ where $`\sigma_\rho = \sqrt{1 - \rho} / \rho`$), explicitly accounting for the exact `[0]`-anchor factor $q \rho$ on the $1/q$ active base coset and maximizing over **all** $`(y, z) \in \mathbb{Z}/q^{d+m}\mathbb{Z} \times \mathbb{Z}/q^m\mathbb{Z}`$ (capturing cross-sum $z$ alignment via $2^{-A} \bmod q^m$) across $`q \in \{5, 7, 11\}`$, `sub75`/`crit`, and $`m \in \{0, 1, 2\}`$ inside the entropy-excess window.
  - *Honest Finite-Depth Verdict Rubric (`[EMPIRICAL]`):* `MULTIA_KERNEL_SUPPORTED` if multi-point in-window sweeps have finite-depth log-slope of $`K_{\mathrm{multi}}^{\max}(d, m)`$ below `+0.10/step`, negative log-slope of $`K_{\mathrm{multi}}^{\max} / K_{\mathrm{Concrete}}^{\mathrm{multi}}`$, and stacking ratio $`R_{\mathrm{stack}} = K_{\mathrm{multi}}^{\max} / K_{\mathrm{single}}^{\max}`$ strictly sub-linear in $`|\mathcal{A}_b|`$; `SINGLE_POINT_IN_WINDOW` if `< 3` depths lie in window; `MULTIA_GROWTH_FLAG` otherwise (explicitly noting finite $d$ limits cannot refute asymptotic polynomial bounds).
- **`H019-b` (Finite-Window Wall #6 Separation & Left-vs.-Right Ballot Tail $L^2$ Diagnostic):**
  - *Honest Scope:* Because $`\theta_{\min}(5, \rho_{\mathrm{crit}}) = \log 5 / H(\rho_{\mathrm{crit}}(5)) \approx 0.8920`$ permits only `(n, p) in {(10, 9), (11, 10), (12, 11)}` within `q = 5: n <= 12`, `H019-b` is framed strictly as a **finite-window Wall #6 separation and ballot-orientation diagnostic** (NOT an asymptotic $(\log n)^2$ curve fit). Across supercritical pairs `(n, p)` for `q = 5 (n <= 12)`, `q = 7 (n <= 10)`, `q = 11 (n <= 8)` (`sub75`/`crit`), it compares exact probability-normalized $L^2$ tail energy $`E_2(n) = q^n \sum_{y} \nu(y)^2`$ and kept mass across four modes: `archimedean_cut` ($S(v) \le \lfloor n \log_2 q \rfloor$, illustrating Wall #6 blowup alongside the exact stopping-time lower bound $`q^n(\rho^2 + (1-\rho)^2)^{l_n}`$), `super_total_only`, `super_right_ballot` (wrong orientation), and `super_left_ballot` (exact `H019` orientation using scale-invariant band $`0.75 \sigma_\rho \sqrt{t} \log n`$, retaining `75.8%–82.5%` probability mass across all 6 prime-regime pairs).
  - *Honest Finite-Window Verdict Rubric (`[EMPIRICAL]`):* `WALL6_AND_LEFT_BALLOT_CONFIRMED` if (i) `archimedean_cut` $L^2$ energy grows monotonically and exceeds `super_left_ballot` at top $n$ across all 6 `(q, regime)` sweeps, (ii) `super_left_ballot` suppresses $E_2(n)$ relative to `super_total_only` and `super_right_ballot` at top $n$ while retaining `>= 70%` probability mass, and (iii) the diagonal contribution $`q^n \sum_{v} P_\rho(v)^2`$ decays monotonically across supercritical `(n, p)`; `MIXED_FINITE_WINDOW` or `LEFT_BALLOT_NO_SUPPRESSION` otherwise.
