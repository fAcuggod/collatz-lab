# H010 Hypothesis — 3-Adic Spine-Folded Syracuse Transfer Law, Critical $L^2$ Energy Growth, Dead-Shadow Anti-Correlation & Inverse-Subtree Equidistribution

- **ID:** `H010`
- **Slug:** `spine_folded_transfer`
- **Status:** `CLOSED`
- **Track:** Dual-Track A / B (`Python` exact oracle + `Rust` `h010-transfer` scaling + `Lean 4` `Init`-only formalization)
- **Queued Follow-Up (`H011`):** Inverse-word MitM root-collision spectrum ($`D_w \equiv 2^V \pmod{3^s}`$) and `2`-adic De Bruijn coupling

---

## 1. Stage 0 Literature Positioning & Non-Overlap Separation

Following the Bourgain–Konyagin / Artin pivot closing the modular cycle-count spectral saga (`H005–H009`, see [H009 results](../H009_multibridge_quasimode_nogo/results.md)), `H010` pivots orthogonally to Front 4 ([ROADMAP.md](../ROADMAP.md)): the geometry and measure-theoretic transfer of the **inverse Syracuse tree**.

- **`[LITERATURE]` / `[REPO]` (Existing Foundations):**
  - **Tao (2019/2022, `arXiv:1909.03562`):** Introduces the Syracuse skew Markov kernel $T_r$ on $\mathbb{Z}/3^r\mathbb{Z}$, its unique stationary distribution $\pi_r$ (`pi_r(3k) = 0`), projective consistency across levels, and Fourier transport establishing log-density-`1` descent (`[PROVEN]`), while bypassing explicit spectral-gap / fine-scale $L^p$ transfer mechanics and leaving density-`0` exceptions `[OPEN]` (already referenced in [H006 HYPOTHESIS](../H006_complex_cauchy_spectrum/HYPOTHESIS.md#L17)).
  - **Wirsching (1998, 2003) & Tavares (2026, `arXiv:2608.27617`):** Average predecessor counts over `3`-adic cylinders via Elka path sums and a base-`3` Fabius-like invariant density; Tavares (`2026`) resolves Conjectures `1` and `3`, leaving Conjecture `2` / uniform lower-density condition $`(\star_3)`$ `[OPEN]`.
  - **Applegate & Lagarias (1995a/b, 2003) & Krasikov–Lagarias (2003):** Pruned inverse trees and difference inequalities mod $3^k$ yield $\pi_1(x) \gg x^{0.84}$ `[PROVEN]`, stalling below exponent `1` under finite-depth NLP truncation.
  - **Laarhoven–de Weger (2013, `arXiv:1209.3495`) & Andrei–Kudlek–Niculescu (2000):** `2`-adic De Bruijn graph isomorphisms and sparse chain subtrees leave `3`-adic dead-leaf pruning vs. global tree surjectivity `[OPEN]`.
  - **Local Repository (`H003` & `collatz_lab.tree`):** [inverse.py](../../src/collatz_lab/tree/inverse.py) defines `is_dead_leaf` (`3 | y`), `(4y - 1) // 3`, `(2y - 1) // 3`, and the spine generator `m -> 4m + 1`; [H003](../H003_joint_modular_sieve/SCALING_RESULTS.md) already quantified static dead-leaf survival `pre(r)` mod $3^r$ through `r = 20` (`53.227301%`). `H010` does **not** repeat `pre(r)` survival counts.

- **`[NEW IN H010]` (Distinct Contributions):**
  1. **Spine-Folded Cyclic Transfer & `r`-Step Nilpotency:** Collapsing the spine $\sigma(x) = 4x + 1$ reduces the $3^r \times 3^r$ Syracuse transfer equation to a closed 1-step cyclic recurrence solved in $O(3^{r-1})$ time and `1/3` memory, and proves $T_r$ reaches $\pi_r$ **identically in $r$ steps** for every initial law.
  2. **Exact $L^2$ Energy Growth Identity & Threshold $p_c$:** Proves an exact cross-term formula for $`L_r - L_{r-1} > 0`$ (`Delta L_2 = 10/21`), proves exponential $L^p$ blowup above $`p_c = \log 3 / \log(3/2) \approx 2.709511`$ via the fixed point $`3^r - 1`$, and tests linear-order $L^2$ drift vs. $L \log L$ KL decay up to $r = 18$.
  3. **Mod-`9` Dead-Shadow Anti-Correlation:** Proves that both depth-`1` dead-leaf classes ($`y \equiv 5, 7 \pmod 9`$) protect consecutive spine children from simultaneous depth-`2` dead shadows, and tests whether $`\min_{3 \nmid y} 3^r \pi_r(y)`$ decays sub-exponentially.
  4. **Deterministic Inverse Subtrees at the Nilpotent Horizon $k = r$:** Evaluates unabsorbed odd integers in $[X, 3X)$ at $k = r$ (where Markov mixing error is identically `0`) up to $X = 2^{32}$ to isolate pure `2`-adic truncation and absorption effects.

---

## 2. Exact Mathematical Definitions

1. **Syracuse Map & Inverse Spine Generators (`r >= 1`):**
   - Odd-to-odd Syracuse map on positive odd integers ([maps.py](../../src/collatz_lab/core/maps.py)):

```math
S(m) = \frac{3m + 1}{2^{v_2(3m + 1)}}.
```

   - Inverse spine odometer $\sigma(x) = 4x + 1$. For any $y \in \mathbb{Z}$, the first odd inverse branch $c_0(y)$ and initial valuation $v_0(y)$ are defined for $3 \nmid y$ by

```math
c_0(y) =
\begin{cases}
(4y - 1)/3, & y \equiv 1 \pmod 3 \quad (v_0(y) = 2), \\
(2y - 1)/3, & y \equiv 2 \pmod 3 \quad (v_0(y) = 1),
\end{cases}
```

while $3 \mid y$ is a dead leaf (no odd preimage). The `j`-th spine child ($j \ge 0$) is $`c_j(y) = \sigma^j(c_0(y)) = (2^{v_0(y) + 2j} y - 1)/3`$.

2. **Cleared-Denominator Kernel $K_r$ & Stationary Measure $\pi_r$:**
   - Base case $r = 0$: on $\mathbb{Z}/1\mathbb{Z}$, set $\pi_0(0) = 1$, $L_0 = 1$, and $`D_{\mathrm{KL}}(\pi_0 \parallel U_0) = 0`$.
   - For $r \ge 1$, let $P_r = 2 \cdot 3^{r-1}$ and $`D_r = 2^{P_r} - 1 = 4^{3^{r-1}} - 1`$. Since $`\mathrm{ord}_{3^r}(2) = 2 \cdot 3^{r-1} = P_r`$, for every $m \in \mathbb{Z}/3^r\mathbb{Z}$ and every $y \in (\mathbb{Z}/3^r\mathbb{Z})^{\times}$ there exists a unique exponent $`v(m, y) \in \{1, \dots, P_r\}`$ satisfying $2^{v(m, y)} y \equiv 3m + 1 \pmod{3^r}$.
   - Define the integer kernel $`K_r(m, y) := 2^{P_r - v(m, y)}`$ if $3 \nmid y$ and $K_r(m, y) := 0$ if $3 \mid y$. Each row sums exactly to $`\sum_{y \bmod 3^r} K_r(m, y) = \sum_{v=1}^{P_r} 2^{P_r - v} = D_r`$.
   - The Syracuse Markov kernel on $\mathbb{Z}/3^r\mathbb{Z}$ is $`T_r(m \to y) := K_r(m, y) / D_r = \sum_{v \ge 1,\, 2^v y \equiv 3m+1 \pmod{3^r}} 2^{-v}`$, with unique stationary distribution $\pi_r$.

3. **Densities, $L^p$ Energies & Base-`3` KL Divergence:**
   - Radon–Nikodym density $`f_r(y) := 3^r \pi_r(y)`$, quadratic energy $`L_r := \|f_r\|_{L^2}^2 = 3^r \sum_{y \bmod 3^r} \pi_r(y)^2`$, $L^p$ energy $`\|f_r\|_{L^p}^p := 3^{-r} \sum_{y \bmod 3^r} f_r(y)^p`$, and minimal unit-sector density $`m_r := \min_{3 \nmid y} 3^r \pi_r(y)`$ with effective exponent $`\alpha_{\mathrm{eff}}(r) := -r^{-1} \log_3 m_r`$.
   - Against the full uniform law $U_r = \mathrm{Unif}(\mathbb{Z}/3^r\mathbb{Z})$, define the base-`3` KL divergence in trits:

```math
D_{\mathrm{KL}}(\pi_r \parallel U_r) := r - H_3(\pi_r), \qquad H_3(\pi_r) := -\sum_{\pi_r(y) > 0} \pi_r(y) \log_3 \pi_r(y),
```

noting $`D_{\mathrm{KL}}(\pi_r \parallel U_r) \ge \log_3(3/2) \approx 0.36907`$ trits from dead-leaf support, and define the conditional KL divergence on units as $`D_{\mathrm{KL}}^{\times}(\pi_r) := D_{\mathrm{KL}}(\pi_r \parallel U_r) - \log_3(3/2)`$.

4. **Deterministic Unabsorbed Inverse-Subtree Distribution on `[X, 3X)`:**
   - For $X \ge 2$ and depth $k \ge 1$, let $`\Omega_k(X) := \{m \in [X, 3X) \text{ odd} : S^t(m) > 1\ \forall\, 0 \le t \le k\}`$ exclude `1 -> 1` self-loop absorption, with absorption fraction $`\alpha_{\mathrm{abs}}(X, k) := 1 - |\Omega_k(X)| / \#\{\text{odd } m \in [X, 3X)\}`$.
   - Define the unabsorbed empirical residue distribution and total variation / $\ell^1$ error:

```math
\hat{\pi}_{r, k}(X; b) := \frac{\#\{m \in \Omega_k(X) : S^k(m) \equiv b \pmod{3^r}\}}{|\Omega_k(X)|}, \qquad \Delta_1(r, k; X) := \sum_{b \bmod 3^r} \big|\hat{\pi}_{r, k}(X; b) - \pi_r(b)\big|.
```

---

## 3. Track 1 (`[PROVEN]` Algebraic & Structural Core — Lean 4 `Init`-Only Target)

### Theorem 1 (`[PROVEN]` — Spine Odometer, $O(3^{r-1})$ Cyclic Transfer & `r`-Step Nilpotency)
For every integer $r \ge 1$:
1. **Spine Odometer:** For all $k \ge 0$, $3\sigma^k(x) + 1 = 4^k(3x + 1)$, and $4^{3^{r-1}} \equiv 1 + 3^r \pmod{3^{r+1}}$ ($\forall r \ge 1$). Hence $\sigma$ acts on $\mathbb{Z}/3^r\mathbb{Z}$ as a single cycle of exact length $3^r$.
2. **Dead Leaves & Doubling Symmetry:** $\pi_r(3k) = 0$ for all $k$, and $`\pi_r(2y \bmod 3^r) = 2\pi_r(y)`$ for every $y \equiv 1 \pmod 3$.
3. **1-Step Spine-Shift Recurrence:** For every $y \in \mathbb{Z}/3^r\mathbb{Z}$ with $3 \nmid y$,

```math
\pi_r(y) = 2^{-v_0(y)} \pi_{r-1}\big(c_0(y) \bmod 3^{r-1}\big) + \frac{1}{4}\pi_r(4y \bmod 3^r).
```

4. **Closed-Form Folded Sum & $O(3^{r-1})$ Backward Solver:** Indexing the odd-parity coset by $`g_k := \pi_r(4^k \bmod 3^r)`$ for $0 \le k < N := 3^{r-1}$ and setting $`a_k := \frac{1}{4}\pi_{r-1}(c_0(4^k \bmod 3^r) \bmod 3^{r-1})`$, $`g_k = a_k + \frac{1}{4}g_{(k+1) \bmod N}`$ yields both the folded closed form and a strictly contracting backward cyclic solver in $O(3^{r-1})$ operations using `1/3` memory (`h_r[q] = pi_r(3q + 1)`):

```math
g_0 = \frac{1}{1 - 4^{-N}} \sum_{t=0}^{N-1} 4^{-t} a_t, \qquad g_k = a_k + \frac{1}{4} g_{(k+1) \bmod N} \quad (k = N - 1, \dots, 1).
```

5. **Projective Consistency:** For every $y \in \mathbb{Z}/3^{r-1}\mathbb{Z}$, $`\sum_{t=0}^2 \pi_r(y + t \cdot 3^{r-1}) = \pi_{r-1}(y)`$.
6. **`r`-Step Nilpotency:** Because $T_r(m \to y)$ depends on $m$ solely through $3m \bmod 3^r$ (i.e. $m \bmod 3^{r-1}$), every initial probability law $\mu_0$ on $\mathbb{Z}/3^r\mathbb{Z}$ satisfies $`\mu_0 T_r^k = \pi_r`$ identically for all $k \ge r$.

### Theorem 2 (`[PROVEN]` — Exact $L^2$ Energy Growth Identity & Exponential Minus-1 Singularity Above $p_c$)
1. **Exact $L^2$ Growth Identity ($\forall r \ge 1$):** Using $`g_k = \pi_r(4^k \bmod 3^r)`$ and $N = 3^{r-1}$,

```math
L_r - L_{r-1} = 2 \cdot 3^{r-1} \sum_{k=0}^{N-1} \pi_{r-1}\big(c_0(4^k \bmod 3^r) \bmod 3^{r-1}\big)\, g_{(k+1) \bmod N} > 0,
```

   with exact rational witnesses $L_0 = 1$, $L_1 = 5/3$, $L_2 = 15/7$, and $`L_2 - L_1 = 10/21`$ (`63 * pi_2 = [0, 8, 16, 0, 11, 4, 0, 2, 22]`).
2. **Exact Minus-1 Fixed-Point Singularity:** For $y_r := 3^r - 1 \equiv -1 \pmod{3^r}$, we have $`c_0(y_r) \equiv -1 \pmod{3^{r-1}}`$, yielding $`\pi_r(y_r) \ge \frac{4}{3} \cdot 2^{-r}`$ for all $r \ge 1$ (with strict inequality `>` for all $r \ge 2$ via positivity of $K_r$). Consequently, for every $p > p_c := \log 3 / \log(3/2) \approx 2.709511$,

```math
\|f_r\|_{L^p}^p \ge 3^{-r} f_r(y_r)^p \ge \left(\frac{4}{3}\right)^p \left(\frac{3^{p-1}}{2^p}\right)^r \xrightarrow{r \to \infty} \infty \quad \text{exponentially.}
```

### Theorem 3 (`[PROVEN]` — Mod-`9` Dead-Shadow Anti-Correlation at Depth `2`)
In $\mathbb{Z}/9\mathbb{Z}$, the two residue classes with depth-`1` dead leaves ($c_0(y) \equiv 0 \pmod 3$) are $y \equiv 5 \pmod 9$ and $y \equiv 7 \pmod 9$. For both classes, the consecutive spine children $`(c_1(y) \bmod 9, c_2(y) \bmod 9)`$ always lie in $`\{(1, 5), (4, 8), (7, 2)\}`$, and therefore never simultaneously land in the depth-`2` dead-shadow set $`\{5, 7\} \pmod 9`$.

### Lean 4 `Init`-Only Grounding (`formal/CollatzLab/H010SpineTransfer.lean`)
To avoid decoupling from $T_r$ and avoid infinite series in pure `Init`, Lean 4 formalizes the unscaled invariant vector $w_r : \mathrm{Fin}(3^r) \to \mathbb{N}$ satisfying $`D_r w_r(y) = \sum_m w_r(m) K_r(m, y)`$, with common-denominator marginal $`p_r(m') := \sum_{t=0}^2 w_r(m' + t \cdot 3^{r-1})`$. Both $w_r$ and $p_r$ share denominator $D_r$, deriving $`4 w_r(y) = p_r(c_0(y)) + w_r(4y \bmod 3^r)`$, the cleared-denominator `Nat` $L^2$ identity (`15 * sum g_k^2 = sum p_m^2 + 2 * sum p_{c0(4^k)} g_{k+1}`), Theorem 1 odometer laws, Theorem 2's lower bound on $3^r - 1$, Theorem 3 (`5, 7 mod 9`), and axiom-free `decide` witnesses for $r = 1, 2$.

---

## 4. Track 2 (`[OPEN]` Empirical Sub-Hypotheses & Strict Falsification Criteria)

### `H010-a`: Sub-Exponential Lower-Tail Protection ($r = 1..18$)
- **Conjecture (`[OPEN]`):** Protected by Theorem 3's spine anti-correlation, the minimum unit-sector density $`m_r = \min_{3 \nmid y} 3^r \pi_r(y)`$ decays **sub-exponentially** ($`\lim_{r \to \infty} \alpha_{\mathrm{eff}}(r) = 0`$) across $r = 1..18$.
- **Support Criteria:**
  1. $`\alpha_{\mathrm{eff}}(r) = -r^{-1} \log_3 m_r`$ decreases strictly/monotonically for all $r \in [2, 18]$ and reaches $`\alpha_{\mathrm{eff}}(18) < 0.17`$.
  2. Comparing power-law Model P ($\log m_r = a - \beta \log r$) vs. exponential Model E ($\log m_r = a' - \alpha r \log 3$) in log-space over $r = 4..18$ yields $`\mathrm{RMSE}_E / \mathrm{RMSE}_P \ge 1.5`$.
  3. Sliding-window exponential decay rate $`\bar{s}(a, b) := -\frac{\log_3 m_b - \log_3 m_a}{b - a}`$ decelerates cleanly: $\bar{s}(12, 18) < 0.70 \cdot \bar{s}(6, 11)$.
- **Refutation Criteria:** $`\alpha_{\mathrm{eff}}(r)`$ plateaus or increases on any step in $r \in [12, 18]$, OR $`\mathrm{RMSE}_E / \mathrm{RMSE}_P < 1.2`$, OR $\bar{s}(12, 18) / \bar{s}(6, 11) \ge 0.85$.

### `H010-b`: Critical $L^2$ Linear-Order Drift & $L \log L$ KL Regularity Below $p_c$ ($r = 1..18$)
- **Conjecture (`[OPEN]`):** Although $p = 2 < p_c$, the positive cross-term of Theorem 2 drives linear-order divergence $L_r \sim c r$ (so $`\pi_\infty \notin L^2(\mathbb{Z}_3)`$ holds), with decaying concavity $`\Delta^2 L_r \to 0`$, while $`r \cdot \Delta D_{\mathrm{KL}}(r)`$ shrinks toward `0` (consistent with finite $`D_{\mathrm{KL}}`$ / $L \log L$ absolute continuity on $`\mathbb{Z}_3`$).
- **Support Criteria:**
  1. $`\Delta L_r = L_r - L_{r-1} \in [0.45, 0.55]`$ for all $r \in [6, 18]$, with shrinking second differences $`\Delta^2 L_{18} < \Delta^2 L_{12}`$ and $`|\Delta^2 L_{18}| < 5 \times 10^{-4}`$.
  2. $`r \cdot \Delta D_{\mathrm{KL}}(r) := r (D_{\mathrm{KL}}(\pi_r \parallel U_r) - D_{\mathrm{KL}}(\pi_{r-1} \parallel U_{r-1}))`$ decays monotonically over $r = 4..18$ to $< 0.15$ at $r = 18$.
- **Refutation Criteria:** $`\Delta L_{18} > 0.55`$ or $`\Delta^2 L_{18} \ge \Delta^2 L_{12}`$ (super-linear $L^2$ acceleration), OR $`r \cdot \Delta D_{\mathrm{KL}}(18) \ge 0.20`$ / $`\Delta D_{\mathrm{KL}}(18) \ge 0.02`$ (Cantor-singular regime $`\pi_\infty \perp U`$).

### `H010-c`: Deterministic Inverse-Subtree Convergence at the Nilpotent Horizon $k = r$ ($X \le 2^{32}$)
- **Conjecture (`[OPEN]`):** At the exact nilpotent horizon $k = r$ (where $T_r^r$ has zero Markov mixing error, Theorem 1(f)) plus control horizon $k = r + 2$, the unabsorbed empirical law $`\hat{\pi}_{r, k}(X)`$ on $[X, 3X)$ for $`r \in \{4, 6, 8, 10\}`$ and $`X \in \{2^{18}, 2^{22}, 2^{26}, 2^{30}, 2^{32}\}`$ converges cleanly to $\pi_r$ including its `-1` spike and $L^2$ energy.
- **Support Criteria:** At $X = 2^{32}$, $\Delta_1(6, 6; 2^{32}) < 10^{-3}$, $\Delta_1(8, 8; 2^{32}) < 5 \times 10^{-3}$, absorption $`\alpha_{\mathrm{abs}}(2^{32}, 10) < 10^{-4}`$, and both the `-1` spike ratio $`\hat{\pi}_{r, r}(2^{32}; -1)/\pi_r(-1)`$ and $L^2$ ratio $`\hat{L}_{r, r}(2^{32})/L_r`$ lie in $[0.99, 1.01]$ for $r \le 8$.
- **Refutation Criteria:** $\Delta_1(6, 6; 2^{32}) \ge 10^{-2}$, OR $\Delta_1(8, 8; 2^{32}) \ge 5 \times 10^{-2}$, OR non-monotonic $\Delta_1$ plateau over $X = 2^{26} \to 2^{32}$, OR tail / $L^2$ ratios outside $[0.95, 1.05]$ for $r \le 6$.

---

## 5. Five-Criteria Situational Control & Exit / Pivot Gate

| Control Criterion | H010 Assessment |
| :--- | :--- |
| **1. Falsifiability** | Calibrated non-circular thresholds for `H010-a`, `H010-b`, and `H010-c` grounded in $r=1..16$ and $X \le 2^{22}$ baselines. |
| **2. Real Novelty** | Orthogonal to `H003` (`pre(r)`) and `H005–H009` ($2^k-3^m$); introduces spine-folded $O(3^{r-1})$ transfer, `r`-nilpotency, $\Delta L_r$, $p_c$, and mod-`9` anti-correlation. |
| **3. Lean 4 `Init`-Only** | Finite integer kernel $K_r$ (`D_r = 4^(3^(r-1)) - 1`) + common marginal `p(m')` avoids infinite sums and `D_r / D_{r-1}` mismatches. |
| **4. Rust Scalability** | Compact `h_r` storage uses `1.283 GiB` (`1.377 GB`) peak at $r = 18$ (`32.1%` of `4 GiB` cap), backward contracting sweep + Neumaier–Kahan sum, $\le 8$ threads, `< 120 s` total. |
| **5. Exit / Pivot Gate** | Upon completing `H010` (or if deeper dead-shadow cascades / KL singularity trigger refutation), pivot cleanly to queued **`H011`** (inverse-word MitM $D_w \equiv 2^V \pmod{3^s}$ & `2`-adic De Bruijn coupling). |

---

## 6. Pre-`[GATE PI]` Adversarial Critic Audit Summary

`adversarial-critic` (`Model: "pro"`) returned `5 BLOCKER`, `3 MAJOR`, and `1 MINOR` findings on the initial Stage 1 draft; all `9/9` were resolved prior to PI approval:
1. `BLOCKER` (`H010-c` $O(X^{-1/2})$ & $k \ge r+4$): Replaced with exact `r`-step nilpotency (Theorem 1(f)) and horizon $k = r$ (plus $k = r+2$ control) up to $X = 2^{32}$.
2. `BLOCKER` (`H010-a` self-refuting thresholds): Recalibrated $`\alpha_{\mathrm{eff}}(18) < 0.17`$, $`\mathrm{RMSE}_E / \mathrm{RMSE}_P \ge 1.5`$, and sliding-window deceleration $\bar{s}(12,18) < 0.70\cdot \bar{s}(6,11)$.
3. `BLOCKER` (`r=18` RAM `> 4 GiB` & `Fraction` timeout): Reduced memory `3x` via `h_r` (`1.283 GiB` / `1.377 GB` peak at $r = 18$); capped `Fraction` parity at $r \le 6$ plus `Decimal(prec=50)` at $r = 7..10$.
4. `BLOCKER` (Novelty separation): Added explicit `[LITERATURE]`/`[REPO]` vs. `[NEW IN H010]` section in Section 1.
5. `BLOCKER` (Lean 4 `Nat` scaling & $T_r$ grounding): Grounded directly in finite $K_r$ with common denominator $D_r$ and unscaled marginal $p_r(m')$.
6. `MAJOR` (`r=0,1` base cases & `-1` strict `>`): Added explicit $r = 0$ base case, $r \ge 1$ / $r \ge 2$ quantifiers, and $y_r = 3^r - 1$ strict inequality proof for $r \ge 2$.
7. `MAJOR` (Thm 2 title & `H010-b` KL thresholds): Renamed Theorem 2 accurately and added $U_r$, trits, $\Delta^2 L_r$ concavity, and $`r \cdot \Delta D_{\mathrm{KL}}(r)`$ criteria.
8. `MAJOR` (Sweep direction & `f64` summation): Mandated strictly contracting backward sweep + Neumaier–Kahan / blocked summation + direct $\Delta L_r$ cross-term evaluation.
9. `MINOR` (Thm 3 `5 mod 9`, MathJax Rule 6, `[X, 3X)`): Added $y \equiv 5 \pmod 9$, half-open `[X, 3X)`, and MathJax compliance.
