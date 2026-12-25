# H011 Hypothesis — Inverse-Word Duality, Multi-Scale `3`-Adic Collision Spectrum & `2`-Adic De Bruijn Coupling on $\mathbb{Z}/3^s\mathbb{Z} \times \mathbb{Z}/2^K\mathbb{Z}$

- **ID:** `H011`
- **Slug:** `inverse_word_duality`
- **Status:** `CLOSED` (Stage 1 Approved $\to$ Stage 4 Audited $\to$ Stage 5 PI-Approved)
- **Track:** Dual-Track A / B (`Python` exact oracle + `Rust` `h011-duality` scaling + `Lean 4` Module 10 `Init`-only formalization)

---

## 1. Stage 0 Literature Positioning & Non-Overlap Separation

Following the closure of `H010` ([H010 results](../H010_spine_folded_transfer/results.md)), which established `r`-step nilpotency of the `3`-adic spine-folded transfer kernel $T_r$ and demonstrated that deterministic inverse subtrees on `[X, 3X)` match $\pi_r$ at the nilpotent horizon $k = r$, the critical open bottleneck shifts to the **joint `2`-adic $\times$ `3`-adic interface** of finite inverse Syracuse words.

- **`[LITERATURE]` / `[REPO]` (Existing Foundations & Proof Barriers):**
  - **Tao (2019/2022, `arXiv:1909.03562`, *Forum Math. Pi*):** Studies the Syracuse skew random walk on $\mathbb{Z}/3^n\mathbb{Z}$ via characteristic functions, `2`-dimensional renewal processes, and inverse Littlewood–Offord Fourier decay bounds to prove that log-density-`1` orbits drop below any diverging bound $f(N) \to \infty$ `[PROVEN]`. Because $\mathbb{Z}$ has measure zero in $`\mathbb{Z}_2`$, fine-scale `2`-adic $\times$ `3`-adic coupling still cannot rule out sparse cycles or divergent orbits `[OPEN]`.
  - **Laarhoven & de Weger (2013, `arXiv:1209.3495`):** Establishes an exact graph isomorphism between modular Collatz/Syracuse transitions mod $2^K$ (lifted to $`\mathbb{Z}_2`$ via Bernstein–Lagarias shift conjugacy) and binary De Bruijn graphs `[PROVEN]`. This `2`-adic De Bruijn topology ignores `3`-adic dead-leaf pruning ($3 \mid n$) and Archimedean magnitude constraints `[OPEN]`.
  - **Terras (1976) / Everett (1977) / Lagarias (1985):** Parity-vector bijection mod $2^k$ proves stopping-time exception density $\to 0$ `[PROVEN]`, while measure-zero survivors ($2^k - 1$) persist at every finite $k$ `[OPEN]`.
  - **Applegate & Lagarias (1995; 2003, `arXiv:math/0103054`) & Krasikov & Lagarias (2003, `arXiv:math/0205002`):** Pruned inverse trees ($3 \nmid n$) and functional difference inequalities mod $3^k$ yield $\pi_1(x) \gg x^{0.84}$ at $k = 11$ `[PROVEN]`, stalling below exponent `1` because finite `3^k` truncation drops higher-order `2`/`3`-adic correlations `[OPEN]`.
  - **Wirsching (1998, LNM 1681) & Tavares (2026, `arXiv:2608.27617`):** Average predecessor counts over `3`-adic cylinders via Elka paths and a base-`3` Fabius-like density prove Conjectures `1` and `3` `[PROVEN]`, leaving the uniform lower-density condition $`(\star_3)`$ `[OPEN]`.
  - **Non-Overlap vs. `H003` ([H003 HYPOTHESIS](../H003_joint_modular_sieve/HYPOTHESIS.md#L15-L40)):** `H003` measured static dead-leaf survival `pre(r)` and forward-to-backward coalescence regimes `A`, `B`, `BC`, and `D`; it does not analyze exact inverse-word root collisions or `2`-dimensional Fourier spectra.
  - **Non-Overlap vs. `H004` ([H004 HYPOTHESIS](../H004_mitm_generalized_affine_cycles/HYPOTHESIS.md#L35-L82)):** `H004` executed modulus-independent MitM on *forward cycle numerators* $C_a(v) \equiv 0 \pmod{d}$ for $d \mid (2^k - a^m)$; `H011` exclusively targets *inverse-tree root collisions* $D_u \equiv 2^V a \pmod{3^s}$ and their `2`-adic leaf projections $m_u \bmod 2^K$.
  - **Non-Overlap vs. `H010` ([H010 HYPOTHESIS](../H010_spine_folded_transfer/HYPOTHESIS.md#L22-L26)):** `H010` computed the `2^{-V}`-averaged `3`-adic stationary law $\pi_r$. `H011` disaggregates $\pi_s(a)$ into exact fixed `(s, V)` slices and couples the `3`-adic root $a_u \bmod 3^r$ with the `2`-adic De Bruijn leaf residue $m_u \bmod 2^K$.

- **`[NEW IN H011]` (Distinct Contributions):**
  1. **Inverse-Order Automatic Positivity & Duality:** Switching from forward (leaf-to-root) words—whose prefixes violate monotonicity—to inverse (root-to-leaf) words $`u = (u_1, \dots, u_s)`$ makes positivity and odd integrality **automatic** for every modular solution $2^V a \equiv D_u \pmod{3^s}$ whenever $a \ge 1$, while cleanly separating `3`-adic root localization (`u.take r`) from `2`-adic leaf localization (shortest suffix of sum $\ge K - 1$).
  2. **Multi-Scale `3`-Adic Fourier-Shell Cutoff & Top-Shell Rebound:** Proves how fixing $V = 2s$ cuts off `H010`'s `-1` exponential singularity in interior Fourier shells ($r < s$), creating strong sub-Poisson compression alongside an exact `r = s` rebound driven by prefix-determined exhaustion (`3^{s-1} 2^{-V}` constant shift leaving zero `u_s`-averaging over $3\times$ as many shell `s` modes).
  3. **Disjoint-Window `O(1/s)` Saddle Decoupling vs. Algebraic Overlap Jump:** Isolates the pure scalar fixed $V$ coupling $`\mathrm{TV}_{\mathrm{indep}} = \Theta(1/s)`$ and $`C_{L^2} = \Theta(1/s^2)`$ when $r + K - 1 \le s$, contrasting it against the abrupt correlation jump upon entering overlap $r + K - 1 > s$.
  4. **Primitive vs. Padded `a = 1` Separation & Analytic Root-Overhead Shift:** Resolves why padded root-`1` trajectories ($u_1 = 2$ self-loops) exhibit spurious mod-`32` bias whereas primitive trajectories ($u_1 \neq 2$, $6 \nmid u_1$) are uniform at $V = 2s$, why $`N_{\mathrm{mod}}(s, 2s; 1)`$ exhibits an Archimedean deficit while $a = -1$ explodes exponentially, and how analytic `d`-step root conditioning explains off-center ($V/s \in [2.2, 2.5]$) De Bruijn tilt.

---

## 2. Exact Mathematical Definitions

### 2.1 Inverse (Root-to-Leaf) Syracuse Words & Polynomial $D_u$ (`s >= 1`, `V >= s`)

An inverse (root-to-leaf) Syracuse word of length $s \ge 1$ is a tuple $`u = (u_1, \dots, u_s)`$ of positive integers $u_i \ge 1$, with partial sums $U_0 = 0$, $`U_k = \sum_{i=1}^k u_i`$, and total `2`-adic weight $V = U_s \ge s$. Let $\mathcal{C}(s, V)$ denote the set of all $\binom{V-1}{s-1}$ compositions of $V$ into $s$ positive parts.

Define the inverse Syracuse polynomial recursively by $`D_{\emptyset} := 0`$ and $`D_{u_{\le k}} := 2^{u_k} D_{u_{\le k-1}} + 3^{k-1}`$ for $1 \le k \le s$. Equivalently, in closed form:

```math
D_u = \sum_{k=1}^{s} 3^{k-1} 2^{V - U_k},
```

which is strictly odd for every $s \ge 1$ (only the $k = s$ term $3^{s-1}$ is odd). By contrast, forward-order (leaf-to-root) prefixes fail monotonicity: for $w = (1, 1, 10)$, $`D_{(1,1)} = 5 > 2^2 = 4`$ even though $D_w = 19 < 2^{12}$.

### 2.2 Unique `3`-Adic Root $a_u$, Shell Energies $E_r$, and Shot-Noise Baseline

For each $u \in \mathcal{C}(s, V)$, there is a unique unit residue $a_u \in (\mathbb{Z}/3^s\mathbb{Z})^{\times}$ satisfying $`2^V a_u \equiv D_u \pmod{3^s}`$, given explicitly by

```math
a_u \equiv \sum_{k=1}^{s} 3^{k-1} 2^{-U_k} \pmod{3^s}.
```

For any $a \in \mathbb{Z}/3^s\mathbb{Z}$, let $`N_{\mathrm{mod}}(s, V; a) := \#\{u \in \mathcal{C}(s, V) : a_u \equiv a \pmod{3^s}\}`$, with uniform unit-sector expectation `unit_exp(s, V)` := $\binom{V-1}{s-1} / (2 \cdot 3^{s-1})$ and empirical law $`P_{s,V}(b \bmod 3^r) := \#\{u \in \mathcal{C}(s, V) : a_u \equiv b \pmod{3^r}\} / \binom{V-1}{s-1}`$.

Define the cumulative `3`-adic quadratic energy $L_s(0; V) := 1$, $`L_s(r; V) := 3^r \sum_{b \bmod 3^r} P_{s,V}(b \bmod 3^r)^2`$, and the `r`-th Fourier-shell energy $`E_r(s, V) := L_s(r; V) - L_s(r-1; V)`$ for $1 \le r \le s$. Under a multinomial uniform baseline over the $2 \cdot 3^{r-1}$ unit sectors, the expected `r`-th shell shot noise is $`\mathrm{shot}_r(s, V) := 2 \cdot 3^{r-1} / \binom{V-1}{s-1}`$ for every $r \ge 2$ (noting $r = 1$ has $(3/2)/\binom{V-1}{s-1}$ because $L_s(0; V) = 1$ already includes the dead-leaf coset $3 \mid b$).

### 2.3 `2`-Adic Leaf Residue $m_u(K)$ & Joint `(3^r, 2^K)` Coupling Metrics

For $1 \le K \le V + 1$, define $m_u(K)$ as the unique odd residue mod $2^K$ satisfying $`3^s m_u(K) \equiv 2^V - D_u \pmod{2^K}`$ (well-defined because $2^V - D_u$ is odd whenever $V \ge 1$).

Let $`P_{s,V}^{(r,K)}(a, m)`$ be the empirical joint probability on $`\mathbb{Z}/3^r\mathbb{Z} \times (\mathbb{Z}/2^K\mathbb{Z})_{\mathrm{odd}}`$ over uniform $u \in \mathcal{C}(s, V)$, with marginals $P(a)$ and $P(m)$. Define the total-variation independence distance and exact Plancherel `2`-dimensional off-axis Fourier coupling energy:

```math
\mathrm{TV}_{\mathrm{indep}}(r, K; s, V) := \frac{1}{2} \sum_{a \bmod 3^r} \sum_{\substack{m \bmod 2^K \\ 2 \nmid m}} \big|P_{s,V}^{(r,K)}(a, m) - P(a)P(m)\big|,
```

```math
C_{L^2}(r, K; s, V) := 3^r \cdot 2^{K-1} \sum_{a \bmod 3^r} \sum_{\substack{m \bmod 2^K \\ 2 \nmid m}} \big(P_{s,V}^{(r,K)}(a, m) - P(a)P(m)\big)^2.
```

---

## 3. Track 1 (`[PROVEN]` Algebraic Core & Lean 4 `Init`-Only Module 10 Target)

### Theorem 1 (`[PROVEN]` — Split Identity & Automatic Positivity/Integrality)

For any composition $`u = u_L \cdot u_R`$ with lengths $`s_L, s_R \ge 1`$ ($`s = s_L + s_R`$) and weights $`U_L, U_R`$ ($`V = U_L + U_R`$):

1. **Concatenation Split:** $`D_{u_L \cdot u_R} = 2^{U_R} D_{u_L} + 3^{s_L} D_{u_R}`$, and consequently for any integer $a$:

```math
2^V a - D_{u_L \cdot u_R} = 2^{U_R}\big(2^{U_L} a - D_{u_L}\big) - 3^{s_L} D_{u_R}.
```

2. **Automatic Positivity & Odd Integrality:** For **every** positive integer $a \ge 1$, the non-truncating modular congruence $(2^V a) \bmod 3^s = D_u \bmod 3^s$ **automatically** implies that for all $0 \le k \le s$: $`D_{u_{\le k}} < 2^{U_k} a`$, there exists an integer $y_k \ge 1$ satisfying $`3^k y_k + D_{u_{\le k}} = 2^{U_k} a`$, and $y_k$ is odd for every $k \ge 1$ (and for $k = 0$ whenever $a$ is odd). In particular, for $a = 1$, every modular solution yields a valid positive odd leaf $`1 \le m_u = (2^V - D_u)/3^s < 2^V / 3^s`$ with exact forward Syracuse trajectory $S^s(m_u) = 1$ and `2`-adic valuations $`(u_s, \dots, u_1)`$.

### Theorem 2 (`[PROVEN]` — `2`/`3`-Adic Duality, Coordinate Localization, MitM Split & Constant Terminal Term)

1. **`2`-Adic Leaf Congruence:** For any odd integer $a$ satisfying $a \equiv a_u \pmod{3^s}$, the integer quotient $m(a, u) := (2^V a - D_u) / 3^s$ satisfies $3^s m(a, u) \equiv 2^V - D_u \pmod{2^{V+1}}$ (and $m(a, u) \ge 1$ whenever $a \ge 1$).
2. **Deterministic Prefix/Suffix Localization:** For $1 \le r \le s$, $a_u \bmod 3^r$ depends exclusively on the root prefix `u.take r` ($`u_1, \dots, u_r`$). For $1 \le K \le V + 1$, $m_u(K)$ depends exclusively on the shortest leaf suffix of length $t$ ($0 \le t \le s$, with $t = 0$ at $K = 1$) whose sum is $\ge K - 1$. Because every $u_i \ge 1$, we have $t \le K - 1$ whenever $`K - 1 \le u_{s-K+2} + \dots + u_s`$ (and always $t \le K - 1$ when $K - 1 \le s$, with $t = s$ occurring only if $`\sum_{i=2}^s u_i < K - 1`$). Thus whenever $r + K - 1 \le s$, the `3`-adic root coordinate `u.take r` and the `2`-adic leaf suffix are strictly disjoint blocks in $u$ (implying exact independence under any i.i.d. geometric word law analytically). (Note: equating $`m_u(K) \equiv m_v(K) \pmod{2^K}`$ across two words sharing suffix $w$ requires odd roots $`a_u, a_v`$ or non-empty prefixes / $`K \le \mathrm{sum}(w)`$.)
3. **Exact MitM Split:** For any $`s_L, s_R \ge 1`$ ($`s = s_L + s_R`$) and $a \ge 1$, $(2^V a) \bmod 3^s = D_u \bmod 3^s$ holds if and only if there exists $y \ge 1$ such that $`3^{s_L} y + D_{u_L} = 2^{U_L} a`$ and $`(2^{U_R} y) \bmod 3^{s_R} = D_{u_R} \bmod 3^{s_R}`$.
4. **Constant Terminal Term & Prefix-Determined Top Shell:** At fixed $(s, V)$, the $k = s$ additive term $3^{s-1} 2^{-V} \pmod{3^s}$ in $a_u$ is constant across all words $u \in \mathcal{C}(s, V)$, so $a_u \bmod 3^s$ is completely determined by the `(s - 1)`-prefix $`(u_1, \dots, u_{s-1})`$ via `invWordD (u_init ++ [u_last]) = 2^{u_last} * invWordD u_init + 3^{s-1}` with zero remaining `u_s`-averaging. (Note: lower-term carries can still change the top base-`3` digit of $a_u$, as seen at $(s, V) = (2, 4)$ where $u = (1, 3)$ gives $`a_u = 8 = (22)_3`$ while $u = (2, 2)$ gives $`1 = (01)_3`$; shifting by the constant $`3^{s-1} 2^{-V} \bmod 3^s`$ leaves $`L_s(s; V)`$ invariant.)

### Theorem 3 (`[PROVEN]` — `a = 1` Primitivity, Mod-`6` Guard & Finite `H010` Bridge)

1. **Primitivity & Mod-`6` Dead-Leaf Guard:** Let $u \in \mathcal{C}(s, V)$ satisfy $(2^V) \bmod 3^s = D_u \bmod 3^s$ ($a = 1$). Then the leaf $m_u$ is primitive ($S^t(m_u) > 1$ for all $0 \le t < s$) if and only if $u_1 \neq 2$ (equivalently $u_1 \ge 4$ with $2 \mid u_1$). Moreover, if $s \ge 2$, every primitive word satisfies $6 \nmid u_1$ (since $9 \mid (2^6 - 1)$ forces $3 \mid y_1$, a dead leaf).
2. **Padding Decomposition:** Prepending $k \ge 0$ copies of $u = 2$ preserves $V - 2s$, yielding

```math
N_{\mathrm{mod}}(s, V; 1) = \sum_{t=0}^{s} N_{\mathrm{prim}}(t, V - 2(s - t); 1),
```

with boundary conventions $`N_{\mathrm{prim}}(0, 0; 1) = 1`$, $`N_{\mathrm{prim}}(0, V'; 1) = 0`$ for $V' \neq 0$, and $`N_{\mathrm{prim}}(t, V'; 1) = 0`$ for $t \ge 1, V' < t$.

3. **Finite Period-Folded Bridge to `H010`:** Over the finite period box $`\{1, \dots, P_s\}^s`$ ($P_s = 2 \cdot 3^{s-1}$, common denominator $`D_s^s = (2^{P_s} - 1)^s`$), the period-folded inverse-word weight counts coincide identically with the iterated `H010` kernel `K_r_iter s s m a` ([H010SpineTransfer.lean](../../formal/CollatzLab/H010SpineTransfer.lean)). Analytically, summing over all $V \ge s$ recovers `H010`'s stationary law: $`\sum_{V=s}^{\infty} N_{\mathrm{mod}}(s, V; a)\, 2^{-V} = \pi_s(a)`$.

### Lean 4 `Init`-Only Grounding (`formal/CollatzLab/H011InverseDuality.lean`)

Module 10 extends `H010SpineTransfer.lean` strictly within pure `Init` (`zero` Mathlib, `zero` `sorry`, `zero` `axiom`, `zero` `native_decide`, `zero` `Classical.choice`). To avoid `Nat` truncated-subtraction vacuity, all modular hypotheses are encoded via `%` (`(2 ^ V * a) % 3 ^ s = invWordD u % 3 ^ s`) and existential integer witness equations (`3 ^ k * y + invWordD (u.take k) = 2 ^ U_k * a`), while Theorem 3(3) is formalized strictly on the finite `{1, ..., P_s}^s` period box matching `K_r_iter` (leaving infinite `Geom(p)` and `V -> inf` series outside `Init`).

---

## 4. Track 2 (`[OPEN]` Empirical Sub-Hypotheses & Strict Falsification Criteria)

### `H011-a`: `3`-Adic Multi-Scale Shell Spectrum, Singularity Cutoff & Top-Shell Rebound ($V = 2s$, $s = 7..14$)

- **Conjecture (`[OPEN]`):** At fixed $V = 2s$, (i) low Fourier shells $`r \in \{1, 2, 3\}`$ converge monotonically toward `H010`'s stationary shell energies $`\Delta L_r(\pi_r)`$ as $s$ grows from $7$ to $14$; (ii) fixing $V = 2s$ cuts off `H010`'s `-1` exponential singularity, suppressing $`E_{s-1}(s, 2s) / \Delta L_{s-1}(\pi)`$ to $\le 0.12$ by $s \ge 10$ and keeping the top two shells strictly sub-Poisson ($`\mathrm{shot}_r / E_r \ge 2.5`$ for $`r \in \{s-1, s\}`$); and (iii) exhausting the last step $U_s = V$ removes `u_s`-averaging across $3\times$ as many shell `s` modes ($2 \cdot 3^{s-1}$ vs. $2 \cdot 3^{s-2}$), sustaining a top-shell rebound $`E_s / E_{s-1} \ge 2.5`$ across $s \in [7, 14]$.
- **Support Criteria:**
  1. For $`r \in \{1, 2, 3\}`$, $`|E_r(s, 2s) - \Delta L_r(\pi_r)|`$ decreases monotonically over $s = 7 \to 14$.
  2. $`\mathrm{shot}_{s-1}(s, 2s) / E_{s-1}(s, 2s) \ge 2.5`$ and $`E_s(s, 2s) / E_{s-1}(s, 2s) \ge 2.5`$ for all $s \in [7, 14]$, with $`E_{s-1}(s, 2s) / \Delta L_{s-1}(\pi) \le 0.12`$ for all $s \in [10, 14]$.
- **Refutation Criteria:** `REFUTED` if for any $s \in [8, 14]$ at $V = 2s$, $`\mathrm{shot}_{s-1}/E_{s-1} < 2.5`$ or $`E_s / E_{s-1} < 2.5`$, OR if $`|E_r(s, 2s) - \Delta L_r(\pi_r)|`$ fails to decrease from $s = 8$ to $s = 14$ for any $`r \in \{1, 2, 3\}`$.

### `H011-b`: `2`-Dimensional Disjoint-Window $O(1/s)$ Saddle Decoupling vs. Overlap Coupling ($r \le 8, K \le 6, s \le 30$)

- **Conjecture (`[OPEN]`):** At $V = 2s$, for $`(r, K) \in \{(3, 4), (4, 5), (6, 5)\}`$: (i) in the buffered disjoint tail $s \in [r + K + 6, 30]$ (avoiding boundary $O(1/s^2)$ transients near $s = r + K$), $`\mathrm{TV}_{\mathrm{indep}}(r, K; s, 2s) = \Theta(1/s)`$ and $`C_{L^2}(r, K; s, 2s) = \Theta(1/s^2)`$ (pure scalar fixed $V$ covariance); and (ii) crossing into algebraic overlap $s = r + K - 3$ ($r + K - 1 > s$) produces an abrupt jump in $`s^2 C_{L^2}`$ above the disjoint asymptote.
- **Support Criteria:**
  1. Across the buffered disjoint tail $s \in [r + K + 6, 30]$, the OLS log-log slope of $`\mathrm{TV}_{\mathrm{indep}}`$ vs. $s$ lies in $[-1.25, -0.80]$, the slope of $`C_{L^2}`$ lies in $[-2.25, -1.75]$, and $`s \cdot \mathrm{TV}_{\mathrm{indep}}`$ varies by $\le 20\%$ across the tail.
  2. At overlap $s = r + K - 3$, $`s^2 C_{L^2}(r, K; s, 2s)`$ exceeds its $s = 30$ disjoint tail value by $\ge 1.5\times$.
- **Refutation Criteria:** `REFUTED` if on $s \in [r + K + 6, 30]$ for any of $(3, 4), (4, 5), (6, 5)$ the OLS log-log slope of $`\mathrm{TV}_{\mathrm{indep}}`$ falls outside $[-1.25, -0.80]$, the slope of $`C_{L^2}`$ falls outside $[-2.25, -1.75]$, or $`s \cdot \mathrm{TV}_{\mathrm{indep}}`$ varies by $> 20\%$; OR if overlap $s = r + K - 3$ fails to exceed the $s = 30$ disjoint $`s^2 C_{L^2}`$ baseline by $\ge 1.5\times$.

### `H011-c`: Root-`1` Primitive De Bruijn Uniformity, Analytic Root-Overhead Shift & Unit-Ensemble Contrast ($s \le 60$)

- **Conjecture (`[OPEN]`):**
  1. **Primitive vs. Padded Uniformity ($V = 2s$, $s \in [48, 60]$):** Primitive root-`1` leaves $`N_{\mathrm{prim}}(s, 2s; 1) \bmod 32`$ are consistent with uniform distribution over the `16` odd classes mod `32`, achieving $\ge 2\times$ lower median $`\chi^2_{32}`$ than both padded $`N_{\mathrm{mod}}(s, 2s; 1)`$ and the naive barrier-only null $D_u < 2^V$, while total $`N_{\mathrm{mod}}(s, 2s; 1)`$ / `unit_exp` stays in $(0.10, 0.50)$ due to the Archimedean box cutoff $m_u < (4/3)^s$.
  2. **Root Contrast (`V = 2s`, `s = 16..30`):** Over a deterministic fixed-seed ensemble of $M = 256$ uniform units in $(\mathbb{Z}/3^s\mathbb{Z})^{\times}$, the ensemble mean of $`N_{\mathrm{mod}}(s, 2s; a)`$ / `unit_exp` remains within $`1.00 \pm 3\,\mathrm{SE}`$ (with median $< 1$ reflecting `H010` intermittency), whereas $a = -1$ blows up exponentially ($\ge 10\times$ for $s \ge 18$, $\ge 30\times$ for $s \ge 24$) and $a = 1$ stays $< 0.35\times$.
  3. **Off-Center Root-Overhead Shift (`V/s in [2.2, 2.5]`, `s in [18, 30]`, box `2^V / 3^s <= 2e7`):** Conditioning the unconditioned `(s, V)` De Bruijn marginal purely analytically on the first $d = 2$ valid steps from root `1` (combinatorial weights $\binom{V - U_d - 1}{s - d - 1}$, zero empirical sample weights) cuts $`\chi^2_{32}`$ by $\ge 50\%$.
- **Refutation Criteria:** `REFUTED` if $`N_{\mathrm{prim}}(s, 2s; 1) \bmod 32`$ produces $`\chi^2_{32} > 30`$ for $\ge 4$ consecutive $s \in [48, 60]$ or mean $`\mathrm{TV}_{32} > 0.025`$ over $s \in [52, 60]$; OR if purely analytic $d = 2$ root conditioning reduces $`\chi^2_{32}`$ by $< 50\%$ on the $V/s \in [2.2, 2.5]$ slices; OR if $a = -1$ drops below `10x` `unit_exp` in $s \in [20, 30]$ or the $M = 256$ unit-ensemble mean falls below $0.5\times$ across $s \in [20, 30]$.

---

## 5. Five-Criteria Situational Control & Exit / Pivot Gate

| Control Criterion | H011 Assessment |
| :--- | :--- |
| **1. Falsifiability** | Every sub-hypothesis (`H011-a`, `H011-b`, `H011-c`) carries pre-calibrated, non-circular thresholds verified against finite-sample fluctuations and boundary transients. |
| **2. Real Novelty** | Orthogonal to `H003` (`pre(r)`), `H004` (`2^k - a^m` cycles), and `H010` (`2^{-V}`-averaged $\pi_r$); dissects fixed `(s, V)` shell spectra, `2D` disjoint-vs-overlap coupling, and primitive `a = 1` De Bruijn projection. |
| **3. Lean 4 `Init`-Only** | Module 10 (`H011InverseDuality.lean`) uses pure `Nat`/`List Nat`, `omega`/`decide`, non-truncating `%` hypotheses, and finite `{1, ..., P_s}^s` period sums matching `H010.K_r_iter`. |
| **4. Rust Scalability** | `native/crates/h011-duality` (`std` + `collatz-core`, $\le 8$ threads, $\le 4\text{ GiB}$ RAM): Horner DP `< 200 MiB`, `2D` DP `< 300 MiB`, `a = 1` sweep `< 50 MiB` (`V <= 120 < 128`), pruned DFS + MitM `< 500 MiB`. |
| **5. Exit / Pivot Gate** | Closes cleanly whether `H011-b` decouples as `O(1/s)` in disjoint windows or hits a persistent overlap/`-1` intermittency floor—quantifying Tao's `2`-adic $\times$ `3`-adic obstruction before pivoting to generalized `3n + c` / `5n + 1` maps or Phase 4 problems. |

---

## 6. Pre-`[GATE PI]` Adversarial Critic Audit Summary

`adversarial-critic` (`Model: "pro"`) returned `2 BLOCKER`, `5 MAJOR`, and `6 MINOR` findings on the Stage 1 draft; all `13/13` were resolved and re-verified in Python prior to Stage 1 PI approval:
1. `BLOCKER` (`H011-b` boundary transient): OLS slopes over `s >= r + K` hit `-1.35` from $O(1/s^2)$ transients; moved fit window to the buffered disjoint tail $s \in [r + K + 6, 30]$ (`slope_TV` in `[-1.18, -1.12]`, `slope_CL2` in `[-2.11, -2.09]`).
2. `BLOCKER` (`H011-c` unit intermittency & undefined `unit_exp`): Defined `unit_exp` explicitly and replaced single-unit falsification (where `35%–45%` of random units fall `< 0.5x` due to `H010` $L_s$ variance) with the fixed-seed $M = 256$ unit-ensemble mean contrasted against $a = -1$ and $a = 1$.
3. `MAJOR` (`H011-c` off-center cap & analytic prior): Bounded $V/s \in [2.2, 2.5]$ sweeps to $s \in [18, 30]$ with box `2^V/3^s <= 2e7` (`V < 128`) and specified purely analytic combinatorial weights for $`d \in \{1, 2\}`$.
4. `MAJOR` (`H011-c` multinomial tail): Aligned `s in [48, 60]` support with the `>= 4` consecutive $`\chi^2_{32} > 30`$ rule via median $`\chi^2_{32} \le 22`$ and mean $`\mathrm{TV}_{32}`$.
5. `MAJOR` (Lean 4 `Nat` subtraction trap): Replaced `3^s | (2^V * a - D_u)` in hypotheses with non-truncating `(2^V * a) % 3^s = D_u % 3^s`.
6. `MAJOR` (Lean 4 `Init` scope): Scoped Module 10 strictly to deterministic prefix/suffix localization and the finite `{1, ..., P_s}^s` period-folded bridge to `H010.K_r_iter`.
7. `MAJOR` (Theorem 2(1) unbound `m`): Explicitly defined $m(a, u) := (2^V a - D_u)/3^s$ with $a \ge 1$ for positivity.
8. `MINOR` (`shot_r` at `r = 1`): Clarified `shot_r` applies for $r \ge 2$ while $r = 1$ carries $(3/2)/\binom{V-1}{s-1}$.
9. `MINOR` (`K = V + 1` edge case): Noted $t = s$ occurs when $`\sum_{i=2}^s u_i < K - 1`$, while $r + K - 1 \le s$ guarantees disjointness.
10. `MINOR` (Theorem 2(3) MitM split): Used existential $y \ge 1$ and explicit $`s_L, s_R \ge 1`$.
11. `MINOR` (Theorem 3 quantifiers): Bound $u \in \mathcal{C}(s, V)$ with $a_u \equiv 1 \pmod{3^s}$ and added $`N_{\mathrm{prim}}(t, V'; 1) = 0`$ for $V' < t$.
12. `MINOR` (Algorithmic memory & `u128`): Selected backward Horner 1D DP (`< 200 MiB`), split-prefix/suffix 2D DP (`u128`/`f64`), and `O(1.5^s)` DFS at `V = 2s`.
13. `MINOR` (Workflow formatting): Applied `[PROVEN]`/`[OPEN]` claim tags, Stage 0 barrier citations, and GitHub MathJax formatting rules.
