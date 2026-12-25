# H012 Hypothesis — Comparative Generalized Affine Families (`3n + c`, `5n + 1`, `7n + 1`): `c`-Conjugacy No-Go, `q`-Phase Transition, Matched-Slope `2D` Decoupling & Cycle-Root Sign Dichotomy

- **ID:** `H012`
- **Slug:** `comparative_affine_dynamics`
- **Status:** `CLOSED` *(Stage 1 Approved -> Stage 4 Audited -> Stage 5 PI-Approved)*
- **Track:** Dual-Track A / B (`Python` exact oracle + `Rust` `h012-affine` scaling + `Lean 4` Module 11 `Init`-only formalization)

---

## 1. Stage 0 Literature Positioning & Non-Overlap Separation

Following the closure of `H010` ([H010 results](../H010_spine_folded_transfer/results.md)) and `H011` ([H011 results](../H011_inverse_word_duality/results.md)), all transfer-operator and inverse-word duality measurements in `collatz-lab` have been performed on a single data point: `(q, c) = (3, 1)`, a subcritical map with a single known positive trivial cycle at `a = 1`. A single map cannot separate properties caused by **negative drift / absence of non-trivial positive cycles** from **universal structural invariants** of affine dynamics on $`\mathbb{Z}/q^s\mathbb{Z} \times \mathbb{Z}/2^K\mathbb{Z}`$.

- **`[LITERATURE]` / `[REPO]` (Existing Foundations & Proof Barriers):**
  - **Crandall (1978, `https://doi.org/10.1090/s0025-5718-1978-0480321-3`):** Studies generalized `qx + 1` valuation chains and Baker-type cycle equations, exhibiting non-trivial cycles (e.g., `181n + 1`) and identifying the heuristic critical boundary `q = 4` `[PROVEN]`/`[HEURISTIC]`. Cannot rule out `3n + 1` cycles or bounded orbits in `5n + 1` / `7n + 1` `[OPEN]`.
  - **Lagarias (1985, `https://doi.org/10.1080/00029890.1985.11971528`) & Kontorovich–Lagarias (`arXiv:0910.1944`):** Develop `2`-adic conjugacy and stochastic random-walk models for `3x + 1` vs. `5x + 1`, showing stopping-time exception density tends to `0` for `3x + 1` `[PROVEN]` while heuristic drift $\log_2(q) - 2$ flips sign between `q = 3` (`< 0`) and `q >= 5` (`> 0`) `[HEURISTIC]`. Independent-step stochasticity misses deterministic `2`-adic $\times$ `q`-adic carry correlations `[OPEN]`.
  - **Belaga & Mignotte (1998, `https://doi.org/10.1080/10586458.1998.10504364`):** Embed `3n + 1` inside `3n + c` (`gcd(c, 6) = 1`), separating scale-primitive cycles (`gcd(n_0, c) = 1`) from trivial `c`-scaled copies and tabulating small primitive cycles `[PROVEN]`/`[EMPIRICAL]`. Global finitude of cycles for general `c` remains `[OPEN]`.
  - **Tao (2019/2022, `arXiv:1909.03562`, *Forum Math. Pi*) & Wirsching (1998, LNM 1681):** Establish Syracuse skew-kernel transport on $\mathbb{Z}/3^r\mathbb{Z}$ and `3`-adic cylinder predecessor averages (`[PROVEN]`). Tao's log-density-`1` descent fails when $\log_2(q) - 2 > 0$ (`q >= 5`) and does not control measure-zero sets such as individual cycles or divergent orbits `[OPEN]`.
  - **Conway (1972) & Kurtz–Simon (2007, `https://doi.org/10.1007/978-3-540-72504-6_49`):** Prove algorithmic undecidability of convergence for piecewise multi-branch affine maps (`p > 2`) `[PROVEN]`, leaving single-multiplier maps $`T_{q,c}`$ `[OPEN]`.
  - **Non-Overlap vs. `H004` ([H004 HYPOTHESIS](../H004_mitm_generalized_affine_cycles/HYPOTHESIS.md)):** `H004` performed modulus-independent Meet-in-the-Middle search on *forward cycle numerators* $C_a(v) \bmod d$ for $d \mid (2^k - a^m)$, without `q`-adic stationary measures or inverse-word duality. `H012` performs **zero** cycle search or MitM enumeration.
  - **Non-Overlap vs. `H010` ([H010 HYPOTHESIS](../H010_spine_folded_transfer/HYPOTHESIS.md)) & `H011` ([H011 HYPOTHESIS](../H011_inverse_word_duality/HYPOTHESIS.md)):** Both `H010` and `H011` were fixed at `(q, c) = (3, 1)`. `H012` generalizes both frameworks parametrically in `(q, c)` across three distinct dynamical regimes: subcritical without non-trivial positive cycles (`3n + 1`), subcritical with verified positive non-trivial cycles (`3n - 1`, `3n + 5`, `3n + 7`), and supercritical (`5n + 1`, `7n + 1`).

- **Verified Positive Odd Cycles Used as Anchors (`[PROVEN]` exact arithmetic):**

| Map | Scale-Primitive Cycles `(n_min, ...)` `(L, W)` | Trivial `c`-Scaled Controls (`gcd(a, c) > 1`) |
| :--- | :--- | :--- |
| `3n + 1` | `(1)` `(1, 2)` | none |
| `3n - 1` (neg. `3n + 1`) | `(1)` `(1, 1)`; `(5, 7)` `(2, 3)`; `(17, 25, 37, 55, 41, 61, 91)` `(7, 11)` | none |
| `3n + 5` | `(1)` `(1, 3)`; `(19, 31, 49)` `(3, 5)`; `(23, 37, 29)` `(3, 5)`; plus two `L = 17, W = 27` (`n_min in {187, 347}`) | `(5)` `(1, 2)` |
| `3n + 7` | `(5, 11)` `(2, 4)` | `(7)` `(1, 2)` |
| `5n + 1` | `(1, 3)` `(2, 5)`; `(13, 33, 83)` `(3, 7)`; `(17, 43, 27)` `(3, 7)` | none |
| `7n + 1` | `(1)` `(1, 3)` | none |

- **`[NEW IN H012]` (Distinct Contributions):**
  1. **`c`-Conjugacy No-Go & Single-Coset Spine Transfer:** Proves $`\phi_c(y) = cy \bmod q^r`$ conjugates $T_r^{(q, 1)}$ to $T_r^{(q, c)}$ identically (preserving every unconditioned `q`-adic and `2D` invariant), and uses doubling symmetry to collapse the transfer solver to a **single coset** of size $q^{r-1}$ (`1/q` memory).
  2. **Universal `q = 3` $L^2$ Criticality, Singularity $`m_{\ast}`$, Strict KL Floor & Mod $q^2$ Breakdown:** Derives the universal $L^2$ growth factor `q/3`, explicit `v = 1` singularity $`m_{\ast}(q, c) = c/(2 - q)`$ with $p_c(q) < 2 \iff q > 4$, strict per-step base $q$ KL lower bound $`\Delta D_{\mathrm{KL}, q}(r) > 1 - 2/\log_2 q > 0`$ (`q >= 5`), and unified mod $q^2$ dead-shadow breakdown witnesses (`q = 5, 7`).
  3. **Matched-Slope `2D` Decoupling Universality:** Introduces integer matched density slopes $\alpha_q = (q + 1)/2$ (`V = 2s, 3s, 4s` for `q = 3, 5, 7`) matching binomial sector growth to `~1.35^s`, testing whether `O(1/s)` / `O(1/s^2)` `2D` decoupling and top-shell rebound survive in supercritical maps.
  4. **Sharp `c <= q - 2` Positivity Boundary & Cycle Sign-Dichotomy:** Proves automatic positivity holds **if and only if** $c \le q - 2$ (correcting naive `c <= 1`), contrasts positive-cycle finite padding ($q^L / 2^W < 1$) against negative-cycle / `3n - 1` exponential blowup ($q^L / 2^W > 1$), and tests primitive De Bruijn uniformity across non-trivial cycles.

---

## 2. Exact Mathematical Definitions

1. **Generalized Syracuse Map, Active Coset & Lifting Condition (`r >= 1`):**
   Let $q \ge 3$ be odd, $c \in \mathbb{Z}$ be odd with $\gcd(c, q) = 1$, and define

```math
T_{q,c}(n) = \frac{qn + c}{2^{v_2(qn + c)}}, \qquad d_q := \mathrm{ord}_q(2), \qquad e_q := v_q(2^{d_q} - 1).
```

   For the target families `q in {3, 5, 7}`, we have $e_q = 1$ with `d_3 = 2`, `d_5 = 4`, and `d_7 = 3`. The active image coset mod $q^r$ is $c\langle 2 \rangle \bmod q^r$, occupying fraction $`d_q / q \in \{2/3, 4/5, 3/7\}`$ of $\mathbb{Z}/q^r\mathbb{Z}$. Note that for `q = 7`, the unit residues `{3, 5, 6} mod 7` are **unit dead leaves** (zero odd preimages).

   For every active residue $y \bmod q^r$, there is a unique initial valuation $`v_0(y) \in \{1, \dots, d_q\}`$ satisfying $2^{v_0(y)} y \equiv c \pmod{q}$, with first inverse branch $`c_0(y) := (2^{v_0(y)} y - c)/q`$ well-defined mod $q^{r-1}$. The spine odometer is

```math
\sigma_{q,c}(x) := 2^{d_q} x + \frac{c(2^{d_q} - 1)}{q}, \qquad c_j(y) := \sigma_{q,c}^j(c_0(y)) \quad (j \ge 0).
```

2. **Cleared-Denominator Transfer Kernel & Base $q$ Information Metrics:**
   Set $\pi_0^{(q,c)}(0) = 1$, $L_0 = 1$, and $`D_{\mathrm{KL}, q}(\pi_0 \parallel U_0) = 0`$. For $r \ge 1$, let $`P_r = d_q q^{r-1}`$ and $`D_r = 2^{P_r} - 1`$. Under $e_q = 1$, $`\mathrm{ord}_{q^r}(2) = P_r`$, so for every $m \in \mathbb{Z}/q^r\mathbb{Z}$ and active $y \bmod q^r$ there is a unique $`v(m, y) \in \{1, \dots, P_r\}`$ with $2^{v(m, y)} y \equiv qm + c \pmod{q^r}$. Define the integer kernel $`K_r^{(q,c)}(m, y) := 2^{P_r - v(m, y)}`$ on active $y$ and `0` on dead leaves, with transition matrix $`T_r^{(q,c)}(m \to y) := K_r^{(q,c)}(m, y) / D_r`$ and unique stationary law $\pi_r^{(q,c)}$.

   Define Radon–Nikodym density $`f_r(y) := q^r \pi_r^{(q,c)}(y)`$, quadratic energy $`L_r := q^r \sum_{y \bmod q^r} \pi_r^{(q,c)}(y)^2`$, minimal active density $`m_r := \min_{y\text{ active}} q^r \pi_r^{(q,c)}(y)`$, effective lower-tail exponent $`\alpha_{\mathrm{eff}}(r) := -r^{-1} \log_q m_r`$, and base $q$ KL divergence and increment:

```math
D_{\mathrm{KL}, q}(\pi_r \parallel U_r) := r - H_q(\pi_r), \qquad H_q(\pi_r) := -\sum_{\pi_r(y) > 0} \pi_r(y) \log_q \pi_r(y),
```

```math
\Delta D_{\mathrm{KL}, q}(r) := D_{\mathrm{KL}, q}(\pi_r \parallel U_r) - D_{\mathrm{KL}, q}(\pi_{r-1} \parallel U_{r-1}).
```

3. **Unified Dead-Shadow Sets mod $q^2$:**
   Define uniformly across odd $q \ge 3$ with $\gcd(c, q) = 1$:
   - Depth-`0` dead leaves: $`\mathcal{D}_0(q) := \{y \bmod q : y \notin c\langle 2 \rangle \bmod q\}`$.
   - Depth-`1` dead shadows: $`\mathcal{D}_1(q) := \{y \bmod q^2 : (y \bmod q) \notin \mathcal{D}_0(q) \text{ and } (c_0(y) \bmod q) \in \mathcal{D}_0(q)\}`$.
   - Combined depth-`<= 2` blocked set: $`\mathcal{B}_2(q) := \{z \bmod q^2 : (z \bmod q) \in \mathcal{D}_0(q) \text{ or } z \in \mathcal{D}_1(q)\}`$.

4. **Generalized Inverse Words, Shell Energies & `2D` Coupling (`s >= 1`, `V >= s`):**
   For a composition $`u = (u_1, \dots, u_s) \in \mathcal{C}(s, V)`$ with partial sums $U_0 = 0$, $`U_k = \sum_{i=1}^k u_i`$, and $U_s = V$, define

```math
D_u^{(q)} := \sum_{k=1}^{s} q^{k-1} 2^{V - U_k}, \qquad 2^V a_u^{(q,c)} \equiv c D_u^{(q)} \pmod{q^s},
```

   where $a_u^{(q,c)} \in c\langle 2 \rangle \bmod q^s$ is the unique active root residue. For $1 \le K \le V + 1$, define the unique odd leaf residue $m_u(K) \bmod 2^K$ solving $`q^s m_u(K) \equiv 2^V - c D_u^{(q)} \pmod{2^K}`$.

   Let $`N_{\mathrm{mod}}(s, V; a) := \#\{u \in \mathcal{C}(s, V) : a_u^{(q,c)} \equiv a \pmod{q^s}\}`$, with uniform active-sector expectation $`\mathrm{active\text{-}exp}(s, V) := \binom{V - 1}{s - 1} / (d_q q^{s-1})`$ (`unit_exp` for `q = 3`). Define cumulative energies $L_s(0; V) := 1$, $`L_s(r; V) := q^r \sum_{b \bmod q^r} P_{s,V}(b \bmod q^r)^2`$, shell energies $`E_r(s, V) := L_s(r; V) - L_s(r - 1; V)`$, and multinomial uniform shell shot noise for $r \ge 2$:

```math
\mathrm{shot}_r(s, V) := \frac{(q - 1) q^{r-1}}{\binom{V - 1}{s - 1}}.
```

   Define $`\mathrm{TV}_{\mathrm{indep}}(r, K; s, V)`$ and $`C_{L^2}(r, K; s, V)`$ over $`\mathbb{Z}/q^r\mathbb{Z} \times (\mathbb{Z}/2^K\mathbb{Z})_{\mathrm{odd}}`$ directly by replacing `3^r` with `q^r` in [H011 HYPOTHESIS](../H011_inverse_word_duality/HYPOTHESIS.md#L62-L70):

```math
\mathrm{TV}_{\mathrm{indep}}(r, K; s, V) := \frac{1}{2} \sum_{a \bmod q^r} \sum_{\substack{m \bmod 2^K \\ 2 \nmid m}} \big|P_{s,V}^{(r,K)}(a, m) - P(a)P(m)\big|,
```

```math
C_{L^2}(r, K; s, V) := q^r \cdot 2^{K-1} \sum_{a \bmod q^r} \sum_{\substack{m \bmod 2^K \\ 2 \nmid m}} \big(P_{s,V}^{(r,K)}(a, m) - P(a)P(m)\big)^2.
```

5. **Multi-Node Cycle Primitivity & De Bruijn Null:**
   Given a positive odd cycle $\mathcal{C}$ of length $L \ge 1$ and root $a \in \mathcal{C}$, let $y_0 = a$ and $`y_k = (2^{u_k} y_{k-1} - c)/q`$ for $1 \le k \le s$. Define:
   - $`N_{\mathrm{pos}}(s, V; a)`$: count of words with $y_k > 0$ for all $0 \le k \le s$ (leakage fraction $`1 - N_{\mathrm{pos}} / N_{\mathrm{mod}}`$).
   - $`N_{\mathrm{prim}}(s, V; a)`$: count of words with $y_k > 0$ **and** $y_k \notin \mathcal{C}$ for all $1 \le k \le s$ (the leaf $`m_u = y_s`$ hits $\mathcal{C}$ for the first time at step $s$).
   - $`\chi^2_{32}`$: Pearson goodness-of-fit statistic of leaves mod `32` against the **uniform null over the `16` odd residue classes mod `32`** (`df = 15`, expected mean `15.0`).

---

## 3. Track 1 (`[PROVEN]` Algebraic Core & Lean 4 Module 11 `Init`-Only Target)

### Theorem 1 (`[PROVEN]` — `c`-Conjugacy Markov Isomorphism, Single-Coset Spine Transfer & `r`-Step Nilpotency)
For every odd $q \ge 3$ and odd $c$ with $\gcd(c, q) = 1$ (constructive Bézout witness $c u \equiv 1 \pmod{q^r}$):
1. **`c`-Conjugacy No-Go:** The bijection $\phi_c(y) = c y \bmod q^r$ conjugates $T_r^{(q, 1)}$ identically to $T_r^{(q, c)}$ ($`T_r^{(q, c)}(\phi_c(m) \to \phi_c(y)) = T_r^{(q, 1)}(m \to y)`$), and preserves the `2D` joint law $`(a_u \bmod q^r, m_u(K) \bmod 2^K)`$ up to invertible coordinate scaling for every $1 \le K \le V + 1$. Consequently, all unconditioned global invariants ($\pi_r$ up to permutation, $L_r$, $`D_{\mathrm{KL}, q}`$, $m_r$, $M_r$, shell energies $E_r(s, V)$, $`\mathrm{TV}_{\mathrm{indep}}`$, and $`C_{L^2}`$) are **identical** across `3n + 1`, `3n - 1`, `3n + 5`, and `3n + 7`.
2. **Spine Odometer:** For all $k \ge 0$, $`q \sigma_{q,c}^k(x) + c = 2^{k d_q}(qx + c)`$. Under $e_q = 1$, $2^{d_q}$ has exact multiplicative order $q^{r-1} \bmod q^r$ for all $r \ge 1$.
3. **Doubling Symmetry & `r`-Step Nilpotency:** For every $y \equiv c \pmod{q}$ and $0 \le j < d_q$, $`\pi_r^{(q,c)}(2^j y \bmod q^r) = 2^j \pi_r^{(q,c)}(y)`$. Indexing the single coset $`y_k \equiv c \cdot 2^{k d_q} \pmod{q^r}`$ ($0 \le k < N := q^{r-1}$) with $`g_k := \pi_r^{(q,c)}(y_k)`$ and $`a_k := 2^{-d_q} \pi_{r-1}^{(q,c)}(c_0(y_k) \bmod q^{r-1})`$ reduces the entire transfer solver to $O(q^{r-1})$ operations and `1/q` memory:

```math
g_k = a_k + 2^{-d_q} g_{(k + 1) \bmod N}, \qquad g_0 = \frac{1}{1 - 2^{-d_q N}} \sum_{t=0}^{N-1} 2^{-t d_q} a_t.
```

   Furthermore, because $T_r^{(q,c)}(m \to y)$ depends on $m$ only through $qm \bmod q^r$ (i.e., $m \bmod q^{r-1}$), every initial distribution $\mu_0$ satisfies $`\mu_0 (T_r^{(q,c)})^k = \pi_r^{(q,c)}`$ identically for all $k \ge r$.

### Theorem 2 (`[PROVEN]` — Universal `q = 3` $L^2$ Criticality, Singularity $`m_{\ast}`$, Strict KL Floor & Mod $q^2$ Shadow Breakdown)
1. **Exact Single-Coset $L^2$ Identity ($\forall r \ge 1$):** Using $`g_k = \pi_r^{(q,c)}(y_k)`$ and $N = q^{r-1}$,

```math
L_r - \frac{q}{3} L_{r-1} = \frac{2 q^r}{3} \sum_{k=0}^{N-1} \pi_{r-1}^{(q,c)}\!\big(c_0(y_k) \bmod q^{r-1}\big)\, g_{(k + 1) \bmod N} > 0,
```

   with cleared-denominator `Nat` form $`(4^{d_q} - 1) \sum g_k^2 = \sum p_m^2 + 2 \sum p_{c_0(y_k)} g_{k+1}`$ sharing common denominator $`D_r = 2^{d_q q^{r-1}} - 1`$. Hence **`q = 3` is the unique critical odd multiplier ($q/3 = 1$)**, while every odd $q \ge 5$ experiences unconditional exponential blowup $`L_r > (q/3)^{r-1} L_1`$ (`5/3` for `q = 5`, `7/3` for `q = 7`).
2. **Universal `v = 1` Singularity $`m_{\ast}(q, c)`$ & Critical Exponent $p_c(q)$:** The `v = 1` fixed point in $`\mathbb{Z}_q^{\times}`$ is $`m_{\ast}(q, c) = c / (2 - q)`$ (`-1` for `3n + 1`, `-5` for `3n + 5`, `1` for `3n - 1`, `-1/3` for `5n + 1`, `-1/5` for `7n + 1`; notably `-1` is a dead leaf for `7n + 1`). Because $`m_{\ast} \equiv c \cdot 2^{d_q - 1} \pmod{q} \in c\langle 2 \rangle`$, we have

```math
f_r(m_{\ast}) \ge C(q) \left(\frac{q}{2}\right)^r, \qquad C(q) := \frac{2^{d_q}}{2^{d_q} - 1} \in \left\{\frac{4}{3}, \frac{16}{15}, \frac{8}{7}\right\},
```

   so for every $p > p_c(q) := \frac{\log q}{\log(q/2)}$, $`\|f_r\|_{L^p}^p`$ diverges exponentially. Crucially, $`p_c(q) < 2 \iff q > 4 \iff \log_2(q) - 2 > 0`$ (`2.7095` at `q = 3`, `1.7565` at `q = 5`, `1.5533` at `q = 7`).
3. **Strict Per-Step KL Floor (`[PROVEN]` analytically, outside Lean `Init`):** By 1-step invariance $`\pi_r = \pi_{r-1} T_r`$ and finiteness of the period $`P_r = d_q q^{r-1}`$, the truncated geometric valuation distribution satisfies strictly $`H_2(V \bmod P_r) < H_2(\mathrm{Geom}(1/2)) = 2`$ bits. Converting to base $q$ units gives for every $r \ge 1$ and every odd $q \ge 5$:

```math
\Delta D_{\mathrm{KL}, q}(r) > 1 - \frac{2}{\log_2 q} > 0,
```

   specifically `> 0.13865` for `q = 5` and `> 0.28759` for `q = 7`. Therefore $`D_{\mathrm{KL}, q}(\pi_r \parallel U_r) \to \infty`$ linearly, proving **$`\pi_\infty^{(q)} \not\ll \mu_q`$** (strictly nonzero singular component; pure mutual singularity $`\pi_\infty^{(q)} \perp \mu_q`$ remains `[OPEN]`).
4. **Unified Mod $q^2$ Dead-Shadow Breakdown (Lean `decide` witnesses for `q in {5, 7}`):** Evaluating consecutive spine children $`(c_1(y) \bmod q^2, c_2(y) \bmod q^2)`$ over $`y \in \mathcal{D}_1(q)`$ yields:
   - **`q = 3` (`mod 9`):** `0/2` in $`\mathcal{D}_1 \times \mathcal{D}_1`$, `0/2` with $`c_1 \in \mathcal{D}_0`$, `0/2` in $`\mathcal{B}_2 \times \mathcal{B}_2`$ (shield intact).
   - **`q = 5` (`mod 25`):** `2/4` in $`\mathcal{D}_1 \times \mathcal{D}_1`$ (`y = 11, 22 mod 25`), `0/4` with $`c_1 \in \mathcal{D}_0`$, `2/4` in $`\mathcal{B}_2 \times \mathcal{B}_2`$ (shield broken by depth-`2` shadow collisions).
   - **`q = 7` (`mod 49`):** `0/12` in $`\mathcal{D}_1 \times \mathcal{D}_1`$ because `6/12` already hit depth-`0` dead leaves ($`c_1 \in \mathcal{D}_0`$), and `5/12` land in $`\mathcal{B}_2 \times \mathcal{B}_2`$ (including triple dead chains at `y = 9, 18 mod 49`).

### Theorem 3 (`[PROVEN]` — Generalized Inverse Duality, Sharp `c <= q - 2` Positivity & Cycle Sign-Dichotomy)
1. **Concatenation Split, Localization & Constant Terminal Term:** For $`u = u_L \cdot u_R`$, $`D_{u_L \cdot u_R}^{(q)} = 2^{U_R} D_{u_L}^{(q)} + q^{s_L} D_{u_R}^{(q)}`$. Root residue $a_u^{(q,c)} \bmod q^r$ depends solely on `u.take r`; leaf residue $m_u(K) \bmod 2^K$ ($1 \le K \le V + 1$) depends solely on the shortest suffix of sum $\ge K - 1$ (strictly disjoint when $r + K - 1 \le s$); and the terminal term $q^{s-1} 2^{-V} \bmod q^s$ is constant at fixed `(s, V)`.
2. **Sharp Automatic Positivity Boundary (`c <= q - 2` iff):** For odd $q \ge 3$ and odd $c$ with $\gcd(c, q) = 1$, every modular solution $2^V a \equiv c D_u^{(q)} \pmod{q^s}$ from any odd root $a \ge 1$ automatically satisfies $y_k \ge 1$ for all $0 \le k \le s$ **if and only if $c \le q - 2$** (`c <= 1` for `q = 3`; `c <= 3` for `q = 5`; `c <= 5` for `q = 7`). For every odd $c \ge q + 2$, taking odd root $a = (c - q) / 2^{v_2(c - q)} \ge 1$ and $u = (v_2(c - q))$ produces $y_1 = -1 < 0$.
3. **Cycle Sign-Dichotomy:** Any positive odd cycle $\mathcal{C}$ of length $L$ and weight $W$ under $`T_{q,c}`$ with $c > 0$ satisfies $2^W > q^L \iff q^L / 2^W < 1$ (bounded geometric padding boost). Conversely, any negative cycle (`c > 0`) or positive cycle of `3n - 1` satisfies $2^W < q^L \iff q^L / 2^W > 1$ (exponential padding blowup).

### Lean 4 `Init`-Only Grounding (`formal/CollatzLab/H012GeneralizedAffine.lean`)
Module 11 extends `CollatzLab.lean` strictly within pure `Init` (zero Mathlib, zero `Classical.choice`, zero `sorry`/`axiom`/`native_decide`):
- Encodes negative offsets (`c = -1`) without `Nat` truncated subtraction via `c_mod = q^r - 1` in `Nat` or explicit `Int` equations.
- Uses constructive Bézout witnesses (`c * u % q^r = 1`), explicit lifting hypothesis `2^d % q^2 ≠ 1` (`e_q = 1`), cleared-denominator `Nat` inequalities ($4^r < q^r$ for $q \ge 5$, single-coset $L^2$ identity with common denominator $D_r$), and kernel `decide` witnesses mod `25` and `49` (avoiding $D_2 = 2^{21} - 1$).

---

## 4. Track 2 (`[OPEN]` Empirical Sub-Hypotheses & Contiguous Falsification Criteria)

Native Track B engine `native/crates/h012-affine` (`std` + `collatz-core` only, `<= 8` threads, sequential per-`q` `curr + prev` reuse keeping peak RSS **`<= 1.4 GiB`**: `q = 3, r <= 18` baseline reproduction `1.283 GiB`; `q = 5, r <= 12` `~450 MiB`; `q = 7, r <= 10` `~355 MiB`). Explicit `u128` shift caps for inverse words: `V = 2s` allows `s <= 63`, `V = 3s` allows `s <= 42`, and `V = 4s` allows `s <= 31`.

### `H012-a`: `q`-Phase Transition (`q = 3` Baseline `r <= 18`, `q = 5` `r <= 12`, `q = 7` `r <= 10`)
- **Conjecture (`[OPEN]`):** Crossing `q = 4` separates critical `q = 3` from supercritical `q = 5, 7` in $L^2$ growth ratio, excess base $q$ KL increment, and lower-tail exponent $`\alpha_{\mathrm{eff}}(r) = -r^{-1} \log_q m_r`$.
- **Contiguous Verdicts (zero dead zones):**
  - `SUPPORTED_EMPIRICALLY` if simultaneously: (1) $`L_r / L_{r-1} \in (q/3,\; q/3 + 0.005]`$ at top $r$ (`q = 5, r = 12`; `q = 7, r = 10`) vs. `q = 3` baseline $`L_{18} / L_{17} < 1.06`$; (2) $`\Delta D_{\mathrm{KL}, q}(r)`$ obeys the strict floor $> 1 - 2/\log_2 q$ at every $r$ and enters `(floor, floor + 0.03]` at top $r$ (`(0.13865, 0.16865]` at `q = 5, r = 12`; `(0.28759, 0.31759]` at `q = 7, r = 10`) vs. `q = 3` baseline $`\Delta D_{\mathrm{KL}, 3}(18) < 0.010`$; and (3) $`\alpha_{\mathrm{eff}}(q=7, r=10) > \alpha_{\mathrm{eff}}(q=5, r=12) > 2\,\alpha_{\mathrm{eff}}(q=3, r=12)`$.
  - `REFUTED` if $`|L_r / L_{r-1} - q/3| > 0.01`$ at top $r$ (`q = 5` or `7`), OR $`\Delta D_{\mathrm{KL}, q}(r)`$ violates the floor or exceeds `floor + 0.05` at top $r$, OR the $`\alpha_{\mathrm{eff}}`$ ordering fails.
  - `INCONCLUSIVE` strictly in the boundary band ($`L_r / L_{r-1} - q/3 \in (0.005, 0.01]`$ or $`\Delta D_{\mathrm{KL}, q} - \mathrm{floor} \in (0.03, 0.05]`$).

### `H012-b`: Matched-Slope Shell Cutoff & Universal `2D` Disjoint Decoupling (`q in {3, 5, 7}`)
- **Matched Slope Calibration (`[PROVEN]` asymptotic):** At `V = 2s`, $\binom{2s}{s}/q^s \sim (4/q)^s$ decays exponentially for $q \ge 5$ (`0.80^s`, `0.57^s`). Setting $\alpha_q = (q + 1)/2$ (`V = 2s, 3s, 4s` for `q = 3, 5, 7`) aligns $\binom{\alpha_q s}{s}/q^s$ to `~1.35^s` (`4/3 = 1.333`, `27/20 = 1.350`, `256/189 = 1.354`).
- **Conjecture (`[OPEN]`):** Buffered disjoint `2D` decoupling (`O(1/s)` TV / `O(1/s^2)` $`C_{L^2}`$) and top-shell rebound $`E_s / E_{s-1}`$ are universal across `q in {3, 5, 7}` at both `V = 2s` and $V = \alpha_q s$.
- **Contiguous Verdicts:**
  - `SUPPORTED_EMPIRICALLY` if simultaneously: (1) for `(r, K) in {(2, 4), (3, 4)}`, `q in {3, 5, 7}`, and both `V = 2s` and $V = \alpha_q s$, over the buffered disjoint tail `s in [r + K + 6, 30]`, OLS log-log slope of $`\mathrm{TV}_{\mathrm{indep}}`$ lies in `[-1.25, -0.80]`, $`C_{L^2}`$ in `[-2.25, -1.75]`, $`s \cdot \mathrm{TV}_{\mathrm{indep}}`$ varies by `<= 20%`, and overlap `s = r + K - 3` boosts $`s^2 C_{L^2}`$ by `>= 1.5x` over `s = 30`; (2) at matched slope (`q = 5, V = 3s, s = 5..8`; `q = 7, V = 4s, s = 4..6`), $`E_{s-1}(s, \alpha_q s) / \Delta L_{s-1}(\pi_q) \le 0.12`$ at top $s$, and $`E_s / E_{s-1} \ge 2.5`$ across all tested $s$. (Note: for `q = 7`, shell `s - 1` is super-Poisson with $`\mathrm{shot}_{s-1}/E_{s-1} \approx 0.71`$ due to `4/7` dead leaves; sub-Poisson suppression is not required for `q = 7`.)
  - `REFUTED` if any `(q, alpha)` exits the `2D` slope/variation/overlap criteria, OR $`E_s / E_{s-1} < 2.5`$, OR $`E_{s-1} / \Delta L_{s-1} > 0.15`$ at top $s$.
  - `INCONCLUSIVE` strictly if $`E_{s-1} / \Delta L_{s-1} \in (0.12, 0.15]`$ with all other criteria passing.

### `H012-c`: `c`-Conjugacy Parity vs. Cycle-Root Sign-Dichotomy, Leakage & Primitive De Bruijn Uniformity
- **Conjecture (`[OPEN]`):** (i) `phi_c` conjugacy matches to machine precision; (ii) at `q = 3, V = 2s` (`s = 18..42`), positive-cycle roots with `c > 0` ($3^L / 2^W < 1$) stay bounded vs. `unit_exp` while `3n - 1` roots ($3^L / 2^W > 1$) climb without bound (evaluated across windows/strides to remove mod $L$ oscillation); (iii) sign-crossing leakage $`1 - N_{\mathrm{pos}} / N_{\mathrm{mod}}`$ persists `>= 50%` for `3n + 5 (a = 1)` and `3n + 7 (a = 5)` vs. exact `0%` for $c \le q - 2$; (iv) stripping cycle padding restores odd mod-`32` De Bruijn uniformity on non-trivial cycles (`3n + 5 a = 19, 23`; `3n - 1 a = 5`); and (v) in supercritical matched-slope regimes (`5n + 1 V = 3s, s <= 28`; `7n + 1 V = 4s, s <= 22`), positive cycles (`5n + 1 a = 1, 13, 17`; `7n + 1 a = 1`) remain bounded (`< 6x`) with `0%` leakage while $`m_{\ast}`$ (`-1/3`, `-1/5`) surges `>= 10x`.
- **Contiguous Verdicts:**
  - `SUPPORTED_EMPIRICALLY` if simultaneously: (1) `phi_c` max error `< 1e-13` across `(3, 1), (3, -1), (3, 5), (3, 7)` (and trivial scaled controls `3n + 5 a = 5`, `3n + 7 a = 7` match `3n + 1 a = 1` identically); (2) over `s = 24..42` (`q = 3, V = 2s`), all positive-cycle roots of `3n + c` (`c > 0`) stay `< 6.0x` `unit_exp` with `3n + 5 (a = 19)` changing `<= 15%` from `s = 30` to `42`, while for `3n - 1` the window mean on `[36, 42]` exceeds `[18, 24]` by `>= 1.30x` (`a = 17, L = 7`), `>= 1.50x` (`a = 5, L = 2`, reaching `>= 6.0x` at `s = 42`), and `a = 1 > 30x` from `s >= 24`; (3) leakage `>= 50%` for `3n + 5 (a = 1)` and `3n + 7 (a = 5)` over `s = 24..42` vs. `0%` for $c \le q - 2$; (4) over `s in [30, 42]` (extended to `48` where $`N_{\mathrm{prim}} \ge 200`$), $`N_{\mathrm{prim}}`$ yields median $`\chi^2_{32} \le 22`$ for `3n + 5 (a = 19, 23)` and `3n - 1 (a = 5)`, and `< 0.5x` padded $`\chi^2_{32}`$ on `3n - 1 (a = 5)` and `3n + 5 (a = 19)`; (5) in `5n + 1 (V = 3s, s <= 28)` and `7n + 1 (V = 4s, s <= 22)`, positive cycles stay `< 6.0x` `active_exp` with `0%` leakage while $`m_{\ast}`$ reaches `>= 10x` at top $s$.
  - `REFUTED` if `phi_c` error `>= 1e-12`, OR `3n + 5 (a = 19) >= 8.0x`, OR `3n - 1 (a = 5)` fails `>= 5.0x` at `s = 42` or `a = 17` fails `>= 1.15x` window ratio, OR leakage drops `< 40%` at `s = 42`, OR $`N_{\mathrm{prim}}`$ hits $`\chi^2_{32} > 30`$ for `>= 4` consecutive $s$ with $`N_{\mathrm{prim}} \ge 200`$, OR any supercritical positive cycle hits `>= 8.0x` or $`m_{\ast} < 5.0x`$.
  - `INCONCLUSIVE` strictly in the narrow gap bands between `SUPPORTED_EMPIRICALLY` and `REFUTED` (`a = 19` in `[6x, 8x)`, `3n - 1 a = 5` in `(5x, 6x)`, leakage in `[40%, 50%)`, median $`\chi^2_{32} \in (22, 30]`$ without `4` consecutive `> 30`).

---

## 5. Five-Criteria Situational Control & Exit / Pivot Gate

| Control Criterion | H012 Assessment |
| :--- | :--- |
| **1. Falsifiability** | Contiguous `SUPPORTED_EMPIRICALLY` / `INCONCLUSIVE` / `REFUTED` bands pre-calibrated against exact Python runs, free of dead zones or mod $L$ oscillation traps. |
| **2. Real Novelty** | Zero overlap with `H004` (forward-cycle MitM); introduces `c`-conjugacy no-go, single-coset transfer, universal `q/3` $L^2$ factor, $`m_{\ast} = c/(2 - q)`$, sharp $c \le q - 2$ positivity, and `q = 3, 5, 7` `2D` decoupling universality. |
| **3. Lean 4 `Init`-Only** | Module 11 (`H012GeneralizedAffine.lean`): constructive Bézout witnesses, explicit $e_q = 1$, non-truncating `Nat`/`Int` encoding for `c = -1`, cleared `Nat` $L^2$ identity, and `decide` witnesses mod `25` and `49` (`0` `Classical.choice`). |
| **4. Rust Scalability** | `native/crates/h012-affine` (`std` + `collatz-core`, `<= 8` threads, sequential `curr + prev` peak RSS `<= 1.4 GiB`, explicit `u128` caps `s <= 63 / 42 / 31` for `V = 2s / 3s / 4s`, bit-parity with Python). |
| **5. Exit / Pivot Gate** | Closes the local `q`-adic $\times$ `2`-adic transfer line (`H010–H012`): Theorem 1 proves unconditioned measures cannot separate `3n + 1` from `3n + 5`/`3n + 7`, guiding the decision between global Archimedean methods or Phase 4 problems in [ROADMAP.md](../ROADMAP.md). |

---

## 6. Pre-`[GATE PI]` Adversarial Critic Audit Summary

`adversarial-critic` (`Model: "pro"`) returned `3 BLOCKER`, `6 MAJOR`, and `5 MINOR` findings on the Stage 1 draft; all `14/14` were resolved prior to Stage 1 PI approval:
1. **`BLOCKER` (Theorem 2.3 Cantor-singularity overclaim):** Narrowed $`\Delta D_{\mathrm{KL}, q}(r) > 1 - 2/\log_2 q`$ strictly to $`\pi_\infty^{(q)} \not\ll \mu_q`$ (tagging $`\pi_\infty^{(q)} \perp \mu_q`$ `[OPEN]`), attributed to 1-step invariance + finite $P_r$ truncation in base $q$ units.
2. **`BLOCKER` (Theorem 3.2 positivity boundary):** Corrected false `c <= 1` claim to the exact `iff` boundary $c \le q - 2$ with universal odd-root counterexample $a = (c - q)/2^{v_2(c - q)}$ for all $c \ge q + 2$.
3. **`BLOCKER` (`H012-a` `q = 3` KL threshold):** Fixed impossible `r = 12 < 0.015` threshold (actual `H010` value `0.016675`) to `q = 3` baseline $`\Delta D_{\mathrm{KL}, 3}(18) < 0.010`$.
4. **`MAJOR` (`H012-a` RAM cap mismatch):** Updated peak RSS cap from `<= 450 MiB` to `<= 1.4 GiB` sequential (`q = 3, r <= 18` is `1.283 GiB`; `q = 5, r <= 12` is `~450 MiB`; `q = 7, r <= 10` is `~355 MiB`).
5. **`MAJOR` (Theorem 2.4 mod $q^2$ definitions):** Unified $`\mathcal{D}_0(q)`$, $`\mathcal{D}_1(q)`$, and $`\mathcal{B}_2(q)`$ across `q = 3, 5, 7`, distinguishing depth-`2` collisions (`q = 5`) from depth-`0` collisions (`q = 7`).
6. **`MAJOR` (`H012-c` mod $L$ oscillation):** Replaced monotonic climbing requirement with window-mean ratios (`[36, 42]` vs. `[18, 24]`) eliminating mod-`2` and mod-`7` oscillations.
7. **`MAJOR` (`H012-c` supercritical criteria & `u128` caps):** Added explicit `5n + 1` / `7n + 1` criteria and `u128` shift caps (`s <= 63 / 42 / 31` for `V = 2s / 3s / 4s`).
8. **`MAJOR` (`H012-c` `N_prim`, scaled controls & $`\chi^2_{32}`$ null):** Defined multi-node cycle primitivity ($`y_k > 0, y_k \notin \mathcal{C}`$), isolated trivial `c`-scaled controls (`3n + 5 a = 5`, `3n + 7 a = 7`), and specified the uniform `16`-odd-class $`\chi^2_{32}`$ null.
9. **`MAJOR` (Support/refutation dead zones):** Closed every threshold gap across `H012-a`, `H012-b`, and `H012-c` with explicit `INCONCLUSIVE` boundary bands.
10. **`MINOR` (Theorem 2.2 constant):** Specified exact $`C(q) = 2^{d_q} / (2^{d_q} - 1) \in \{4/3, 16/15, 8/7\}`$.
11. **`MINOR` (Theorem 2.3 strict inequality):** Proved strict `>` via finite period $`P_r = d_q q^{r-1}`$.
12. **`MINOR` (Theorem 1.1 & Lean 4 Module 11):** Extended `c`-conjugacy to `K = V + 1`, noted `Nat`/`Int` non-truncating encoding for `c = -1`, common denominator $D_r$, and `decide` witnesses mod `25` and `49`.
13. **`MINOR` (`H012-b` wording & `q = 7` transient):** Clarified `~1.35^s` applies to $\binom{\alpha_q s}{s}/q^s$, documented `q = 7` super-Poisson `shot / E ≈ 0.71`, and confirmed `s = 4..6` starts past the `s = 3` transient.
14. **`MINOR` (Governance & MathJax):** Applied Stage 0 citations, claim tags, `q = 3` baseline labeling, and GitHub CommonMark + MathJax rules.
