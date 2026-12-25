# H004 — Modulus-Independent Meet-in-the-Middle & Generalized Affine Cycles ($`T_{a, c}`$)

- **Hypothesis ID:** `H004` (`H004_mitm_generalized_affine_cycles`)
- **Status:** `CLOSED`
- **Track:** Track A (Full Track) + direct Rust scaling up to `k <= 53` under [Workflow v2](../WORKFLOW.md)
- **Research Front:** Meet-in-the-Middle cycle obstruction detection beyond $d > 10^6$ + parametric generalized affine maps $3n + c$, $5n + 1$, and $7n + 1$

---

## Stage 0 — Literature & Barrier Extraction

| Study / Front | Core Method | Proven Frontier | Exact Proof Barrier (Where Progress Stalls) |
| :--- | :--- | :--- | :--- |
| **Crandall (1978)** | Generalized $m x + b$ trajectories & heuristic cycle bounds | Maps structural shift from $3n+1$ to $5n+1$ / $q n + c$ | Does not provide a modulus-independent exact solver for $C_a(v) \equiv 0 \pmod{d}$. |
| **Lagarias (1985) / Belaga & Mignotte (1998)** | Embedding $3n+1$ in $3n+c$; primitive cycles ($\gcd(n_0, c) = 1$) & perigee bounds | Separates primitive $3n+c$ cycles from rescaled copies of cycles with smaller $c$ | Leaves open the combinatorial interaction between $3n+1$ CRT obstructions and which $c \mid D_3(k, m)$ unlock primitive orbits vs. periodic repetitions. |
| **Simons & de Weger (2005) / Hercher (2023)** | Baker linear forms in logarithms + CF of $\log_2(3)$ | No non-trivial positive $3n+1$ cycles with $\le 91$ ascent blocks | Depends on computational lower bounds ($`n_{\min}`$) and Archimedean heights; cannot rule out $`\mathbb{Z}_{(2d)}`$ cycles or probe $`a \in \{5, 7\}`$. |
| **`H002` (Python + Rust)** | Exact $O(k \cdot m \cdot d)$ bitset & `u128` DP | Evaluated $d \le 10^6$ (`7` prime + `4` CRT obstructions, up to 3-way `(20, 12) mod 517135`) | **$O(d)$ memory/time wall:** left **`21` certified prime cofactors $> 10^6$** (up to 61 bits, starting with `(29, 18) p = 1,090,879` through `(53, 33) p = 118,901,334,075,361` in $k \le 53$) and all large full denominators $D_3 > 10^6$ untouched. |

---

## 1. Exact Definitions

For any odd multiplier $a \ge 3$ and odd offset $c \ge 1$ with $\gcd(a, c) = 1$, define the generalized accelerated Terras map:

```math
T_{a, c}(n) = \begin{cases}
n / 2 & \text{if } n \equiv 0 \pmod 2, \\
(a n + c) / 2 & \text{if } n \equiv 1 \pmod 2.
\end{cases}
```

For a parity vector $`v = (v_0, \dots, v_{k-1}) \in \{0, 1\}^k`$ of Hamming weight $`m = \sum_{i=0}^{k-1} v_i \ge 1`$ with odd-step positions $`0 \le i_0 < i_1 < \dots < i_{m-1} < k`$, define the affine numerator, denominator, and exact rational cycle solution:

```math
C_a(v) = \sum_{j=0}^{m-1} a^{m - 1 - j} \cdot 2^{i_j}, \qquad D_a(k, m) = 2^k - a^m, \qquad n(v; a, c) = \frac{c \cdot C_a(v)}{D_a(k, m)}.
```

We restrict attention to **upper pairs** satisfying $2^k > a^m$ ($D_a(k, m) > 0$), so every rational cycle in $`\mathbb{Z}_{(2)}`$ is strictly positive ($n > 0$). Let $N_0^{(a)}(k, m; d)$ denote the count of binary vectors $`v \in \{0, 1\}^k`$ of weight $m$ satisfying $d \mid C_a(v)$, and define the sample density:

```math
\lambda_a(k, m; d) = \frac{\binom{k}{m}}{k \cdot d}.
```

Because a binary vector of length $k$ with density matched to $\log_2 a$ ($m/k \approx 1/\log_2 a$) has $\binom{k}{m} \approx 2^{H(1/\log_2 a) k}$, for $`a \in \{3, 5, 7\}`$ we have $H(1/\log_2 a) < 1$ ($H(1/\log_2 5) \approx 0.9861$, $H(1/\log_2 3) \approx 0.9500$, $H(1/\log_2 7) \approx 0.9394$), so $\lambda_a(k, m; D_a) \to 0$ exponentially at strictly slower decay for $a = 5$ than for $a = 3$ or $a = 7$.

---

## 2. Track 1 — Exact Algebraic Results (`[PROVEN]`)

1. **Universal Denominator Coprimality & Integer-Cycle Reduction (`[PROVEN]`):**
   Because $a \ge 3$ is odd and $k, m \ge 1$, $D_a(k, m) = 2^k - a^m$ satisfies $\gcd(D_a(k, m), 2a) = 1$. An upper vector $v$ realizes a positive integer cycle of $`T_{a, c}`$ if and only if $`d_{\mathrm{eff}}(c) \mid C_a(v)`$, where:

```math
d_{\mathrm{eff}}(c) = \frac{D_a(k, m)}{\gcd(D_a(k, m), c)}.
```

   Since $`\gcd(d_{\mathrm{eff}}(c), 2a) = 1`$, every modular inverse $`(2^s a^t)^{-1} \bmod d_{\mathrm{eff}}(c)`$ exists unconditionally.

2. **Double-Primitivity Criterion (Scale + Minimal Period) (`[PROVEN]`):**
   - **Scale primitivity ($\gcd(n_0, c) = 1$):** Along any cycle of $`T_{a, c}`$, dividing by $2$ and applying $a n + c$ preserves $\gcd(n_i, c)$ whenever $\gcd(a, c) = 1$, so $`\gcd(n_0, \dots, n_{k-1}) = 1 \iff \gcd(n_0, c) = 1`$. Since $`n_0 = \frac{c}{\gcd(D_a, c)} \cdot \frac{C_a(v)}{d_{\mathrm{eff}}(c)}`$, if $c \nmid D_a(k, m)$ then $c / \gcd(D_a, c) > 1$ divides $n_0$ identically and **zero scale-primitive cycles can exist** for shape $(k, m)$.
   - **Period primitivity (Möbius inversion):** Whenever $r \mid \gcd(k, m)$ and $v = u^r$ repeats a word $u$ of length $k/r$ and weight $m/r$, $C_a(u^r) = \frac{D_a(k, m)}{D_a(k/r, m/r)} C_a(u)$, so the cycle element is $n(u^r; a, c) = \frac{c \cdot C_a(u)}{D_a(k/r, m/r)}$.
   - **Exact Double-Primitive Formula:** Whenever $c \nmid D_a(k, m)$, zero scale-primitive cycles exist ($`N_{0, \mathrm{prim}}^{(a)}(k, m; c) = 0`$). Whenever $c \mid D_a(k, m)$, a word $u^r$ repeated $r$ times for $r \mid \gcd(k, m)$ yields a scale-primitive cycle if and only if $c \mid D_a(k/r, m/r)$ and $\gcd(C_a(u)/(D_a(k/r, m/r)/c), c) = 1$; inclusion-exclusion over square-free divisors $q \mid c$ together with Möbius inversion over $r \mid \gcd(k, m)$ yields:

```math
N_{0, \mathrm{prim}}^{(a)}(k, m; c) = \sum_{\substack{q \mid c \\ \text{sqfree}}} \mu(q) \sum_{\substack{r \mid \gcd(k, m) \\ c \mid D_a(k/r, m/r)}} \mu(r)\, N_0^{(a)}\!\left(\frac{k}{r}, \frac{m}{r};\, q \cdot \frac{D_a(k/r, m/r)}{c}\right).
```

3. **Exact $v_0 = 1$ Orbit Symmetry Without Coprimality (`[PROVEN]`):**
   For every $d \mid D_a(k, m)$, rotating $v$ left by one position maps $C_a(\sigma(v)) \equiv 2^{-1} C_a(v)$ (if $v_0 = 0$) or $a \cdot 2^{-1} C_a(v) \pmod d$ (if $v_0 = 1$), so solution sets are closed under $\sigma$. Within any orbit of period $\ell \mid k$ under $\sigma$, exactly $\frac{m}{k}\ell$ rotations have $v_0 = 1$; summing over all disjoint orbits yields, for all $k \ge m \ge 1$ regardless of $\gcd(k, m)$:

```math
N_0^{(a)}(k, m; d) = \frac{k}{m} \cdot N_{0, v_0 = 1}^{(a)}(k, m; d).
```

4. **Modulus-Independent Weight-Partitioned Meet-in-the-Middle (`[PROVEN]`):**
   Splitting $v = 1 \Vert u \Vert w$ with $`u \in \{0, 1\}^{k_1}`$ (weight $m_1$) and $`w \in \{0, 1\}^{k_2}`$ (weight $m_2 = m - 1 - m_1$, $k_1 + k_2 = k - 1$) satisfies:

```math
C_a(1 \Vert u \Vert w) = a^{m - 1} + 2 a^{m_2} C_a(u) + 2^{k_1 + 1} C_a(w).
```

   Fixing each pair $(m_1, m_2)$ distributes the affine offset inside one half and compares sorted residues mod $d$ across both halves using peak memory $`O(\max_{m_1} \min(\binom{k_1}{m_1}, \binom{k_2}{m_2}))`$, independent of $\log_2 d$.

---

## 3. Hypotheses & Falsification Criteria

### `H004-a` — Breaking the `d = 10^6` Wall for $3n + 1$ Cycles via MitM (`k <= 53`, `[OPEN]`)
- **Target Scope:** All `33` exact upper pairs (minimal upper + CF convergents/semiconvergents) for $a = 3, k \le 53$, testing both all `33` full denominators $D_3(k, m)$ (`<= 53` bits) and all prime factors $p > 10^6$ of $D_3(k, m)$ (covering all `9` previously untested `H002` certified prime cofactors in $k \le 53$, up to 47-bit `(53, 33) p = 118,901,334,075,361`, including the dense primes at `(46, 29)` and `(50, 31)`), plus large composite divisors $d > 10^6$ for $k \le 35$.
- **Prediction:** Every prime/divisor $d > 10^6$ in the dense regime ($\lambda \ge 20$) satisfies $N_0^{(3)}(k, m; d) > 0$, whereas new modular obstructions ($N_0 = 0$) emerge among the sparse cofactors or full denominators with $\lambda < 1$ (specifically testing `(35, 22) p = 425,525,537`, `(51, 32) p = 5,462,734,586,759`, `(53, 33) p = 118,901,334,075,361`, and all full $D_3(k, m)$ in $22 \le k \le 53$).
- **Falsification Criteria:**
  1. `H004-a` is **refuted** if any divisor $d > 10^6$ with $\lambda \ge 20$ yields $N_0^{(3)} = 0$, OR if zero new divisors/denominators beyond `d = 10^6` with $\lambda < 0.25$ are obstructed across $22 \le k \le 53$.
  2. Of course, discovering any positive integer cycle $n \ge 1$ in $3n + 1$ for $k > 2$ would falsify Collatz locally; expected result is `0` hits on full $D_3$ for $k \in [3, 53]$.

### `H004-b` — Generalized Parametric Family ($3n + c$ Valves & $5n + 1$ / $7n + 1$ Spectra, `[OPEN]`)
- **Target Scope:**
  1. **`3n + c` Valves ($k \le 31$, plus non-squarefree $5^2$ check at `(42, 26)`):** For every obstructed upper pair of $a = 3$ ($N_0(D_3) = 0$), evaluate exact double-primitive counts across proper divisors $1 < c < D_3$, including non-squarefree $c = 25 \mid D_3(42, 26)$, separating `Obstructed` ($N_0 = 0$), `RepetitionMirage` ($N_0 > 0$ with $`N_{\mathrm{prim}} = 0`$), and `PrimitiveUnlocked` ($`N_{\mathrm{prim}} > 0`$) with explicit $`T_{3, c}`$ replay.
  2. **`5n + 1` and `7n + 1` Spectra ($k \le 53$):** Evaluate full denominators $D_5(k, m)$ (`22` pairs) and $D_7(k, m)$ (`18` pairs) up to $k \le 53$, extracting exact `total_n0`, period-primitive counts via Möbius inversion, and replaying positive integer cycles, plus all dense proper prime divisors $p \mid D_a(k, m)$ ($\lambda \ge 20$, $k \le 48$) to test the dense-survivor criterion directly on $`a \in \{5, 7\}`$.
- **Prediction:** After removing rescaled non-primitive copies ($c \nmid D_a$) and periodic repetitions (Möbius $r > 1$), genuine primitive positive cycles in $`T_{a, 1}`$ ($`a \in \{3, 5, 7\}`$) occur exclusively in high-density exceptional denominators ($\lambda \gtrsim 0.1$) and **zero** primitive cycles appear at $\lambda < 10^{-2}$ for $k \le 53$, while no dense divisor ($\lambda \ge 20$) of $`T_{a, 1}`$ is obstructed.
- **Falsification Criteria:** `H004-b` is **refuted** if a genuine double-primitive positive cycle is verified at $\lambda < 10^{-2}$ (which would constitute a direct positive cycle discovery), OR if any tested generalized instance or divisor with $\lambda \ge 20$ yields $N_0 = 0$.
