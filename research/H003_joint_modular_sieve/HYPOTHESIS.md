# H003: Joint Modular Sieving (`mod 2^k · 3^r`) with Algebraic Coalescence and Pareto Frontier

- **Status:** `CLOSED` (PI-approved verdict recorded in [results.md](results.md))
- **Research Front:** Front 3 — Advanced Modular Sieving (`mod 2^k · 3^r`)
- **Exactness Policy:** All residue counts, surviving fractions ($S \in \mathbb{Q}$), modular inverses, affine coefficients $(A, B, Q)$, convergence thresholds, and Pareto-frontier dominance comparisons use exact arbitrary-precision `int` and `fractions.Fraction` arithmetic. Floating-point (`float`) is restricted strictly to $\log_2$ budget coordinates, display percentages, and plotting.

---

## Stage 0 — Literature Screening & Honest Novelty Statement

- **Terras (1976) / Everett (1977) `[PROVEN]`:** Established the exact parity-vector bijection $\bmod\ 2^k$ and proved that the density of integers whose Terras stopping time exceeds $k$ tends to $0$ as $k \to \infty$.
- **Oliveira e Silva (1999) `[PROVEN]` / `[EMPIRICAL]`:** Combined high-bit `mod 2^k` descent sieving with path merging (coalescence) and `mod 3` preimage pruning (e.g., $n \equiv 2 \pmod 3$) in computational searches for excursion and stopping-time records (*"Maximum excursion and stopping time record-holders for the 3x+1 problem: computational results"*).
- **Bařina (2020, 2025) `[EMPIRICAL]` / `[PROVEN]`:** Verified convergence up to $2^{71}$ (*J. Supercomputing*, 2020 and 2025) using compact `mod 2^k` lookup tables, `ctz` bit acceleration, and `mod 3^r` preimage/coalescence sieving.
- **Honest Novelty Statement:** Using `mod 3^r` preimages and path coalescence is well established in the computational Collatz literature. The genuine, verifiable contributions of `H003` are:
  1. **Exact Five-Regime Decomposition (`A`, `B`, `C`, `BC`, `D`):** Separating *free* `mod 2^k` coalescence (`B`, which requires no `mod 3` factor at all, including exact slope-1 translations) from factored CRT preimage pruning (`C = A × pre(r)`, `BC = B × pre(r)`) and genuinely coupled `mod 2^k · 3^r` certificates (`D`, including dead-leaf rescue for $3 \mid n$).
  2. **Complete Backward Search Without an Arbitrary Length Cap:** Proving an exact necessary-and-sufficient condition $b \le m + r$ and exact integer branch-and-bound pruning `(1 << (a + m + r)) <= (3**r) << j`, making the search exhaustive over all single uniform affine coalescence certificates of arbitrary finite length $L$ for a given forward depth $0 \le j \le k$.
  3. **Exact Dual-Metric Pareto Frontier:** Quantifying whether and where adding $r \ge 1$ ternary factors beats investing the same memory budget in additional bits of $k$, under both a single-table modulus budget $M = 2^k \cdot 3^r$ and a factored two-bitset budget $2^k + 3^r$.

---

## Definitions & Five Sieve Regimes

Let $T$ be the accelerated Terras map: $T(n) = n/2$ for even $n$ and $T(n) = (3n+1)/2$ for odd $n$. Its exact positive inverse branches are:

- $U_0(y) = 2y$, valid for all $y \ge 1$, satisfying $T(U_0(y)) = y$.
- $U_1(y) = (2y - 1)/3$, valid **if and only if** $y \equiv 2 \pmod 3$ (which forces $y \ge 2$ and yields an odd integer $1 \le U_1(y) < y$ satisfying $T(U_1(y)) = y$).

A forward prefix of $j$ Terras steps ($0 \le j \le k$) with $m$ odd steps defines $T^j(n) = (3^m n + C)/2^j$. Applying a backward word $`w \in \{0, 1\}^L`$ with $a$ occurrences of $U_0$ and $b$ occurrences of $U_1$ ($L = a + b$) defines the affine candidate

```math
n' = U_w(T^j(n)) = \frac{2^L(3^m n + C) - 2^j D_w}{2^j \cdot 3^b} = \frac{A n + B}{Q},
```

where $A = 2^L 3^m$, $Q = 2^j 3^b$, $B = 2^L C - 2^j D_w$, and $D_w \ge 0$ is accumulated recursively by $`D_\varepsilon = 0`$, $`D_{w 0} = 2 D_w`$, $`D_{w 1} = 2 D_w + 3^{b(w)}`$. We partition sieving into five exact regimes:

- **Regime `A(k)`:** Pure Terras descent `mod 2^k` ($r = 0$, $L = 0$, matching `sieve_mod_2k(k)`).
- **Regime `B(k)`:** `mod 2^k` descent plus **free `mod 2^k` coalescence** ($r = 0$, $1 \le j \le k$, $1 \le b \le m$), where $3^m \mid 3^m n$ makes the congruence of $T^j(n) \bmod 3^b$ completely independent of $n \bmod 3$.
- **Regime `pre(r)` & `C(k, r)`:** Pure `j = 0` preimage sieve `mod 3^r` ($1 \le b \le r$) combined independently by CRT with `A(k)`, giving surviving fraction $`S_C(k, r) = S_A(k) \cdot S_{\mathrm{pre}}(r)`$.
- **Regime `BC(k, r)`:** Independent CRT combination of `B(k)` and `pre(r)`, giving surviving fraction $`S_{BC}(k, r) = S_B(k) \cdot S_{\mathrm{pre}}(r)`$.
- **Regime `D(k, r)`:** Full coupled sieve `mod 2^k · 3^r` combining $0 \le j \le k$ with all backward words up to $b \le m + r$.

---

## Track 1 — Exact Modularity, Completeness & Soundness `[PROVEN]`

### Proof Sketches

#### 1. Necessary-and-Sufficient Ternary Precision (`b <= m + r`)
Shifting $n \mapsto n + 2^k \cdot 3^r$ (with $j \le k$) shifts $T^j(n) = (3^m n + C)/2^j$ by $\Delta y = 2^{k-j} \cdot 3^{m+r}$. Propagating through $w$ shifts $n'$ by

```math
\Delta n' = \frac{2^{k-j+L} \cdot 3^{m+r}}{3^b} = 2^{k - j + L} \cdot 3^{m + r - b}.
```

Because $\gcd(2, 3) = 1$ and $k - j + L \ge 0$, $\Delta n' \in \mathbb{Z}$ holds across the entire residue class $\bmod\ 2^k \cdot 3^r$ **if and only if** $b \le m + r$. Since $U_1$ only tests divisibility mod $3$ step by step, validity of all $b$ steps of $U_1$ depends exclusively on $T^j(n) \bmod 3^b$, hence exclusively on $(n \bmod 2^j, n \bmod 3^{\max(0, b-m)})$. Whenever $n \ge 1$ lies in such a valid class, $T^j(n) \ge 1$ and every $U_0, U_1$ preserves positivity, guaranteeing $n' \ge 1$ automatically without extra threshold terms.

#### 2. Exhaustiveness via Exact Integer Branch-and-Bound
We seek either $A < Q$ (strict contraction) or $A = Q$ with $B < 0$ (slope-1 downward translation). Either way, $A \le Q$ requires $2^{a+b} 3^m \le 2^j 3^b$. Because $b \le m + r$ implies $2^{m+r-b} \le 3^{m+r-b}$, multiplying both sides and canceling $3^m$ yields the necessary integer bound

```math
2^{a + m + r} \le 2^j \cdot 3^r.
```

Any minimal certificate with $L \ge 1$ must end in $U_1$ (making $n'$ odd), because ending in $U_0$ gives $n'' = n'/2 < n'$ satisfying $T^{L-1}(n'') = T^j(n)$ with half the slope and no larger threshold. Because the search explores every non-dead-leaf branch within this exact bound on $a$, it is exhaustive over all single uniform affine coalescence certificates with $0 \le j \le k$ and any finite backward length $L \ge 0$. (**Caveat:** like `sieve_mod_2k(k)`, this classifies each residue class using a single certificate of depth $j \le k$, rather than taking unions of distinct certificates splitting at depth $k + 1$.)

#### 3. Contraction, Slope-1 Translations, and Strong Induction
- **Contraction ($A < Q$):** $n' < n \iff (Q - A) n > B \iff n > \max(0, \lfloor B / (Q - A) \rfloor)$.
- **Slope-1 Translation ($A = Q$ and $B < 0$):** By unique factorization, $2^L 3^m = 2^j 3^b \implies L = j$ and $b = m$, so every slope-1 translation lies strictly inside Regime `B(k)` (independent of `mod 3^r`). Here $n' = n + B/Q < n$ for all $n \ge 1$ (`cutoff = 0`). The case $A = Q, B = 0$ (trivial backtracking $n' = n$) is strictly excluded.
- **Soundness:** For every $n > \mathrm{threshold}$ in a pruned class, $1 \le n' < n$ and $T^j(n) = T^L(n')$. Assuming by strong induction that all integers in $[1, n-1]$ converge to $1$, $n'$ reaches $1$ in some finite number of Terras steps $s$. If $s \ge L$, $T^j(n) = T^L(n')$ also reaches $1$; if $s < L$, $T^j(n) = T^{L-s}(1)$ lies in the closed orbit of $1$ under $T$, which is $`\{1, 2\}`$ and also reaches $1$. Thus convergence of $n$ follows without circularity. (**Distinction:** Regime `A(k)` certifies a finite stopping time $T^j(n) < n$ directly, whereas `B`, `C`, `BC`, and `D` certify inductive convergence assuming all $1 \le m < n$ converge.)

#### 4. Dead-Leaf Floor for Pure Preimage Sieving (`j = 0`)
For any integer $n$ with $3 \mid n$, $2^a n \equiv 0 \pmod 3$ for every $a \ge 0$, so $U_1$ is never applicable (`is_dead_leaf(n)` in `src/collatz_lab/tree/inverse.py`). Consequently, no multiple of $3$ can ever be eliminated at $j = 0$, enforcing the hard lower bound

```math
S_{\mathrm{pre}}(r) \ge \frac{1}{3} \qquad \forall\, r \ge 1.
```

---

## Track 2 (`H003-a`) & Track 3 (`H003-b`) `[OPEN]` / `[EMPIRICAL]`

#### H003-a: Five-Regime Elimination Decomposition
Across $k \in [1, 16]$, $r \in [0, 8]$, and coupled pairs $`M = 2^k \cdot 3^r \le 2^{16} = 65\,536`$, we decompose exact surviving fractions $S_A(k)$, $S_B(k)$, $`S_{\mathrm{pre}}(r)`$, $S_C(k, r)$, $`S_{BC}(k, r)`$, and $S_D(k, r)$, predicting:
1. Regime `B(k)` achieves a strict non-zero reduction over `A(k)` for every $k \ge 6$ at identical modulus $2^k$.
2. In `pre(r)`, major jumps occur at $r = 1$ ($2/3$) and $r = 2$ ($5/9$), with rapid saturation toward $1/3$ for $r \ge 3$.
3. Coupled Regime `D(k, r)` eliminates genuinely extra classes beyond `BC(k, r)` (including rescuing multiples of $3$ once $j \ge 1$ leaves the dead-leaf residue), but this pure coupling gain is small relative to `B` and `C`.

- **Falsification Criteria (`H003-a`):** Refuted in part (1) if `B(k)` eliminates zero additional classes over `A(k)` for $k \ge 6$, or in part (3) if `D` yields zero extra classes beyond `BC`, or conversely achieves more than a $10\%$ relative surviving reduction over `BC` across the measured grid.

#### H003-b: Dual-Metric Pareto Frontier
We extract exact Pareto frontiers using `fractions.Fraction` under:
1. **Single-Table Modulus Budget ($M = 2^k \cdot 3^r$):** Effective table size in bits $\log_2 M = k + r \log_2 3$. We predict that small $`r \in \{1, 2\}`$ strictly dominate $r = 0$ on the frontier up to some finite optimum $r^{\ast}(M)$, after which larger $r$ suffer diminishing returns compared to adding bits to $k$.
2. **Factored Two-Bitset Budget ($2^k + 3^r$):** Comparing two separate bitsets (`C` and `BC`) against a single table (`A` and `B`).

- **Falsification Criteria (`H003-b`):** Refuted if $r = 0$ (`A` or `B`) dominates the entire single-modulus Pareto frontier for $`M \le 65\,536`$, or if the Pareto-optimal $r^{\ast}(M)$ grows monotonically without saturation across the measured range.
