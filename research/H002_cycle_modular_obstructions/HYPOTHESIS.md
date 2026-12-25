# H002: Exact Modular Cycle Obstructions, Spectral Decay, and CRT Independence

- **Status:** `CLOSED` (PI-approved verdict recorded in [results.md](results.md))
- **Research Front:** Front 1 — Cycles & Modular Divisibility (`(2^k - 3^m) | C(v)`)
- **Exactness Policy:** All exponents $k = \lceil m \log_2 3 \rceil$ (computed in integers via `bit_length(3^m)`), denominators $D = 2^k - 3^m$, prime factors, binomial counts $\binom{k}{m}$, residue histograms $N_r$, trace sums, and CRT ratios $R$ use exact `int` / `fractions.Fraction` arithmetic. Floating-point (`float`) and `numpy.linalg.eigvals` are restricted strictly to theoretical spectral-radius comparisons, log-scales, and plotting.

---

## Notation Convention

In `collatz_lab` (`src/collatz_lab/cycles/equation.py`), **$k$** denotes the total Terras parity-vector length and **$m$** denotes the count of odd steps ($\sum v_i = m$), yielding the exact rational cycle solution $n = C(v) / (2^k - 3^m)$. Literature on cycle lower bounds (Simons & de Weger 2005; Hercher 2023) refers to the number of ascent blocks (local minima) as $m$-cycles; to avoid notation collisions, this study denotes the number of ascent blocks by **$q$** and retains $(k, m)$ for parity-vector parameters.

---

## Stage 0 — Literature Screening & Honest Novelty Statement

- **Böhm & Sontacchi (1978) / Lagarias (1990) `[PROVEN]`:** Every non-empty parity vector $`v \in \{0, 1\}^k`$ with $m$ odd steps corresponds to a unique periodic orbit $n = C(v) / (2^k - 3^m)$ in the 2-adic localization $`\mathbb{Z}_{(2)}`$ (*Acta Arithmetica* 56, pp. 33–53).
- **Steiner (1977) `[PROVEN]`:** No non-trivial positive $1$-cycles ($q = 1$) exist.
- **Eliahou (1993) `[PROVEN]`:** Links lower bounds on cycle lengths to continued-fraction convergents of $\log_2 3$ and computational verification limits.
- **Simons & de Weger (2005) `[PROVEN]`:** Rule out non-trivial positive $q$-cycles with $1 \le q \le 68$ (*Acta Arithmetica* 117, pp. 51–70).
- **Hercher (2023) `[PROVEN]`:** Extends the exclusion bound to $q \le 91$ (*Journal of Integer Sequences*).
- **Barina `[EMPIRICAL]`:** Exhaustive convergence verification up to $2^{71}$.
- **Transfer-matrix formulations mod $d$ (`[PROVEN]`):** Expressing the Terras branches $A_0(x) = x/2$ and $A_1(x) = (3x+1)/2$ as permutations mod $d$ and extracting cycle counts via traces / DP is known in algebraic cycle literature.
- **Honest Novelty Statement:** `H002` does not compete with Baker-type bounds for positive cycles in $\mathbb{Z}^+$. Its genuine, verifiable contributions are:
  1. **Non-Archimedean Modular Certificates:** Proving $N_0(k, m; d) = 0$ for a divisor $d \mid (2^k - 3^m)$ ($m \ge 1$) rules out cycles of shape $(k, m)$ in $\mathbb{Z}$ and in the localized rational ring $`\mathbb{Z}_{(2d)} = \mathbb{Z}_{(2)} \cap \mathbb{Z}_{(d)}`$ (all rationals with denominator coprime to $2d$, which have well-defined 2-adic parity and reduction mod $d$), independently of Barina's bound or Baker's theorem. (Since $C(v) > 0$ for $m \ge 1$, upper pairs with $2^k > 3^m$ only admit positive rational cycles, not $\mathbb{Z}^-$.)
  2. **Exact Enumeration-Free Counting at Scale:** Computing exact counts $N_0(k, m; p)$ and $N_0(k, m; p_1 p_2)$ over combinatorially inaccessible spaces such as $\binom{65}{41} \approx 3.9 \times 10^{17}$ in $O(k \cdot m \cdot d)$ time with zero sampling error.
  3. **Quantitative Spectral & CRT Testing:** Testing whether empirical relative deviations decay at the saddle-point spectral rate $`\rho(M_\theta|_{V_0})`$ ($\theta = m/k \approx 1/\log_2 3$) and whether distinct prime divisors satisfy asymptotic CRT independence ($R \to 1$).

---

## Track 1 — Exact Algebraic, Trace & Cyclic Structure `[PROVEN]`

For any $k \ge 1$, $1 \le m \le k$, and positive integer $d \mid (2^k - 3^m)$ (hence $\gcd(d, 6) = 1$ since $2^k \equiv 3^m \pmod{d}$ forbids $2 \mid d$ and $3 \mid d$), define

```math
N_r(k, m; d) = \#\big\{v \in \{0, 1\}^k : \sum_{i=0}^{k-1} v_i = m,\;\; C(v) \equiv r \pmod{d}\big\}.
```

### Proof Sketches

#### 1. Translation & Trace Identity
Because $3^m \equiv 2^k \pmod{d}$, composing the Terras affine maps along $v$ gives $F_v(x) = (3^m x + C(v))/2^k \equiv x + 2^{-k} C(v) \pmod{d}$, a pure translation on $\mathbb{Z}/d\mathbb{Z}$. Hence $F_v$ has $d$ fixed points if $d \mid C(v)$ and $0$ fixed points otherwise. Summing over all words of weight $m$ yields

```math
N_0(k, m; d) = \frac{1}{d} [z^m] \mathrm{Tr}\!\big((P_0 + z P_1)^k\big), \qquad N_0(k, m; d) - \frac{1}{d}\binom{k}{m} = \frac{1}{d} [z^m] \mathrm{Tr}_{V_0}\!\big((P_0 + z P_1)^k\big),
```

where $P_0, P_1$ are the permutation matrices of $x \mapsto x/2$ and $x \mapsto (3x+1)/2 \bmod d$, and $V_0 \subset \mathbb{C}^d$ is the $(d-1)$-dimensional mean-zero orthogonal subspace.

#### 2. Exact Cyclic Divisibility ($\gcd(k, m) = 1$)
Rotating $v$ one position left, $`\sigma(v) = (v_1, \dots, v_{k-1}, v_0)`$, shifts the cycle start by one Terras step: $C(\sigma(v)) \equiv 2^{-1} C(v) \pmod{d}$ if $v_0 = 0$, and $C(\sigma(v)) \equiv 2^{-1}(3 C(v) + (2^k - 3^m)) \equiv 3 \cdot 2^{-1} C(v) \pmod{d}$ if $v_0 = 1$. Since $\gcd(d, 6) = 1$, $d \mid C(v) \iff d \mid C(\sigma(v))$. Whenever $\gcd(k, m) = 1$, every vector of weight $m$ has exact cyclic period $k$, forcing $k \mid N_0(k, m; d)$. (**Caveat:** when $\gcd(k, m) > 1$, periodic vectors have smaller orbits; e.g. $(4, 2)$ with $D = 7$ contains the two rotations of the trivial cycle `[1, 0, 1, 0]`, giving $N_0(4, 2; 7) \ge 2$ where $4 \nmid N_0$. At minimal upper pairs `k = (3**m).bit_length()` with $m \ge 3$, $k < 2m$ excludes the trivial cycle.)

#### 3. Orbit Action on Non-Zero Residues
Under cyclic rotation $\sigma$, $0 \bmod d$ is fixed, while non-zero residues $C(v) \bmod d$ move within orbits of the multiplicative subgroup $H_d = \langle 2, 3 \rangle \le (\mathbb{Z}/d\mathbb{Z})^\times$ acting on $\mathbb{Z}/d\mathbb{Z}$ (cosets of $H_d$ when $d$ is prime or $\gcd(C(v), d) = 1$). (**Note:** for a proper prime divisor $p < D$, $N_0(k, m; p) > 0$ is only a necessary condition mod $p$; for $m \ge 1$, $C(v) > 0$ always.)

---

## Track 2 & Track 3 — Spectral Decay (`H002-a`) and CRT Independence (`H002-b`) `[OPEN]` / `[EMPIRICAL]`

#### H002-a: Single-Prime Obstructions & Spectral Equidistribution
Across all minimal upper pairs `k = (3**m).bit_length()` ($m \in [2, 41]$) plus continued-fraction upper convergents and semiconvergents ($k \le 65$), and along fixed-prime relation lattices $2^k \equiv 3^m \pmod{p}$ ($`p \in \{5, 7, 11, 13, 19, 23, 29\}`$, $k \le 120$), we measure

```math
\delta(k, m; p) = \frac{\big|N_0(k, m; p) - \binom{k}{m}/p\big|}{\binom{k}{m}/p}.
```

We hypothesize that exact single-prime obstructions ($N_0(k, m; p) = 0$) occur exclusively in the sparse regime where $\binom{k}{m}/(k \cdot p)$ is small, whereas in the dense regime $\delta(k, m; p)$ decays exponentially with $k$ governed by the Cauchy contour spectral radius

```math
\rho_{\text{cauchy}} = \max_\phi \rho\!\big((1-\theta) P_0 + \theta e^{i\phi} P_1\big|_{V_0}\big), \qquad \theta = \frac{m}{k} \approx \frac{1}{\log_2 3},
```

which reduces to $`\rho_{\text{saddle}}`$ at $\phi = 0$ only when no off-axis complex saddle dominates.

#### H002-b: Composite CRT Obstructions & Prime Independence
For square-free composite divisors $d = p_1 p_2 \mid (2^k - 3^m)$ ($p_1 < p_2$, $`d \le d_{\max}`$), we compute the exact rational CRT independence ratio

```math
R(k, m; p_1, p_2) = \frac{N_0(k, m; p_1 p_2)\,\binom{k}{m}}{N_0(k, m; p_1)\, N_0(k, m; p_2)} \in \mathbb{Q}.
```

We hypothesize that genuine composite CRT obstructions ($N_0(p_1) > 0$ and $N_0(p_2) > 0$, yet $N_0(p_1 p_2) = 0$) exist in the sparse regime, whereas in the dense regime ($\binom{k}{m}/(k \cdot p_1 p_2) \ge 20$), $|R - 1|$ collapses toward $0$.

---

## Pre-Registered Falsification Criteria

1. **Track 1** is falsified if brute-force enumeration, exact DP, and affine-operator trace disagree on any tested tuple, if $k \nmid N_0(k, m; d)$ for any $(k, m)$ with $\gcd(k, m) = 1$, or if cyclic coset invariance fails.
2. **H002-a** is falsified if an exact single-prime obstruction $N_0(k, m; p) = 0$ is found in the dense regime $\binom{k}{m} / (k \cdot p) \ge 20$, or if $\delta(k, m; p)$ fails to decay with $k$ along fixed-prime relation lattices ($k \le 120$).
3. **H002-b** is falsified if persistent CRT correlation $|R(k, m; p_1, p_2) - 1| > 0.05$ occurs in the dense regime $\binom{k}{m} / (k \cdot p_1 p_2) \ge 20$.
