# H008 — Single-Bridge Ballot Spectrum, Diagonal Lyapunov No-Go & Griffiths Cylinder Scaling

- **Hypothesis ID:** `H008` (`H008_ballot_bridge_lyapunov_nogo`)
- **Status:** `CLOSED`
- **Track:** Track A (Full Track) + zero-dependency native Rust engine (`native/crates/h008-ballot-bridge`) + pure Lean 4 (`Init`-only) verification (`formal/CollatzLab/H008BallotBridge.lean`)
- **Research Front:** Unconditional single-bridge ballot subgraph $`A_{BB}`$ disproving diagonal weighted $`S \oplus M`$ Lyapunov norms (`[PROVEN]`), Feshbach–Schur $`R`$-coupling on $`D_3(k, m)`$, and zero-Collatz primitive synthetic $`(k, -m)`$-cylinder Griffiths localization (`[OPEN]`)

---

## Stage 0 — Literature & Proof-Barrier Extraction

| Study / Front | Core Technique | Strongest Proven Bound (`[PROVEN]`) | Exact Proof Barrier on `H008` |
| :--- | :--- | :--- | :--- |
| **Haagerup & Larsen (2000)** ([DOI](https://doi.org/10.1006/jfan.2000.3610)) / **Biane & Lehner** ([arXiv](https://arxiv.org/abs/math/9912242)) | Free probability $`S`$-transform & Brown measure of $`(1-\theta)u_0 + \theta u_1`$ | Outer spectral radius $`r_{\mathrm{HS}} = \sqrt{(1-\theta)^2 + \theta^2}`$ (`0.730948` at $`\theta_3`$) | Requires $`\ast`$-freeness; fails on finite abelian affine $`\mathbb{Z}/d\mathbb{Z} \rtimes H_d`$ with short $`O(\log d)`$ cycles $`2^k \equiv 3^m \pmod{d}`$. |
| **Bordenave & Collins** ([arXiv](https://arxiv.org/abs/1801.00876)) / **Coste & Zhu** ([arXiv](https://arxiv.org/abs/2609.18369)) | Matrix-valued non-backtracking operator + directed trace method | Strong convergence & no outliers past $`r_{\mathrm{HS}}`$ for random permutations / sparse digraphs | Independent digraphs have $`o(1)`$ short cycles; deterministic $`2^k \equiv 3^m \pmod{d}`$ locks length $k$ overlaps (`rand_all` `0.7819`). |
| **Bordenave–Caputo–Chafaï–Tikhomirov** ([arXiv](https://arxiv.org/abs/1607.05484)) / **Cook** ([arXiv](https://arxiv.org/abs/1703.05839)) | Cycle-weight truncation & anti-concentration | Circular / local spectral law without fourth moment | Requires i.i.d. entries or growing degree $`d \to \infty`$; degree $2$ correlated shift-multiplier operators sit outside this class. |
| **Feinberg & Zee** ([arXiv](https://arxiv.org/abs/cond-mat/9710040)) / **Amir–Hatano–Nelson** ([arXiv](https://arxiv.org/abs/1512.05478)) | Hermitization & 1D Lyapunov exponents | Spectral holes & delocalized rim states past Hermitian bulk | Assumes 1D banded lattice geometry rather than non-local $`\times 2, \times 3`$ Schreier wiring on $`\mathbb{Z}/d\mathbb{Z}`$. |
| **Derrida, Evans & Speer (1993)** ([DOI](https://doi.org/10.1007/BF02098482)) / **Medina-Espinosa & Moreno Flores** ([arXiv](https://arxiv.org/abs/2310.02209)) | Complex directed polymers & tree cascades | Exact three-phase free-energy convergence on trees | Tree geometry misses finite-volume $`O(\log d)`$-circumference cylinder cycle overlaps inside $`H_d`$ orbits. |
| **Griesemer & Hasler** ([arXiv](https://arxiv.org/abs/0704.3244)) / **Dashkovskiy–Rüffer–Wirth** ([arXiv](https://arxiv.org/abs/math/0506434)) | Smooth Feshbach–Schur map & diagonal small-gain ISS | Isospectral $`K_\delta(\lambda)`$; coordinate Lyapunov stability when gain $`\rho(\Gamma) < 1`$ | Entrywise small-gain norms discard complex phase interference and blow up whenever an embedded subgraph hits $`\rho \to 1`$. |
| **`H007` (`collatz-lab`)** | Sharp $`\delta \le 1/(a+2)`$ $`A_{SS}`$ nilpotency + causal phase ablations | `~70%` uplift survives `rand_all` (`0.7819`); $`M(1/5)`$ incoherent bath (`rand_m = 0.8143`) | Leaves open whether $`S \oplus M`$ admits a weighted Lyapunov norm $`< 1`$ or constructive quasimodes pushing $`\rho_{\mathrm{prim}} \to 1`$. |

**Pre-`[GATE PI]` Stage 1 Critic Screening:** Following Workflow v2, `adversarial-critic` audited `H008` prior to execution and fixed three potential blockers: (1) adding $`t - w \le k - m_k`$ in $`B_0(k)`$ so odd $`v_\star = 3^{m_k - c_k}`$ is its unique odd vertex without dead-end sinks; (2) restricting Theorem 1 and $`A_{BB}`$/$`A_{RR}`$ invariants cleanly to loose denominators $`d_k > 2^{k-1}`$ (and verified disjoint tight cases, never cofactors); and (3) enforcing strictly primitive coprime synthetic cylinders ($`\gcd(k, m) = \gcd(m, N) = 1`$, verified shortest relation length $k$) to prevent factor $`g`$ collapse.

---

## 1. Track 1 — Exact Algebraic, Spectral & Lyapunov No-Go Theorems (`[PROVEN]`)

### Theorem 1 — Single-Bridge Ballot Suboperator $`A_{BB}`$ & Asymptotic Limit $`1`$ (`[PROVEN]`)

Consider the infinite **loose** Collatz denominator sequence $`d_k := D_3(k, m_k) = 2^k - 3^{m_k}`$ with $`m_k := \lfloor k / \log_2 3 \rfloor - 1`$ for integers $`k \ge 12`$. Because $`3^{m_k} < 2^{k - 1}`$, we have unconditionally (without Baker's theorem):

```math
2^{k - 1} < d_k < 2^k, \qquad \gcd(d_k, 6) = 1, \qquad \gamma_k := \frac{d_k}{2^k} \in \Big(\frac{2}{3}, \frac{8}{9}\Big).
```

Set bridge length $`c_k := \lceil \log_2(9 k / 2) \rceil \le m_k`$, so $`z_\star := 2^{k - c_k} \le \frac{2}{9 k} 2^k < \frac{d_k}{3 k}`$. Define the sink-free **ballot diamond** $`B_0(k)`$ and **single bridge** $`\{b_1, \dots, b_{c_k - 1}\}`$ inside $`W_{\mathrm{prim}}(d_k)`$ by:

```math
B_0(k) := \big\{ 2^{k - c_k - t} 3^w : 0 \le t \le k - c_k,\; 0 \le w \le m_k - c_k,\; t - w \le k - m_k,\; 3^w \le 2^t \big\},
```

```math
b_j := 2^{-j} 3^{m_k - c_k + j} \bmod d_k \quad (1 \le j \le c_k - 1), \qquad B_k := B_0(k) \cup \{b_1, \dots, b_{c_k - 1}\}.
```

Let $`P_{B_k}`$ denote orthogonal projection onto $`B_k`$, and for any complex edge-phase assignment $`\alpha : W_{\mathrm{prim}}(d_k) \to \mathbb{C}`$ set $`A_{BB}(\alpha, \phi) := P_{B_k} A_{\theta_3, \phi}(\alpha) P_{B_k}`$, where $`\theta_3 = 1 / \log_2 3`$.

**Statement:** For every $`k \ge 12`$:
1. **(Unconditional Disjointness, Unique Odd Exit & Zero Bridge Shortcuts):**
   - Every element $`z \in B_0(k)`$ satisfies $`1 \le z \le z_\star < d_k / (3 k)`$, so $`B_0(k) \subset S(1/5) \cap H_{d_k}`$; distinct pairs $`(t, w)`$ map injectively into $`W_{\mathrm{prim}}(d_k)`$ by unique factorization; and $`v_\star := 3^{m_k - c_k}`$ is the **unique** odd integer in $`B_0(k)`$ (every $`z \in B_0(k) \setminus \{v_\star\}`$ is strictly even with $`z/2 \le d_k / (6 k)`$).
   - The bridge vertices $`b_1, \dots, b_{c_k - 1}`$ are pairwise distinct in $`W_{\mathrm{prim}}(d_k)`$, disjoint from $`B_0(k)`$, satisfy $`\text{step}_1(b_{c_k - 1}) = z_\star`$, and have **zero** `0`-step back-edges (`step0`) landing anywhere in $`B_k`$ (and zero `1`-step edges landing outside $`b_{j+1}`$ inside $`B_k`$; furthermore $`\text{step}_0(v_\star) = (d_k + v_\star)/2 > d_k / 2`$ exits $`S(1/5)`$ and misses $`B_k`$).
2. **(Closed-Form Characteristic Polynomial & Bridge-Phase Independence):**
   Suppose $`\alpha(z) = \omega^{2^{-1} z \bmod d_k}`$ on $`B_0(k) \setminus \{v_\star\}`$ and $`\lvert \alpha(z) \rvert = 1`$ on $`W_{\mathrm{prim}}(d_k) \setminus (B_0(k) \setminus \{v_\star\})`$. Because every simple directed cycle in $`B_k`$ passes through $`v_\star \to b_1 \to \dots \to b_{c_k - 1} \to z_\star`$ and takes exact length $`k`$ and weight $`m_k`$,

```math
\det\!\big(\lambda I - A_{BB}(\alpha, \phi)\big) = \lambda^{\lvert B_k \rvert - k}\big(\lambda^k - \mu_k(\alpha, \phi)\big), \qquad \lvert \mu_k(\alpha, \phi) \rvert = \theta_3^{c_k} (1 - \theta_3)^{k - m_k} \theta_3^{m_k - c_k} \Big\lvert \sum_{v \in \mathcal{B}_{k, c_k}} e^{i \Phi_{\mathrm{diam}}(v)} \Big\rvert,
```

   where $`\mathcal{B}_{k, c_k}`$ is the set of valid ballot words from $`z_\star`$ to $`v_\star`$ inside $`B_0(k)`$. Consequently, **$`\rho(A_{BB}(\alpha, \phi)) = \lvert \mu_k \rvert^{1/k}`$ is invariant under all $`\phi \in [0, 2\pi)`$ and all unit-modulus phases outside $`B_0(k) \setminus \{v_\star\}`$** (in particular, across all `rand_m` realizations in `H007`).
3. **(Raney Lower Bound & Convergence $`\rho(A_{BB}) \to 1`$):**
   Setting $`N = k - c_k`$ and $`M = m_k - c_k`$, since $`3^M < 2^N`$, Raney's cyclic rotation lemma yields $`\lvert \mathcal{B}_{k, c_k} \rvert \ge \frac{1}{N} \binom{N}{M}`$. Because every `1`-step inside $`B_0(k) \setminus \{v_\star\}`$ adds phase $`2\pi(z/2)/d_k \le \pi / (3 k)`$, summing over at most $`M < k`$ steps keeps $`0 \le \Phi_{\mathrm{diam}}(v) < \pi / 3`$, so $`\mathrm{Re}(e^{i\Phi_{\mathrm{diam}}(v)}) > 1/2`$. Therefore:

```math
\rho(A_{BB}(\alpha, \phi)) \ge \Big(\frac{\theta_3^{c_k}}{2 N} (1 - \theta_3)^{N - M} \theta_3^M \binom{N}{M}\Big)^{1/k} = 1 - O\!\Big(\frac{\log k}{k}\Big) \xrightarrow{k \to \infty} 1.
```

---

### Theorem 2 — Universal Diagonal Weighted Lyapunov No-Go (`[PROVEN]`)

Fix any $`k \ge 12`$, $`d_k = 2^k - 3^{m_k}`$, any exponent $`p \in [1, \infty]`$, any positive diagonal weight vector $`w : W_{\mathrm{prim}}(d_k) \to (0, \infty)`$, any $`\phi \in [0, 2\pi)`$, and any unit-modulus phase vector $`\alpha`$ agreeing with Collatz on $`B_0(k) \setminus \{v_\star\}`$ (including the true Collatz operator and every `rand_m` realization). Define the $`w`$-weighted $`\ell^p`$ operator norm $`\lVert T \rVert_{p, w} := \lVert D_w T D_w^{-1} \rVert_{p \to p}`$ where $`(D_w x)_z = w_z x_z`$. Because projection onto a coordinate subset cannot increase the induced $`\ell^p`$ operator norm and $`\lVert \cdot \rVert_{p \to p} \ge \rho(\cdot)`$,

```math
\lVert A_{\theta_3, \phi}(\alpha) \rVert_{p, w} \ge \lVert P_{B_k} A_{\theta_3, \phi}(\alpha) P_{B_k} \rVert_{p, w} = \lVert A_{BB}(\alpha, \phi) \rVert_{p, w|_{B_k}} \ge \rho\!\big(A_{BB}(\alpha, \phi)\big) \ge 1 - O\!\Big(\frac{\log k}{k}\Big) \xrightarrow{k \to \infty} 1.
```

**Implication:** **Every** diagonal weighted $`S \oplus M`$ Lyapunov certificate (and coordinatewise small-gain theorem) fails unconditionally on loose denominators $`D_3(k, m_k)`$ once $`k`$ is sufficiently large. Any valid proof of $`\sup_{(k, m)} \rho_{\mathrm{prim}}(D_3(k, m)) < 1`$ must be genuinely **non-diagonal**, exploiting destructive interference from the Feshbach–Schur complement $`R_k := W_{\mathrm{prim}}(d_k) \setminus B_k`$.

---

### Theorem 3 — Exact 1-Step Annealed Second-Moment Identity vs. Quenched Excess (`[PROVEN]`)

For any finite vertex set $`V`$, bijections $`g_0, g_1 : V \to V`$, density $`\theta \in (0, 1)`$, and random unit-modulus diagonal phases $`D(\alpha)`$ satisfying $`\mathbb{E}[\alpha(z)] = 0`$ and $`\lvert \alpha(z) \rvert = 1`$, every fixed vector $`v \in \mathbb{C}^V`$ satisfies identically:

```math
\mathbb{E}_\alpha\!\big[\lVert ((1 - \theta) U_0 + \theta D(\alpha) U_1) v \rVert_2^2\big] = \big((1 - \theta)^2 + \theta^2\big) \lVert v \rVert_2^2 = r_{\mathrm{HS}}^2 \lVert v \rVert_2^2.
```

Hence exceeding $`r_{\mathrm{HS}} = 0.730948`$ on random-phase digraphs is strictly a **quenched** effect where $`v(\alpha)`$ adapts to finite-volume cycle geometry.

---

## 2. Track 2 — Open Causal & Asymptotic Tests (`H008-a`, `H008-b`, `[OPEN]`)

- **Path A (`H008-a` — Feshbach–Schur $`R`$-Coupling & Smooth-Diamond Pinning):**
  - On loose $`k = 12..23`$ ($`d_k \le 6{,}794{,}285`$), tight $`k = 12..24`$ plus `D3(27,17) = 5,077,565` (with exact $`B_k`$ where disjoint; never on cofactors), and `3` controls (`6481, 84991, 502841`), compute $`\rho_{\mathrm{full}}`$, exact DP $`\rho(A_{BB})`$ (extended in Python `int` to $`k = 200`$), complement radius $`\rho(A_{RR})`$ (where $`A_{RR} = P_{R_k} A_{\theta, \phi} P_{R_k}`$), smooth diamond mass $`S_{\mathrm{smooth}}(1/5) = \{z \in W_{\mathrm{prim}}(d) : \lvert z \rvert_d = 2^u 3^w < d/5\}`$, $`B_k`$ eigenvector mass $`\lVert v_B \rVert_2^2`$, and $`R`$-coupling alignment on the dominant right eigenvector $`v = (v_B, v_R)`$:

```math
\cos\alpha_R := \frac{\mathrm{Re}\langle A_{BB} v_B,\, A_{BR} v_R \rangle}{\lVert A_{BB} v_B \rVert_2 \, \lVert A_{BR} v_R \rVert_2}, \qquad K_B(\lambda) = A_{BB} + A_{BR}(\lambda I_R - A_{RR})^{-1} A_{RB}.
```

  - **Falsification Criterion (`H008-a`):** Constructive $`R`$-reinforcement of $`A_{BB}`$ is **refuted** if $`\cos\alpha_R < -0.1`$ or $`\rho_{\mathrm{full}} < \rho(A_{BB})`$ consistently on loose $`k \ge 18`$; destructive $`R`$-cancellation is **refuted** if $`\cos\alpha_R > 0`$ and $`\rho_{\mathrm{full}} > \rho(A_{BB})`$ across all loose $`k = 12..23`$.

- **Path B (`H008-b` — Zero-Collatz Primitive Synthetic $`(k, -m)`$-Cylinder Griffiths Scaling):**
  - Construct random-phase degree-2 Cayley operators on $`\mathbb{Z}/N\mathbb{Z}`$ with shifts $`s_0 = m \bmod N`$, $`s_1 = -(k - m) \bmod N`$, strictly enforcing $`\gcd(k, m) = 1`$, $`\gcd(m, N) = 1`$, and verifying zero shorter non-zero relations $`x s_0 + y s_1 \equiv 0 \pmod{N}`$ with $`\lvert x \rvert + \lvert y \rvert < k`$.
  - Sweep (i) fixed coprime $`(16, 9)`$ and $`(21, 13)`$ across primes $`N \in \{1009, 6491, 50021, 300007, 1000003, 3000017\}`$ (`3` seeds fused at $`\phi = 0`$), and (ii) `11` coprime pairs $`(k, m)`$ ($`k = 11..23`$) at primes $`N`$ matched to $`\lvert D_3(k, m) \rvert`$ (`<= 3.7M`) plus `3` generic long-relation controls, measuring $`\rho_{\mathrm{synth}}`$, IPR, and `top200` localization mass.
  - **Falsification Criterion (`H008-b`):** Fixed $k$ Griffiths volume growth is **refuted** if $`\rho_{\mathrm{synth}}(N)`$ fails to climb by $`> 0.02`$ from $`N = 1009`$ to $`3{,}000{,}017`$; orbit-matched random-phase saturation is **refuted** if coprime synthetic cylinders matched to $`\lvert D_3(k, m) \rvert`$ exceed `0.82` for $`k \ge 18`$ without $`S`$-pinning.

---

## 3. Verdict Meaning for the Central `H005–H007` Conjecture

1. **Unconditionally Settled (`[PROVEN]`):** Theorem 2 **refutes** the diagonal $`S \oplus M`$ Lyapunov norm approach suggested in `H007` Path C: no diagonal norm can prove $`\sup \rho_{\mathrm{prim}}(D_3) < 1`$, because $`\rho(A_{BB}) \to 1`$ regardless of random phases in $`M(1/5)`$.
2. **Discriminating Mechanism (`[OPEN]`):** `H008-a` & `H008-b` isolate whether the full operator rides above $`\rho(A_{BB})`$ via constructive $`R`$-coupling (supporting $`\rho_{\mathrm{prim}} \to 1`$ along $`1 - O(\log k/k)`$) or whether $`A_{RR}`$ and $`B \leftrightarrow R`$ cross-terms absorb/cancel the leak of $`A_{BB}`$ into a sub-unitary plateau, cleanly separated from finite-volume Griffiths rare regions.
