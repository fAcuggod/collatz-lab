# H009 — Multi-Bridge Closure, Universal Quasimode No-Go & Artin–Bourgain–Konyagin Pivot

- **Hypothesis ID:** `H009` (`H009_multibridge_quasimode_nogo`)
- **Status:** `CLOSED`
- **Track:** Track A (Full Track) + zero-dependency native Rust engine (`native/crates/h009-multibridge`) + pure Lean 4 (`Init`-only) verification (`formal/CollatzLab/H009MultiBridge.lean`)
- **Research Front:** Unconditional $`O(1/\log d)`$ unit-circle quasimode no-go across all $`d > 1296`$ with $`\gcd(d, 6) = 1`$, canonical multi-bridge smooth closure $`S_{\mathrm{multi}}(k)`$ algebraic/gauge/injectivity laws (`[PROVEN]`), crossover spectral survival at $`24 \le k \le 100`$, and the Artin / Bourgain–Konyagin torus wrap-scale pivot diagnostic (`[OPEN]`)

---

## Stage 0 — Literature, Proof-Barrier Extraction & 5-Criteria Control Gate

| Study / Front | Core Technique | Strongest Proven Bound (`[PROVEN]`) | Exact Proof Barrier on `H009` |
| :--- | :--- | :--- | :--- |
| **Trefethen & Embree (2005)** ([DOI](https://doi.org/10.1515/9780691213101)) | Pseudospectra $`\lVert (zI - A)^{-1} \rVert > 1/\varepsilon`$ & Kreiss resolvent perturbation | Quantifies spectral sensitivity under bounded perturbations | Non-normality lets $`\lVert (\lambda I - A_{RR})^{-1}\rVert`$ blow up outside $`\sigma(A_{RR})`$, defeating norm-only Rouché/Neumann separation of $`K_B(\lambda)`$. |
| **Griesemer & Hasler (2008)** ([arXiv](https://arxiv.org/abs/0704.3244)) | Smooth Feshbach–Schur map $`F_P(H)`$ for non-self-adjoint partitions | Exact isospectrality $`0 \in \sigma(H) \iff 0 \in \sigma(F_P(H))`$ under bounded complement resolvent | Exact Schur complement loses contraction once $`\rho(A_{BB}) \to 1`$ meets the $`R_k`$ Griffiths floor (`~0.79–0.83`). |
| **Coste & Zhu (2021)** ([arXiv](https://arxiv.org/abs/1907.05603)) / **Tao (2013)** ([arXiv](https://arxiv.org/abs/1012.4818)) | Weinstein–Aronszajn determinant + Rouché / Bauer–Fike for bounded-rank spikes | Locates outlier eigenvalues outside circular/bulk support for bounded-rank random spikes | Coupling between $`S_{\mathrm{multi}}`$ and $`R'`$ is deterministic and high-rank across parallel smooth bridges, breaking freeness. |
| **Dencker, Sjöstrand & Zworski (2004)** ([arXiv](https://arxiv.org/abs/math/0301242)) / **Datchev–Dyatlov–Zworski (2014)** ([arXiv](https://arxiv.org/abs/1411.5398)) | Non-normal $`O(1/\log d)`$ quasimodes & lower resolvent bounds | Localized quasimodes imply resolvent blow-up on the unit circle | Every modulus with $`\gcd(d, 6) = 1`$ admits a trivial $`O(1/\log d)`$ tent quasimode (Theorem 1), so quasimode bounds alone cannot distinguish $`2^k - 3^m`$. |
| **Eberhard & Varjú (2021)** ([arXiv](https://arxiv.org/abs/2003.08117)) / **Tao (2019)** ([arXiv](https://arxiv.org/abs/1909.03562)) | Self-similar entropy + modular Fourier bounds; Syracuse transfer | Exact mixing $`(c+o(1))\log_2 q`$ for almost all odd $q$; log-density-1 Collatz descent | Excludes sparse structured moduli $`d_k = 2^k - 3^{m_k}`$ (`2^k == 3^{m_k} mod d_k`) and $`\phi \neq 0`$ complex twists. |
| **Bourgain (2005)** ([DOI](https://doi.org/10.1007/bf02807410)) / **Bourgain & Konyagin (2003)** ([DOI](https://doi.org/10.1016/S1631-073X(03)00281-4)) | Sum-product exponential sum bounds over subgroups in $`\mathbb{Z}_q^{\times}`$ | Power-saving cancellation whenever $`\lvert H \rvert > q^\delta`$ across prime factors | Abelian $`H_d = \langle 2, 3 \rangle \bmod d_k`$ lacks uniform lower bounds on $`\mathrm{ord}_p(2)`$ for factors $`p \mid d_k`$ without Baker/Artin breakthroughs. |

**Stage 1 Adversarial Screening & 5-Criteria Control Gate:** Following `research/WORKFLOW.md`, `adversarial-critic` audited `H009` prior to execution and fixed all boundary conditions: (1) correcting the $`\log_2 6`$ factor of `2` in Theorem 1 so $`6^{2L} < d`$; (2) defining canonical $`S_{\mathrm{multi}}(k)`$ (`c = 3..c_k`) explicitly and restricting `H`-grading to collision-free subsets; (3) replacing blind short $`O(k)`$ collar checks (proved blind up to radius $`m_k`$ by Theorem 2(e)) with non-Dirichlet random-bath rewiring and the global Artin torus wrap scale $`W_{\mathrm{torus}} = \lvert H_{d_k}\rvert / k`$; (4) calibrating $`k \le 23`$ on $`H_{d_k}`$ (accounting for $`-1 \notin H_{d_k}`$ on `k = 12, 15, 17..22`), pushing main spectral sweeps to $`24 \le k \le 100`$, matching right/left Arnoldi roots via shifted inverse iteration, and using 12-base deterministic Miller–Rabin + `u128` Pollard-rho for `ord_p(2)`.

---

## 1. Track 1 — Exact Quasimode No-Go & Multi-Bridge Theorems (`[PROVEN]`)

### Theorem 1 — Universal Unit-Circle Quasimode & $`\Omega(\log d)`$ Resolvent Blow-Up (`[PROVEN]`)

Fix any integer $`d > 1296`$ with $`\gcd(d, 6) = 1`$, any integer $`L \ge 2`$ satisfying $`6^{2L} < d`$ (for asymptotic scaling, $`L = \lfloor (\log_2 d - 2\log_2\log_2 d) / (2\log_2 6) \rfloor`$), any $`\theta \in [0, 1]`$, $`\phi \in [0, 2\pi)`$, and $`\alpha \in [0, 2\pi)`$. Let $`T_L(x) := \min(x, 2L - x)`$ on $`0 \le x \le 2L`$ (`0` outside), and define the 2D separable tent vector $`\psi \in \mathbb{C}^{W_{\mathrm{prim}}(d)}`$ supported on $`Q_L := \{2^u 3^w : 1 \le u, w \le 2L - 1\}`$ by:

```math
\psi(2^u 3^w) := T_L(u) \, T_L(w) \, e^{i(\alpha u + \phi w)} \qquad (1 \le u, w \le 2L - 1).
```

Under the transfer operator convention $`(A_{\theta, \phi} x)_z = (1 - \theta) x(2^{-1} z) + \theta e^{-i\phi} \alpha(z) x(3 \cdot 2^{-1} z)`$ with $`\alpha(z) = \exp(2\pi i ((2^{-1} z) \bmod d) / d)`$:

1. **(Injectivity & Zero Modular Wrapping):** Distinct pairs $`(u, w) \in [0, 2L]^2`$ satisfy $`1 \le 2^u 3^w \le 6^{2L} < d`$ and map injectively into $`W_{\mathrm{prim}}(d)`$. Every vertex $z$ for which $`2^{-1} z \in \mathrm{supp}(\psi)`$ or $`3 \cdot 2^{-1} z \in \mathrm{supp}(\psi)`$ has $`z = 2^u 3^w`$ with $`2 \le u \le 2L`$ and $`0 \le w \le 2L - 1`$, hence $`z \le 6^{2L}/3 < d/3`$ is an even integer with $`(2^{-1}z)\bmod d = z/2`$ and $`\alpha(z) = e^{i\pi z/d}`$.
2. **(Exact Tent Norm & Difference Identities):** For every $`L \ge 1`$, $`3 \sum_{x=0}^{2L} T_L(x)^2 = 2L^3 + L`$ and $`\sum_{x=1}^{2L} (T_L(x-1) - T_L(x))^2 = 2L`$, yielding exact squared norm $`\lVert \psi \rVert_2^2 = ((2L^3 + L)/3)^2`$.
3. **(Unconditional $`O(1/\log d)`$ Residual Bound):** Writing $`\alpha(z) = 1 + (e^{i\pi z/d} - 1)`$ where $`\lvert e^{i\pi z/d} - 1 \rvert \le \pi 6^{2L} / (3d)`$ on active rows and factoring the flat lattice difference via $`(T_L(u-1)T_L(w+1) - T_L(u)T_L(w)) = (T_L(u-1)-T_L(u))T_L(w) + T_L(u-1)(T_L(w+1)-T_L(w))`$,

```math
\frac{\lVert (A_{\theta, \phi} - e^{-i\alpha} I) \psi \rVert_2}{\lVert \psi \rVert_2} \le (1 + \theta)\sqrt{\frac{6}{2L^2 + 1}} + \frac{\pi \theta \, 6^{2L}}{3 d} = O\!\Big(\frac{1}{\log d}\Big).
```

**Corollary (Elimination of Bare Quasimode Proofs):** For every modulus $d$ with $`\gcd(d, 6) = 1`$, $`\sup_{\lvert z \rvert = 1} \lVert (zI - A_{\theta, \phi})^{-1} \rVert_2 = \Omega(\log d)`$, including generic primes where $`\rho(A) \approx r_{\mathrm{HS}} = 0.730948`$. Consequently, no norm-only Kreiss or $`O(1/\log d)`$ quasimode estimate can distinguish $`2^k - 3^m`$ from generic moduli.

---

### Theorem 2 — Multi-Bridge Closure, Dyadic Shadows, Mirror Symmetry, Graded Gauge & Linear Injectivity Radius (`[PROVEN]`)

For loose Collatz denominators $`d_k := 2^k - 3^{m_k}`$ ($`m_k = \lfloor k/\log_2 3\rfloor - 1`$, $`k \ge 12`$), set $`c_{\min}(k) := \min\{c \ge 1 : 2^{k-c} < d_k/5 \text{ and } 3^{m_k-c} < d_k/5\}`$ and $`c_k := \lceil \log_2(9k/2) \rceil \le m_k`$. Define the smooth triangle $`S_0(k) := \{2^u 3^w \in \mathbb{Z}_{>0} : 2^u 3^w < d_k / 5\}`$, bridge vertices $`b_j^{(c)} := 2^{-j} 3^{m_k - c + j} \bmod d_k`$ ($`0 \le j \le c`$), and canonical multi-bridge closure:

```math
S_{\mathrm{multi}}(k) := S_0(k) \cup \big\{ b_j^{(c)} : c_{\min}(k) \le c \le c_k,\; 1 \le j \le c - 1 \big\} \subset H_{d_k}.
```

The following five structural laws hold for all $`k \ge 12`$:

1. **(Dyadic Bridge-Shadow Law):** Adjacent bridge families satisfy $`b_j^{(c+1)} \equiv 2^{-1} b_{j-1}^{(c)} \pmod{d_k}`$ for all $`1 \le j \le c + 1`$, coupling adjacent bridges by exact 0-step Collatz edges.
2. **(Odd-Residue $`\pi`$-Flip Parity Law):** For any $`1 \le z < d_k`$, $`2 \cdot ((2^{-1} z) \bmod d_k) = z`$ when $z$ is even and $`z + d_k`$ when $z$ is odd. Therefore $`\alpha(z) = (-1)^{z \bmod 2} e^{i\pi z/d_k}`$, so applying a 0-step flips the outgoing 1-step phase by $`-1`$ if and only if $`\mathrm{step}_0(z)`$ is odd.
3. **(Conjugate Mirror Law):** The involution $`z \mapsto d_k - z`$ preserves $`\mathrm{step}_0`$ and $`\mathrm{step}_1`$ while conjugating $`\alpha(d_k - z) = \overline{\alpha(z)}`$, mapping $`A_{-U}(\phi)`$ to $`\overline{A_{+U}(-\phi)}`$. Whenever $`A_{+U}(\phi)`$ is spectrally $`\phi`$-invariant, $`\rho(A_{-U}(\phi)) = \rho(A_{+U}(\phi))`$.
4. **(Graded Gauge $`\phi`$-Invariance):** In inverse-2 coordinates $`z \equiv 2^{-a} 3^b \pmod{d_k}`$, the integer potential $`h(a, b) := m_k a - k b`$ obeys $`h(a + k, b + m_k) = h(a, b)`$, $`h(a + 1, b) - h(a, b) = m_k`$, and $`h(a + 1, b + 1) - h(a, b) = m_k - k`$. On any subset $`U \subset H_{d_k}`$ admitting a globally consistent potential $`h : U \to \mathbb{Z}`$ satisfying those step increments on all internal edges of $U$, the diagonal unitary $`D_\phi(z) := \exp(-i\phi\, h(z) / k)`$ satisfies $`D_\phi^{-1} A_U(\phi) D_\phi = e^{-i\phi m_k / k} A_U(0)`$, making the entire spectrum of $`A_U(\phi)`$ strictly independent of $`\phi`$.
5. **(Linear in $`k`$ Cylinder Injectivity Radius):** Every non-principal relation $`2^a 3^b \equiv 1 \pmod{d_k}`$ with $`(a, b) \notin \mathbb{Z}(k, -m_k)`$ satisfies $`\lvert a \rvert + \lvert b \rvert \ge m_k + 1`$. Indeed: (i) if $`a, b \ge 0`$ and $`0 < a + b \le m_k`$, then $`1 < 2^a 3^b \le 3^{m_k} < 2^{k-1} < d_k`$; (ii) if $`a > 0, y > 0`$ with $`a < k`$ and $`y \le m_k`$, then both $`2^a < d_k`$ and $`3^y < d_k`$ (except $`2^{k-1} > d_k`$ is impossible since $`d_k > 2^{k-1}`$), so $`2^a \equiv 3^y \pmod{d_k}`$ would force $`2^a = 3^y`$, impossible by unique factorization. Consequently, local $`O(k)`$-diameter neighborhoods cannot observe $`\mathrm{ord}_p(2)`$ or $`\mathrm{ord}_p(3)`$ breaks.

---

## 2. Track 2 — Open Crossover, Calibration & Artin Pivot Tests (`[OPEN]`)

- **Component A (Calibration at $`k = 12..23`$ ONLY):** Compute exact principal-coset metrics on $`H_{d_k}`$ for loose $`k = 12..23`$: `h_order`, `neg_one_in_h`, `s_multi_size`, `s_pm_size`, `h_breaks_s_multi`, `rho_h_phi0`, `rho_h_max_phi`, `phi_dispersion` (`16` phases), `rho_s_multi`, `rho_h_minus_s_multi`, and `rho_h_minus_s_pm`.
  - **Falsification A:** Dominance of $`S_{\pm} := S_{\mathrm{multi}} \cup (-S_{\mathrm{multi}})`$ in the sub-crossover regime is refuted if $`\rho(H_{d_k} \setminus S_{\pm}) > 0.795`$ across loose $`k = 18..23`$.
- **Component B (Crossover Regime $`k \in \{24, 30, 36, 42, 48, 54, 60, 72, 84, 100\}`$):**
  - On canonical $`S_{\mathrm{multi}}(k)`$ (`u128`), test `h_breaks == 0`, measure `rho_true`, `rho_randbr` (`5` seeds), `rho_cohbr`, and matched dominant right/left eigenpairs $`(u_S, w_S)`$ on the exact same eigenvalue via shifted inverse iteration (computing `r_leak`, `l_leak`, and bi-orthogonal `kappa_S`).
  - For $`k \in \{24, 30, 36, 42, 48, 60, 72\}`$ and BFS shells $`L \in \{0, 1, 2\}`$, compare Dirichlet `rho_dirichlet` against **Unitary Random-Bath Rewiring** (`3` seeds preserving exact row $`\ell^1`$ sum `(1 - theta) + theta = 1` across boundary edges).
  - **Falsification B:** Destructive dyadic bridge interference is refuted if `rho_true` fails to stay strictly below `rho_cohbr` for all $`k \ge 24`$; survival past the `~0.79` Griffiths floor is refuted if `rho_rand_bath_mean` drops below `0.85` at $`k \ge 48`$.
- **Component C (Global Artin / Bourgain–Konyagin Torus Wrap Scale $`k = 12..72`$ + bounded $`74..100`$):**
  - Using 12-base deterministic Miller–Rabin and bounded `u128` Pollard-rho, compute the exact prime-power factorization of $`d_k`$ and $`p - 1`$, exact $`\lvert H_{d_k} \rvert`$, $`\min_{p \mid d_k} \mathrm{ord}_p(2)`$, $`\eta := \lvert H_{d_k} \rvert / \varphi(d_k)`$, and torus wrap ratio $`W_{\mathrm{torus}}(d_k) := \lvert H_{d_k} \rvert / k`$.
  - **Go / Pivot Criterion C:** Cross-correlate `W_torus` and `eta` against `phi_dispersion` and `rho(H) - rho(S_multi)` on $`k = 12..23`$, and inspect Artin compression across $`k = 12..72`$ to determine whether non-diagonal $`R'`$-cancellation/wrapping is governed by irregular $`\mathrm{ord}_p(2)`$ factors (flagging the Bourgain–Konyagin barrier for documentation and pivot after `H009`) or remains smooth for an analytic `H010` attack.

---

## 3. Primitive Collatz Compass

If $`S_{\mathrm{multi}}(k)`$ survives coupling to $`R'`$ with $`\rho \to 1`$, spectral contraction methods on $`V_0`$ fail globally and cannot exclude large cycles satisfying $`C(v) \equiv 0 \pmod{d_k}`$; if $`R'`$-cancellation locks $`\rho \le 1 - \varepsilon`$ while staying above $`r_{\mathrm{HS}} = 0.730948 > 1/2`$, the exponential count factor $`2^k \rho^k \to \infty`$ still leaves $`N_0(k, m; d_k)`$ undecided without controlling $`\mathrm{ord}_p(2)`$ across factors of $`2^k - 3^m`$.
