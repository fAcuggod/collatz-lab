# H006 — Complex Cauchy Spectral Radius, Universal $`L^2`$ Norm Barriers & Hostile-Family Resonance

- **Hypothesis ID:** `H006` (`H006_complex_cauchy_spectrum`)
- **Status:** `CLOSED` (Track 1 `PROVEN`; Track 2 `SUPPORTED_EMPIRICALLY` / `OPEN` asymptotic resonance)
- **Track:** Track A (Full Track) + zero-dependency Rust sparse Krylov/Hessenberg QR crate (`native/crates/h006-spectrum`) + pure Lean 4 (`Init`-only) verification (`formal/CollatzLab/H006Spectrum.lean`)
- **Research Front:** Direct spectral analysis of the complex Cauchy-twisted transfer operator $`A_{\theta, \phi}`$ on $`V_0`$, bypassing phase-forgetting majorants $`Q^{\ast}`$

---

## Stage 0 — Literature & Proof-Barrier Extraction

| Study / Front | Core Method | Proven Frontier | Exact Proof Barrier (Where Progress Stalls) |
| :--- | :--- | :--- | :--- |
| **`H005` (`collatz-lab`)** | Permuted Fourier basis + 2-step $`Q^{\ast}`$ + 2-adic escape | Uniform $`d \le \exp(C\sqrt{k})`$ survival; matching $`1/\log d`$ barrier for $`Q^{\ast}`$ `[PROVEN]` | Theorem 2 proved no phase-forgetting majorant can surpass $`\exp(C\sqrt{k})`$; `H005-b` primes ($`p \le 503`$) left hostile families untested. |
| **Haagerup–Larsen / Free Unitary Operators** | Brown measure of weighted sum $`(1-\theta) U_0 + \theta U_1`$ | Bulk spectral radius $`\sqrt{(1-\theta)^2 + \theta^2} \approx 0.730948`$ at $`\theta = 1/\log_2 3`$ `[PROVEN]` | Exact only for freely independent Haar unitaries; finite deterministic maps mod $d$ can create resonance outliers. |
| **Bourgain–Gamburd (2008) / Varjú (2012)** | $`L^2`$-flattening + sum-product in affine groups | Uniform spectral gap at $`\phi = 0`$ on primes under Diophantine conditions `[PROVEN]` | Breaks at composite prime powers $`p^e`$ and Cauchy twists $`e^{-i\phi}`$, and relies on small-order subgroup exclusions. |
| **Tao (2019)** | Log-density Fourier / Syracuse transfer mod $`3^r`$ | Almost all Collatz orbits attain sub-bounded values `[PROVEN]` | Controls log-density typical orbits ($`\gcd(d, 6) = 3^r`$) rather than coprime cycle-denominator moduli $`d \mid (2^k - a^m)`$. |

**Honest Goal of `H006`:**
1. Prove **four exact, elementary structural and barrier theorems (`[PROVEN]`)** directly on the **complex** Cauchy operator $`M_{\theta, \phi}\big\rvert_{V_0}`$ without dropping phases into $`Q^{\ast}`$:
   - **Theorem 1:** Universal complex $`L^2`$ non-normality barrier proving $`\|(M_{\theta, \phi}\big\rvert_{V_0})^n\|_2 \ge 1 - \varepsilon`$ for $`n = O(\log d)`$ across **all** odd $d$ and **all** $`\phi`$.
   - **Theorem 2:** Exact complex phase-sum congruence along arbitrary parity words $w$, tying Fourier diagonal paths to $`C_a(\mathrm{rev}(w))`$.
   - **Theorem 3:** Exact Hilbert–Schmidt bulk identity $`(1-\theta)^2 + \theta^2`$, exact multi-step $`\phi`$-independence for $`t < \mathrm{ord}_p(a)`$, and 2-adic injectivity killing off-diagonal collisions whenever $`a^t \le p`$.
   - **Theorem 4:** Exact orthogonal $`p`$-adic valuation and $`H_d`$-coset invariant block decomposition $`V_0 = \bigoplus W_{\mathrm{prim}}(d/g)`$.
2. Run a matrix-free sparse complex Krylov / Hessenberg QR adversarial falsification test (`H006-b`) up to $`d \le 5.08 \times 10^6`$ across four hostile families (generic/control primes, Mersenne & small-order primes, prime powers $`p^e`$, and cycle denominators $`D_a(k, m) = 2^k - a^m`$) to determine whether $`\sup_d \rho_{\mathrm{cauchy}}(\theta; d) < 1`$ survives or encounters a new genuine barrier.

---

## 1. Track 1 — Exact Spectral & Algebraic Theorems (`[PROVEN]`)

Fix odd $`a \ge 3`$, density $`\theta \in (0, 1)`$, twist $`\phi \in [0, 2\pi)`$, and odd $`d \ge 3`$ with $`\gcd(d, 2a) = 1`$. Let $`T_0(x) = 2^{-1} x \bmod d`$ and $`T_1(x) = 2^{-1}(a x + 1) \bmod d`$ be the two affine Terras branch permutations on $`\mathbb{Z}/d\mathbb{Z}`$, with unitary shift operators $`P_0, P_1`$ on $`\mathbb{C}^d`$ acting on standard basis vectors by $`P_i e_x = e_{T_i(x)}`$, and let $`M_{\theta, \phi} = (1-\theta) P_0 + \theta e^{i\phi} P_1`$. On the zero-mean subspace $`V_0 = \{u \in \mathbb{C}^d : \sum_{x=0}^{d-1} u_x = 0\}`$ with $`\omega = e^{2\pi i / d}`$ and orthonormal character basis $`\chi_z(x) = d^{-1/2} \omega^{z x}`$ ($`z \in (\mathbb{Z}/d\mathbb{Z}) \setminus \{0\}`$), the transpose $`A_{\theta, \phi} := (M_{\theta, \phi}^{\ast}\big\rvert_{V_0})^{\mathsf{T}}`$ of the adjoint $`M_{\theta, \phi}^{\ast}\big\rvert_{V_0} = (1-\theta) P_0^{\ast} + \theta e^{-i\phi} P_1^{\ast}`$ acts explicitly by the sparse complex operator:

```math
(A_{\theta, \phi} v)(z) = (1 - \theta)\, v(2^{-1} z \bmod d) + \theta e^{-i\phi} \omega^{2^{-1} z}\, v(2^{-1} a z \bmod d).
```

Because $`A_{\theta, \phi}`$ is the matrix transpose of $`M_{\theta, \phi}^{\ast}\big\rvert_{V_0}`$ in an orthonormal basis (hence unitarily equivalent to the complex conjugate $`\overline{M_{\theta, \phi}\big\rvert_{V_0}}`$), it has the exact same eigenvalues (up to conjugation), singular values, $`L^2`$ operator norms $`\|A_{\theta, \phi}^n\|_2 = \|(M_{\theta, \phi}\big\rvert_{V_0})^n\|_2`$, Hilbert–Schmidt norms, and spectral radius $`\rho(A_{\theta, \phi}) = \rho(M_{\theta, \phi}\big\rvert_{V_0})`$.

### Theorem 1 — Universal Complex $`L^2`$ Non-Normality & $`1/\log d`$ Norm Barrier (`[PROVEN]`)

**Statement:** For **every** odd $`d \ge 3`$ with $`\gcd(d, 2a) = 1`$, every $`\theta \in (0, 1)`$, every $`\phi \in [0, 2\pi)`$, every integer $`K \ge 2`$, every $`\delta \in (0, 1)`$, and every integer $`n \ge 1`$ satisfying $`2^n a^{K n} \le \delta d / n`$:

```math
\|(M_{\theta, \phi}\big|_{V_0})^n\|_2 \ge \sqrt{1 - \frac{1}{K}}\,\big(1 - \pi \delta\big).
```

**Proof:** Set $`R = K n`$ and define the complex wavepacket $`v_0 \in \mathbb{C}^{d-1}`$ supported on $`\{a^r \bmod d : 0 \le r < R\}`$ by

```math
v_0[z] = R^{-1/2} \sum_{r=0}^{R-1} e^{i r \phi} \mathbf{1}_{z \equiv a^r \pmod{d}}.
```

Because $`1 = a^0 < a^1 < \dots < a^{R-1} < 2^n a^R \le \delta d / n < d`$, the $R$ residues $`a^r \bmod d`$ are pairwise distinct non-zero elements in $`[1, d - 1]`$, so $`v_0 \in V_0`$ and $`\|v_0\|_2 = 1`$. Expand $`A_{\theta, \phi}^n v_0`$ at each interior target frequency $`z = 2^n a^r \bmod d`$ ($`0 \le r < R - n`$). A path $`(w_1, \dots, w_n) \in \{0, 1\}^n`$ of weight $s$ transports frequency backwards from $`z_0 = 2^n a^r`$ via $`z_t = 2^{n - t} a^{r + s_t}`$ ($`0 \le s_t \le t \le n`$), landing at $`a^{r + s} \in [1, d - 1]`$ because $`r + s < R`$.

At every step $`1 \le t \le n`$ with $`w_t = 1`$, the intermediate integer $`z_{t-1} = 2^{n - t + 1} a^{r + s_{t-1}}`$ is even ($`t \le n`$, so at the final step $`t = n`$, $`z_{n-1} = 2 a^{r + s_{n-1}}`$), hence $`2^{-1} z_{t-1} \bmod d = 2^{n - t} a^{r + s_{t-1}} \le 2^{n - 1} a^{R - 1} < \delta d / (2 n)`$. Hence the accumulated Fourier phase $`\alpha(w) = \frac{2\pi}{d} \sum_{w_t = 1} (2^{-1} z_{t-1} \bmod d)`$ satisfies $`0 \le \alpha(w) < n \cdot \frac{2\pi}{d} \cdot \frac{\delta d}{2 n} = \pi \delta`$, giving $`\lvert e^{i \alpha(w)} - 1 \rvert \le \alpha(w) < \pi \delta`$. Simultaneously, the Cauchy twist $`e^{-i s \phi}`$ cancels $`v_0[a^{r+s}] = R^{-1/2} e^{i(r+s)\phi}`$ identically into $`R^{-1/2} e^{i r \phi}`$, and the binomial weights sum to $`\sum_{w} (1-\theta)^{n-s} \theta^s = 1`$. By the triangle inequality,

```math
|(A_{\theta, \phi}^n v_0)[2^n a^r]| \ge R^{-1/2} (1 - \pi \delta) \qquad (0 \le r < R - n).
```

Because the $`R - n = (1 - 1/K) R`$ targets $`2^n a^r \le 2^n a^{R-1} < d`$ are pairwise distinct, summing their squared moduli gives $`\|A_{\theta, \phi}^n v_0\|_2^2 \ge (1 - 1/K)(1 - \pi\delta)^2`$. $`\blacksquare`$

**Implication:** Even for the **true complex operator** $`M_{\theta, \phi}\big\rvert_{V_0}`$ (without passing to $`Q^{\ast}`$), fixing any $`\varepsilon \in (0, 1)`$ and taking fixed $`K \ge 2`$ and $`\delta > 0`$ with $`\sqrt{1 - 1/K}(1 - \pi \delta) \ge 1 - \varepsilon`$ keeps $`\|(M_{\theta, \phi}\big\rvert_{V_0})^n\|_2 \ge 1 - \varepsilon`$ all the way up to $`n = c(\varepsilon) \log d`$, and taking $`n`$-th roots gives the per-step norm rate $`\|(M_{\theta, \phi}\big\rvert_{V_0})^n\|_2^{1/n} \ge 1 - O(1/\log d)`$ at $`n = \Theta(\log d)`$. Therefore, any proof breaking the subexponential barrier $`d \le \exp(C\sqrt{k})`$ via $`M_{\theta, \phi}`$ **cannot** rely solely on $`O(\log d)`$-step $`L^2`$ operator-norm contraction.

---

### Theorem 2 — Exact Complex Phase-Sum Congruence (`[PROVEN]`)

**Statement:** Let $`w = (w_0, \dots, w_{k-1}) \in \{0, 1\}^k`$ have weight $m$, prefix weights $`s_t = \sum_{j=0}^{t-1} w_j`$, and reversed word $`v = \mathrm{rev}(w)`$. Along any anchor $`z_0 \in (\mathbb{Z}/d\mathbb{Z}) \setminus \{0\}`$ with trajectory $`z_t \equiv 2^{-t} a^{s_t} z_0 \pmod{d}`$ ($`0 \le t \le k`$), the phase numerator satisfies the **exact natural-number identity**

```math
\sum_{\substack{0 \le t < k \\ w_t = 1}} 2^{k - 1 - t} a^{s_t} = C_a(\mathrm{rev}(w)) \qquad (\text{in } \mathbb{N}),
```

where $`C_a(v) = \sum_{j=0}^{k-1} v_j 2^j a^{\sum_{i > j} v_i}`$. Multiplying by $`z_0 \cdot 2^{-k}`$ yields $`\sum_{w_t = 1} 2^{-1} z_t \equiv z_0 \cdot 2^{-k} C_a(\mathrm{rev}(w)) \pmod{d}`$. Consequently, when $`d \mid (2^k - a^m)`$, extracting the weight-$`m`$ Fourier mode gives

```math
\frac{1}{2\pi} \int_0^{2\pi} e^{i m \phi} (A_{\theta, \phi}^k)_{z_0, z_0}\, d\phi = (1 - \theta)^{k - m} \theta^m \sum_{\lvert v \rvert = m} \omega^{z_0 \cdot 2^{-k} C_a(v)}.
```

**Proof:** Map $`j = k - 1 - t`$, so $`v_j = w_{k - 1 - j}`$. Then $`s_t = \sum_{r=0}^{t-1} w_r = \sum_{i = k - t}^{k-1} v_i = \sum_{i > j} v_i`$, matching $`C_a(v)`$ term by term in $`\mathbb{N}`$. Reduction mod $d$ yields $`z_0 \cdot 2^{-k} C_a(v) \equiv \sum_{w_t = 1} 2^{-1} (2^{-t} a^{s_t} z_0) = \sum_{w_t = 1} 2^{-1} z_t \pmod{d}`$, and $`2^k \equiv a^m \pmod{d}`$ ensures $`z_k \equiv 2^{-k} a^m z_0 \equiv z_0 \pmod{d}`$ for every weight-$`m`$ word. $`\blacksquare`$

---

### Theorem 3 — Exact Hilbert–Schmidt Bulk Law, Multi-Step Phase Independence & Injectivity (`[PROVEN]`)

Using $`P_0, P_1`$ defined above, for $`u \in \{0, 1\}^t`$ define the word permutation $`P_u = P_{u_{t-1}} \cdots P_{u_0}`$.

1. **Exact 1-Step Bulk Identity:** Whenever $`\gcd(d, 2a(a - 1)) = 1`$ (automatic when $`a = 3`$ and $`\gcd(d, 6) = 1`$), $`U = P_0^{\ast} P_1`$ sends $`x \mapsto a x + 1 \pmod{d}`$, whose unique fixed point $`x_0 \equiv -(a - 1)^{-1} \pmod{d}`$ gives $`\mathrm{Tr}(P_0^{\ast} P_1) = 1`$ and hence $`\mathrm{Tr}_{V_0}(P_0^{\ast} P_1) = 0`$. Therefore, for **every** $`\phi \in [0, 2\pi)`$:

```math
\frac{1}{d - 1}\,\|M_{\theta, \phi}\big|_{V_0}\|_{\mathrm{HS}}^2 = (1 - \theta)^2 + \theta^2, \qquad \left(\frac{1}{d - 1} \sum_{j=1}^{d-1} \lvert \lambda_j(M_{\theta, \phi}\big|_{V_0}) \rvert^2\right)^{1/2} \le \sqrt{(1 - \theta)^2 + \theta^2}.
```

At $`\theta = 1/\log_2 3`$, $`\sqrt{(1-\theta)^2 + \theta^2} \approx 0.730948`$, explaining the exact Haagerup–Larsen bulk clustering observed across generic primes, Mersenne primes, and primitive prime powers.

2. **Exact Multi-Step Phase Independence & Collision Energy:** For any prime $p$ with $`\gcd(p, 2a) = 1`$ and any integer $`1 \le t < \mathrm{ord}_p(a)`$, if $`u, v \in \{0, 1\}^t`$ have distinct weights $`\lvert u \rvert \neq \lvert v \rvert`$, then $`P_u^{\ast} P_v`$ acts as $`x \mapsto a^{\lvert v \rvert - \lvert u \rvert} x + b \pmod{p}`$. Since $`0 < \lvert \lvert v \rvert - \lvert u \rvert \rvert < \mathrm{ord}_p(a)`$, $`a^{\lvert v \rvert - \lvert u \rvert} \not\equiv 1 \pmod{p}`$, so $`P_u^{\ast} P_v`$ has a unique fixed point on $`\mathbb{Z}/p\mathbb{Z}`$ and $`\mathrm{Tr}_{V_0}(P_u^{\ast} P_v) = 0`$. Consequently, $`\|(M_{\theta, \phi}\big\rvert_{V_0})^t\|_{\mathrm{HS}}^2`$ is **strictly independent of $`\phi`$** for all $`t < \mathrm{ord}_p(a)`$, and equals:

```math
\|(M_{\theta, \phi}\big|_{V_0})^t\|_{\mathrm{HS}}^2 = \sum_{j=0}^t (1 - \theta)^{2(t - j)} \theta^{2j} \Big(p\, E_{\mathrm{coll}}(t, j; p) - \binom{t}{j}^2\Big) = p\big((1-\theta)^2 + \theta^2\big)^t + p \sum_{j=0}^t (1-\theta)^{2(t-j)} \theta^{2j}\, \Delta E(t, j; p),
```

where $`E_{\mathrm{coll}}(t, j; p) = \#\{(u, v) : \lvert u \rvert = \lvert v \rvert = j,\, C_a(u) \equiv C_a(v) \pmod{p}\}`$ and $`\Delta E(t, j; p) = E_{\mathrm{coll}}(t, j; p) - \binom{t}{j} - \frac{1}{p}\binom{t}{j}^2`$.

3. **2-Adic Injectivity & Collision-Free Regime:** For any odd $`a \ge 3`$ and any fixed length $t$ and weight $j$, $`C_a(u) < a^t`$ and the map $`u \mapsto C_a(u)`$ is **strictly injective** in $`\mathbb{N}`$ (if $`C_a(u) = C_a(v)`$ for equal length/weight, comparing parities forces $`u_0 = v_0`$; stripping the first bit preserves equal weight and reduces to length $`t - 1`$). Whenever $`a^t \le p`$, modular reduction cannot introduce off-diagonal collisions, forcing $`E_{\mathrm{coll}}(t, j; p) = \binom{t}{j}`$ and therefore

```math
\|(M_{\theta, \phi}\big|_{V_0})^t\|_{\mathrm{HS}}^2 = p\big((1-\theta)^2 + \theta^2\big)^t - \sum_{j=0}^t (1-\theta)^{2(t-j)} \theta^{2j} \binom{t}{j}^2 < p\big((1-\theta)^2 + \theta^2\big)^t.
```

---

### Theorem 4 — Orthogonal Divisor-Stratification & $`H_d`$-Coset Block Decomposition (`[PROVEN]`)

**Statement:** For every odd $`d \ge 3`$ with $`\gcd(d, 2a) = 1`$, both frequency transitions $`z \mapsto 2^{-1} z \bmod d`$ and $`z \mapsto 2^{-1} a z \bmod d`$ preserve $`\gcd(z, d)`$ and preserve every multiplicative coset $`c H_m \subset (\mathbb{Z}/m\mathbb{Z})^\times`$ of $`H_m = \langle 2, a \rangle \le (\mathbb{Z}/m\mathbb{Z})^\times`$. Consequently, $`A_{\theta, \phi}`$ splits orthogonally into invariant subspaces (specializing to $`p`$-adic valuation stratification when $`d = p^e`$):

```math
V_0(\mathbb{Z}/d\mathbb{Z}) = \bigoplus_{\substack{g \mid d \\ g < d}} W_{\mathrm{prim}}(d / g), \qquad W_{\mathrm{prim}}(m) = \bigoplus_{c H_m} W_{c H_m},
```

where $`W_{\mathrm{prim}}(m) = \mathrm{span}\{\chi_{z} : \gcd(z, d) = d/m\}`$ is unitarily equivalent to the primitive subspace of modulus $m$. Therefore $`\rho_{\mathrm{cauchy}}(\theta; d) = \max_{m \mid d, m > 1} \rho_{\mathrm{prim}}(\theta; m)`$, and for every prime power $`d = p^e`$:

```math
\rho_{\mathrm{cauchy}}(\theta; p^e) = \max_{1 \le r \le e} \rho_{\mathrm{prim}}(\theta; p^r).
```

---

## 2. Track 2 — Hostile-Family Falsification Suite (`H006-b`, `[OPEN]`)

- **Core Empirical Question:** Does the true complex spectral radius $`\sup_d \rho_{\mathrm{cauchy}}(\theta; d)`$ stay strictly bounded below $`1`$ across all four adversarial families, or does a specific algebraic structure drive $`\rho_{\mathrm{prim}}(\theta; d)`$ above the `0.7309` bulk ceiling?
- **Families Tested (Rust `native/crates/h006-spectrum`, restarted Arnoldi + Hessenberg QR + 320/240-step power iteration up to $`d = 5\,077\,565`$):**
  1. **Generic & local control primes:** $`p \le 1\,000\,003`$, including primes immediately adjacent to cycle denominators (`6481, 6491, 84991, 502841`).
  2. **Mersenne & small-order primes:** $`2^q - 1`$ up to $`524\,287`$, small-$`\mathrm{ord}_p(3)`$ primes (`13, 757, 1093, 3877`), and $`a = 5`$ small-subgroup prime `31`.
  3. **Prime powers $`p^e`$ (isolating $`W_{\mathrm{prim}}(p^e)`$):** $`5^1 \dots 5^8`$ (`390,625`), $`7^1 \dots 7^7`$ (`823,543`), $`11^1 \dots 11^5`$, $`13^1 \dots 13^5`$.
  4. **Cycle denominators $`D_3(k, m)`$ & $`D_5(k, m)`$ + $`H_d`$-cosets + $`\theta`$-KL sweep:** $`D_3(k, m)`$ through `(27, 17)` (`d = 5,077,565`), prime cofactors, separate coset eigenvalues $`H_d`$ vs non-identity cosets $`c H_d`$, and exact $`\theta`$-sweep testing the Kullback–Leibler ballot resonance $`\exp(-D_{\mathrm{KL}}(m/k \,\|\, \theta))`$.
- **Lean 4 Machine Check:** Formalize exact `caWord` bounds & fixed-weight injectivity, `phase_sum_eq_caWord_rev`, `affine_shift_fixed_point_unique` / `affine_fixed_point_unique`, `step_preserves_gcd_and_coset`, `wavepacket_distinct_and_small`, and axiom-free `decide` witnesses in `formal/CollatzLab/H006Spectrum.lean` (using `Init` only, zero `sorry`).
