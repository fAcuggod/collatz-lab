# Research Roadmap & Barrier Registry — `collatz-lab`

Hybrid 1–3 month plan combining high-scale exact Rust experiments, machine-checked Lean 4 verification, and strategic expansion toward tractable open problems under [Workflow v2](WORKFLOW.md).

---

## Active Roadmap Phases

### Phase 1 — Native Rust Zero-Dependency Scaling (`H003` → `H002`)
1. **`H003` Scaling (`ACTIVE` — `native/crates/h003-sieve`):**
   - Exact ternary preimage sieve `pre(r)` via binary ballot words + Plateau Theorem up to `r = 20` ($`3^{20} = 3\,486\,784\,401`$ classes).
   - Parallel exact binary sieves `A(k)` and `B(k)` up to `k = 24` ($`2^{24} = 16\,777\,216`$ classes) + bottom-up lookahead pruning ($`\Delta \in \{1, 2, 4\}`$) + exact `u128` extended Pareto frontier ($`M \le 2^{24}`$).
   - Single-thread wall-clock CPU benchmark over `100,000,000` integers (`ns/int`, L1/L2 cache behavior, `const % 3^r` vs `dyn % 3^r`, short-circuited `BC` vs monolithic `BC_flat`).
2. **`H002` Scaling (`NEXT` — `native/crates/h002-cycles`):**
   - Replace integer DP with packed `u64[]` boolean bitsets for obstruction detection ($`N_0(k, m; d) = 0`$) up to composite moduli `10^5–10^6`, plus CRT multi-prime exact DP and orbit reduction via $`H_d`$.
3. **`H001` Scaling (`OPTIONAL`):**
   - `64`-bit / `128`-bit random Syracuse glide sampling (`ctz` + block jumps) to eliminate small-integer upward orbit merging (`~60%` at 18 bits).

### Phase 2 — Two-Phase Lean 4 Formalization (`formal/`)
1. **Pure Lean 4 Pilot (`Init` / `Std`, `omega`, `decide`):** Install `elan` and formalize without `sorry` the core Track 1 theorems of `H003` (strong-induction soundness, `{1, 2}` short-orbit closure, $`b \le m + r`$ precision, $`j = 0`$ dead-leaf floor $1/3$, and the `pre(r)` Plateau Theorem) plus cyclic divisibility lemmas from `H002`.
2. **Mathlib Integration (On Demand):** Pull cached Mathlib only when a target theorem requires localized rings $`\mathbb{Z}_{(2d)}`$, transfer-matrix traces, or analytic bounds.

### Phase 3 — New Fronts & Generalized Affine Maps (`collatz-lab`)
- **`H004` (Front 4 — Full Track):** Geometry of the inverse Syracuse tree ($`m \mapsto 4m + 1`$), dead-leaf boundaries, and reachability/branching statistics.
- **Generalized `3n + c` & `5n + 1` Maps:** Reuse `native/crates/collatz-core` and `H002`/`H003` machinery on maps with known positive non-trivial cycles and distinct heuristic drift rates.

### Phase 4 — Parallel Open-Problem Line (Separate Repository)
- Open a dedicated, clean repository targeting well-scoped problems from *Erdős Problems* (elementary number theory / additive combinatorics), pairing exact Python/Rust witness search with Lean 4 formal certification.

---

## Literature Milestones & Barrier Registry

| Study / Front | Core Method | Proven Frontier | Exact Proof Barrier (Where Progress Stalls) |
| :--- | :--- | :--- | :--- |
| **Terras (1976) / Everett (1977)** | Parity-vector bijection $`\bmod\ 2^k`$ | Stopping-time density $`\to 0`$ `[PROVEN]` | Measure-zero exceptions (density $0$) do not exclude infinite or divergent orbits ($`2^k - 1`$ survives all $k$). |
| **Steiner (1977) / Simons–de Weger (2005) / Hercher (2023)** | Baker's linear forms in logarithms + CF of $`\log_2 3`$ | No non-trivial positive cycles with $`q \le 91`$ ascent blocks `[PROVEN]` | Exponential growth of Baker bounds requires ever tighter lower bounds on $`n_{\min}`$ as $q$ grows. |
| **Tao (2019)** | Log-density Fourier / Syracuse transfer on $`\mathbb{Z}/3^r\mathbb{Z}`$ | Almost all orbits attain sub-bounded values (any $`f(n) \to \infty`$) `[PROVEN]` | Cannot control individual orbits or rule out sparse infinite trajectories or gigantic cycles. |
| **Oliveira e Silva (1999) / Bařina (2020, 2025)** | High-bit `mod 2^k` tables, `ctz`, path coalescence & `mod 3^r` | Convergence verified up to $`2^{71}`$ (`2025`) `[EMPIRICAL]` | Exhaustive computation scales exponentially in bit-width even with $`O(N)`$ lookup tricks; cannot prove $`\forall n`$. |
| **Chung–Diaconis–Graham (1987) / Hildebrand (2009)** | Fourier bounds on $`\mathbb{Z}/p\mathbb{Z}`$ for $`X_{n+1}=2X_n+b_n`$ | Mixing in $`\sim 1.01\text{--}1.02 \log_2 p`$ for almost all $p$ `[PROVEN]` | Exceptional moduli ($`2^k - 1`$, small $`\mathrm{ord}_p(2)`$) collapse to $`\Theta(k \log k)`$ via low-frequency localization. |
| **Eberhard–Varjú (2021)** | Self-similar entropy + modular Fourier bounds | Exact mixing constant for $`a X_n + b_n \bmod q`$, almost all odd $q$ `[PROVEN]` | Excludes sparse structured moduli $`2^k - a^m`$ and complex twists $`\phi \neq 0`$. |
| **Bourgain–Gamburd (2008) / Bourgain–Varjú (2012) / Lindenstrauss–Varjú (2016)** | Sum-product + $`L^2`$ flattening on $`\mathrm{SL}_d(\mathbb{Z}/q\mathbb{Z})`$ | Uniform spectral gap for non-abelian projections `[PROVEN]` | Fails on 1D affine $`\mathbb{Z}/d\mathbb{Z} \rtimes H_d`$ because multiplicative subgroup $`H_d = \langle 2, 3 \rangle`$ is abelian. |
| **Bourgain (2005) / Bourgain & Konyagin (2003)** | Sum-product bounds over subgroups in $`\mathbb{Z}_q^\times`$ | Power-saving cancellation when $`\lvert H\rvert > q^\delta`$ `[PROVEN]` | Abelian $`H_d = \langle 2, 3\rangle \bmod d_k`$ lacks uniform $`\mathrm{ord}_p(2)`$ lower bounds without Artin/Baker progress. |
| **Haagerup–Larsen (2000) / Bordenave–Collins / Coste–Zhu** | $`S`$-transform Brown measure; non-backtracking & Weinstein–Aronszajn traces | Outer radius $`r_{\mathrm{HS}} = 0.730948`$, bounded-rank outlier location `[PROVEN]` | Fails under deterministic $`2^k \equiv 3^m \pmod{d}`$ high-rank parallel smooth-bridge coupling. |
| **Trefethen & Embree (2005) / Dencker–Sjöstrand–Zworski (2004)** | Non-normal pseudospectra & localized quasimode resolvent bounds | Quasimodes force large unit-circle resolvent $`\lVert (zI-A)^{-1}\rVert`$ `[PROVEN]` | Bare $`O(1/\log d)`$ tent quasimodes exist on every odd modulus ($`\gcd(d,6)=1`$) and cannot imply outliers. |
| **Derrida–Evans–Speer (1993) / Griesemer–Hasler / Dashkovskiy et al.** | Complex polymer cascades; Feshbach–Schur & ISS diagonal scaling | Three-phase tree free energy; isospectral $`K_\delta(\lambda)`$ `[PROVEN]` | Tree/diagonal bounds omit finite $`H_d`$ cylinder overlaps and blow up when embedded $`\rho(A_{BB}) \to 1`$. |
| **`H001` (`CLOSED`)** | Fuse chains $`\bmod\ 2^B`$ & barrier-matched $`\mathbb{Z}_2`$ MC | Exact bijection $`B \le 16`$; `H001-b` refuted `[PROVEN]`/`[REFUTED]` | Finite-horizon barrier conditioning mimics $`3m+1`$ bias in pure $`\mathbb{Z}_2`$; `18`-bit orbits suffer `~60%` merging. |
| **`H002` (`CLOSED`)** | Exact $`O(k \cdot m \cdot d)`$ DP, spectral trace & CRT | `(65, 41)` exact counts; CRT obstruction `(10, 6) mod 295` `[PROVEN]` | Single-prime and CRT obstructions vanish rapidly in the dense regime ($`\rho_{\mathrm{cauchy}}^k \to 0`$) once $`k \ge 27`$. |
| **`H003` (`CLOSED` + Rust Scaling + Lean 4)** | Five-regime sieve `mod 2^k · 3^r` & dual Pareto frontier | `B` saves `35.5%–40.6%` free; `BC` (`r in {1, 2}`) wins single table `[PROVEN]` | `pre(r)` saturates above `50%` (far above `1/3`); 2-adic vs 3-adic coupling beyond $`j = k`$ still leaves unpruned survival cores. |
| **`H004` (`CLOSED`)** | Modulus-independent MitM in $`O\big(\binom{k/2}{m/2}\big)`$ + Möbius double primitivity | Counts to $`k \le 53`$, 47-bit primes, `3n+c` valves, $`5n+1`$/$`7n+1`$ `[PROVEN]` | Dense modular counts survive everywhere (`0` dense obstructions); cannot rule out gigantic cycles without Archimedean bounds. |
| **`H005` (`CLOSED` + Lean 4)** | Permuted Fourier + 2-step $`Q^{\ast}`$ + rational PF envelopes | Unconditional $`N_0 > 0`$ for $`d \le \exp(C\sqrt{k})`$ (`27` moduli $`\forall k`$) `[PROVEN]` | Theorem 2 proved $`1/\log d`$ ballot barrier for $`Q^{\ast}`$; passing $`\exp(C\sqrt{k})`$ needs complex phase cancellation. |
| **`H006` (`CLOSED` + Lean 4)** | True complex operator $`A_{\theta, \phi}`$ on $`V_0`$ (Arnoldi/QR/Power) | Universal $`O(\log d)`$ $`L^2`$ barrier + exact HS/phase/coset laws `[PROVEN]` | Generic/Mersenne/prime-powers lock near `0.7309`, whereas $`D_3(k,m)`$ climbs past `0.8258` in $`H_d`$ `[OPEN]` — target of `H007`. |
| **`H007` (`CLOSED` + Lean 4)** | $`S(\delta) \oplus M(\delta)`$ split, 9-seed causal ablations & Bluestein FFT | Sharp $`\delta \le 1/(a+2)`$ $`A_{SS}`$ nilpotency, Schur $`2^{-1/n}`$, $`C_a`$ split `[PROVEN]` | `~70%` graph topology (`0.7819` random) + `~30%` $`S(1/5)`$ coherence (`0.8341`), incoherent $`M(1/5)`$; Feshbach–Schur $`R`$-coupling analyzed in `H008`. |
| **`H008` (`CLOSED` + Lean 4)** | Single-bridge $`A_{BB}`$ spectrum, Feshbach–Schur $`R`$-coupling & Griffiths cylinders | Closed-form $`A_{BB}`$ (`0.9492` at $`k=200`$, Raney LB `0.9341`), diagonal $`\ell^p`$ Lyapunov no-go, exact $`r_{\mathrm{HS}}^2 = 0.5343`$ `[PROVEN]` | Uncoupling $`B_k`$ leaves $`R`$-core `0.8079` vs `0.8083`, $`\cos \alpha_R`$ oscillates in `[-0.2135, +0.1923]`, synthetic $`N \sim \lvert D_3\rvert`$ saturates near `0.7859`; multi-bridge crossover & Artin scale resolved in `H009`. |
| **`H009` (`CLOSED` + Lean 4)** | 2D tent quasimodes, canonical $`S_{\mathrm{multi}}`$ (`u128` crossover $`k \le 100`$) & CRT Artin probe | $`O(1/\log d)`$ tent no-go ($`\gcd(d,6)=1`$), dyadic shadows, mirror symmetry, graded $`\phi`$-gauge, $`m_k + 1`$ injectivity `[PROVEN]` | $`S_{\mathrm{multi}}`$ reaches `0.9448` ($`k=100`$, $`\kappa_S \le 11.68`$, $`l_{\mathrm{leak}} \to 0.0387`$), row $`\ell^1`$ bath $`\ge 0.9068`$; `45/67` $`d_k`$ have $`\mathrm{ord}_p(2) \le 12`$ ($`\eta`$ down to `1.962e-9`), triggering Bourgain–Konyagin pivot to `H010` `[OPEN]`. |
