# Research Roadmap & Barrier Registry — `collatz-lab`

Hybrid 1–3 month plan combining high-scale exact Rust experiments, machine-checked Lean 4 verification, and strategic expansion toward tractable open problems under [Workflow v2](WORKFLOW.md).

---

## Active Roadmap Phases

### Phase 1 — Native Rust Zero-Dependency Scaling (`H003` → `H002`)
1. **`H003` Scaling (`ACTIVE` — `native/crates/h003-sieve`):**
   - Exact ternary preimage sieve `pre(r)` via binary ballot words + Plateau Theorem up to `r = 20` ($3^{20} = 3\,486\,784\,401$ classes).
   - Parallel exact binary sieves `A(k)` and `B(k)` up to `k = 24` ($2^{24} = 16\,777\,216$ classes) + bottom-up lookahead pruning ($\Delta \in \{1, 2, 4\}$) + exact `u128` extended Pareto frontier ($M \le 2^{24}$).
   - Single-thread wall-clock CPU benchmark over `100,000,000` integers (`ns/int`, L1/L2 cache behavior, `const % 3^r` vs `dyn % 3^r`, short-circuited `BC` vs monolithic `BC_flat`).
2. **`H002` Scaling (`NEXT` — `native/crates/h002-cycles`):**
   - Replace integer DP with packed `u64[]` boolean bitsets for obstruction detection ($N_0(k, m; d) = 0$) up to composite moduli `10^5–10^6`, plus CRT multi-prime exact DP and orbit reduction via $H_d$.
3. **`H001` Scaling (`OPTIONAL`):**
   - `64`-bit / `128`-bit random Syracuse glide sampling (`ctz` + block jumps) to eliminate small-integer upward orbit merging (`~60%` at 18 bits).

### Phase 2 — Two-Phase Lean 4 Formalization (`formal/`)
1. **Pure Lean 4 Pilot (`Init` / `Std`, `omega`, `decide`):** Install `elan` and formalize without `sorry` the core Track 1 theorems of `H003` (strong-induction soundness, `{1, 2}` short-orbit closure, $b \le m + r$ precision, $j = 0$ dead-leaf floor $1/3$, and the `pre(r)` Plateau Theorem) plus cyclic divisibility lemmas from `H002`.
2. **Mathlib Integration (On Demand):** Pull cached Mathlib only when a target theorem requires localized rings $\mathbb{Z}_{(2d)}$, transfer-matrix traces, or analytic bounds.

### Phase 3 — New Fronts & Generalized Affine Maps (`collatz-lab`)
- **`H004` (Front 4 — Full Track):** Geometry of the inverse Syracuse tree ($m \mapsto 4m + 1$), dead-leaf boundaries, and reachability/branching statistics.
- **Generalized `3n + c` & `5n + 1` Maps:** Reuse `native/crates/collatz-core` and `H002`/`H003` machinery on maps with known positive non-trivial cycles and distinct heuristic drift rates.

### Phase 4 — Parallel Open-Problem Line (Separate Repository)
- Open a dedicated, clean repository targeting well-scoped problems from *Erdős Problems* (elementary number theory / additive combinatorics), pairing exact Python/Rust witness search with Lean 4 formal certification.

---

## Literature Milestones & Barrier Registry

| Study / Front | Core Method | Proven Frontier | Exact Proof Barrier (Where Progress Stalls) |
| :--- | :--- | :--- | :--- |
| **Terras (1976) / Everett (1977)** | Parity-vector bijection $\bmod\ 2^k$ | Stopping-time density $\to 0$ `[PROVEN]` | Measure-zero exceptions (density $0$) do not exclude infinite or divergent orbits (`2^k - 1` survives all $k$). |
| **Steiner (1977) / Simons–de Weger (2005) / Hercher (2023)** | Baker's linear forms in logarithms + CF of $\log_2 3$ | No non-trivial positive cycles with $q \le 91$ ascent blocks `[PROVEN]` | Exponential growth of Baker bounds requires ever tighter lower bounds on $n_{\min}$ as $q$ grows. |
| **Tao (2019)** | Log-density Fourier / Syracuse transfer on $\mathbb{Z}/3^r\mathbb{Z}$ | Almost all orbits attain sub-bounded values (any $f(n) \to \infty$) `[PROVEN]` | Cannot control individual orbits or rule out sparse infinite trajectories or gigantic cycles. |
| **Oliveira e Silva (1999) / Bařina (2020, 2025)** | High-bit `mod 2^k` tables, `ctz`, path coalescence & `mod 3^r` | Convergence verified up to $2^{71}$ (`2025`) `[EMPIRICAL]` | Exhaustive computation scales exponentially in bit-width even with $O(N)$ lookup tricks; cannot prove $\forall n$. |
| **`H001` (`CLOSED`)** | Fuse chains $\bmod\ 2^B$ & barrier-matched $\mathbb{Z}_2$ MC | Exact bijection $B \le 16$; `H001-b` refuted `[PROVEN]`/`[REFUTED]` | Finite-horizon barrier conditioning mimics $3m+1$ bias in pure $\mathbb{Z}_2$; `18`-bit orbits suffer `~60%` merging. |
| **`H002` (`CLOSED`)** | Exact $O(k \cdot m \cdot d)$ DP, spectral trace & CRT | `(65, 41)` exact counts; CRT obstruction `(10, 6) mod 295` `[PROVEN]` | Single-prime and CRT obstructions vanish rapidly in the dense regime ($\rho_{\mathrm{cauchy}}^k \to 0$) once $k \ge 27$. |
| **`H003` (`CLOSED` + Rust Scaling)** | Five-regime sieve `mod 2^k · 3^r` & dual Pareto frontier | `B` saves `35.5%–40.6%` free; `BC` (`r in {1, 2}`) wins single table `[PROVEN]` | `pre(r)` saturates above `50%` (far above `1/3`); 2-adic vs 3-adic coupling beyond $j = k$ still leaves unpruned survival cores. |
