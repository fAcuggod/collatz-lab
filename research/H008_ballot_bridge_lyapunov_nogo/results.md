# H008 Results: Single-Bridge Ballot Spectrum, Diagonal Lyapunov No-Go & Griffiths Cylinder Scaling

**Status:** `CLOSED`  
**Tracks:** Track 1 (`H008` Theorems 1–3, pure Lean 4 `H008BallotBridge.lean` + exact Python/Rust verification, `[PROVEN]`) and Track 2 (`H008-a` Feshbach–Schur $`R`$-coupling on $`D_3(k, m)`$; `H008-b` primitive synthetic $`(k, -m)`$-cylinder Griffiths scaling, `[EMPIRICAL]` / `[REFUTED]` / `[OPEN]`)  
**Primary Artifacts:**
- Specification: `research/H008_ballot_bridge_lyapunov_nogo/HYPOTHESIS.md`
- Python oracle cross-checks & figure driver: `research/H008_ballot_bridge_lyapunov_nogo/experiment.py`, `research/H008_ballot_bridge_lyapunov_nogo/test_experiment.py`
- Rust ballot-bridge & Griffiths cylinder engine: `native/crates/h008-ballot-bridge/src/{lib.rs,main.rs}`
- Machine outputs: `research/H008_ballot_bridge_lyapunov_nogo/native_results.json`, `research/H008_ballot_bridge_lyapunov_nogo/results_summary.json`
- Figure: `research/H008_ballot_bridge_lyapunov_nogo/figures/h008_ballot_bridge_and_griffiths.png`
- Lean 4 formalization: `formal/CollatzLab/H008BallotBridge.lean` (Module 7 in `formal/README.md`)

---

## Executive Summary & Central Implication (`H_id`)

**Does resolving `H008` prove or refute our central hypothesis ($`\sup_{(k,m)} \rho_{\mathrm{prim}}(D_3(k,m)) < 1`$)?**  
`H008` **unconditionally refutes** the diagonal $`S(\delta) \oplus M(\delta)`$ Lyapunov strategy (`[PROVEN]`), **confirms** Griffiths finite-volume cylinder localization at the `~0.79` topological floor (`H008-b`), and **narrows** the remaining open gap to non-diagonal $`R`$-interference on $`D_3(k, m)`$ (`[OPEN]`):

1. **Track 1 (`[PROVEN]`): Single-Bridge Limit $`1`$ & Universal Diagonal Lyapunov No-Go.**
   - **Theorem 1 (Exact Single-Bridge Spectrum $`\rho(A_{BB}) \to 1`$):** Along the infinite loose denominator family $`d_k = 2^k - 3^{m_k}`$ ($`m_k = \lfloor k / \log_2 3 \rfloor - 1`$, zero Baker's theorem), the sink-free single-bridge suboperator $`A_{BB}(\alpha, \phi)`$ has exact characteristic polynomial $`\lambda^{\lvert B_k \rvert - k}(\lambda^k - \mu_k)`$, with $`\rho(A_{BB}) = \lvert \mu_k \rvert^{1/k}`$ completely **invariant** under $`\phi \in [0, 2\pi)`$ and arbitrary unit-modulus phases outside $`B_0(k) \setminus \{v_\ast\}`$ (`max_eig_dp_diff = 1.78e-15`, `max_phi_bridge_invariance_diff = 2.55e-15` across $`k = 12..24`$). By Raney's lemma and the $`< \pi/3`$ diamond phase bound, exact DP yields $`\rho(A_{BB}) = 0.482553`$ (`k=12`), `0.737483` (`k=24`), `0.849115` (`k=50`), `0.912218` (`k=100`), and **`0.949159`** at `k = 200` (Raney proven lower bound **`0.934073`**).
   - **Theorem 2 (Universal Diagonal Lyapunov Refutation):** For **every** $`p \in [1, \infty]`$ and **every** positive diagonal weight $`w`$, $`\lVert A_{\theta_3, \phi}(\alpha) \rVert_{p, w} \ge \lVert A_{BB}(\alpha, \phi) \rVert_{p, w|_{B_k}} \ge \rho(A_{BB}) \to 1`$. Thus **no diagonal $`S \oplus M`$ weighted Lyapunov proof can bound $`\sup \rho_{\mathrm{prim}} < 1`$**; any valid proof below $`1`$ must be genuinely non-diagonal and exploit destructive coupling from the complement $`R_k`$.
   - **Theorem 3 (1-Step Annealed Second Moment vs. Quenched Excess):** Proved identically $`\mathbb{E}_\alpha[\lVert A(\alpha) v \rVert_2^2] = r_{\mathrm{HS}}^2 \lVert v \rVert_2^2`$ (`exact_err = 2.22e-16` at $`d = 781`$, $`r_{\mathrm{HS}}^2 = 0.534285`$), isolating the `0.7309 -> 0.785+` jump as a strictly quenched finite-volume effect.

2. **Track 2 (`H008-a` & `H008-b`) Causal & Asymptotic Verdicts (`[EMPIRICAL]` / `[REFUTED]` / `[OPEN]`):**
   - **`H008-a` Finite $`k`$ Complement Dominance ($`k = 12..27`$):** Removing the single bridge $`B_k`$ leaves `rho(A_RR)` (`480` steps, `f32` for $`d > 100\text{k}`$) tracking `rho_full` tightly on loose $`k \ge 18`$ (mean **`0.8079`** vs. **`0.8083`**, while `rho_abb` averages **`0.6783`**), and $`R`$-coupling $`\cos\alpha_R`$ alternates sign in `[-0.2135, +0.1923]` (and `-0.1154` on tight `D3(27,17)`), **refuting** monotonic constructive $`R`$-reinforcement at $`k \le 27`$. At $`k \le 27`$, `S_smooth(1/5)` retains `44%–71%` of eigenvector mass via parallel shifted smooth paths inside $`R_k`$, while $`A_{BB}`$ only overtakes `~0.83` near $`k \approx 45\text{–}50`$.
   - **`H008-b` Griffiths Cylinders Explain the `~0.785` Floor (and Why Collatz Exceeds It):** On zero-Collatz primitive synthetic $`(k, -m)`$-cylinders (`shortest_relation_len == k`), increasing volume $`N \in [1009, 3{,}000{,}017]`$ at fixed $`k`$ **unambiguously climbs** (`(16,9)`: **`0.7321 -> 0.8045`**; `(21,13)`: **`0.7328 -> 0.7956`**), confirming finite-volume Griffiths rare regions. Along realistic sizes matched to $`\lvert D_3(k, m) \rvert`$ (`k = 11..23`), synthetic cylinders saturate at **`0.7376..0.7919`** (`k >= 18` mean **`0.7859`**, `top200` `0.933–0.999` vs. generic prime controls `0.7259`), reproducing `H007`'s `rand_all` (`0.7819`) while falling short of true Collatz (`0.8276–0.8297`).

---

## 1. Track 1 (`[PROVEN]`): Exact Computations & Lean 4 Formalization

### 1.1 Exact $`A_{BB}`$ DP Scaling (`k = 12..200`) & Cross-Checks

| $`k`$ | $`m_k`$ | Bridge $`c_k`$ | $`\gamma_k`$ | Valid Ballot Paths $`\lvert \mathcal{B}_{k, c_k} \rvert`$ | Ratio $`\lvert \mathcal{B} \rvert / \text{Raney}`$ | Proven Raney LB | Exact DP $`\rho(A_{BB})`$ |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `12` | `6` | `6` | `0.8220` | `1` | `6.00x` | `0.392295` | `0.482553` |
| `16` | `9` | `7` | `0.6997` | `27` | `6.75x` | `0.521091` | `0.613139` |
| `20` | `11` | `7` | `0.8311` | `448` | `8.15x` | `0.584999` | `0.672591` |
| `24` | `14` | `7` | `0.7149` | `9,022` | `7.89x` | `0.657419` | `0.737483` |
| `40` | `24` | `8` | `0.7431` | `179,198,281` | `9.54x` | `0.760591` | `0.818774` |
| `50` | `30` | `8` | `0.8171` | `127,871,963,817` | `10.45x` | `0.799029` | `0.849115` |
| `65` | `40` | `9` | `0.6705` | `1,033,853,708,586,234` | `10.39x` | `0.833946` | `0.873788` |
| `100` | `62` | `9` | `0.6990` | `7.260e24` | `10.93x` | `0.884513` | `0.912218` |
| `150` | `93` | `10` | `0.8349` | `7.950e38` | `13.22x` | `0.914837` | `0.935030` |
| `200` | `125` | `10` | `0.7283` | `8.649e52` | `12.32x` | `0.934073` | **`0.949159`** |

- **Rust–Python Parity (Components A & B):** Exact `rho_abb` matched across all `12 / 12` loose moduli (`max_diff = 4.94e-11`); `D3(12,6)=3367` sparse power matched Rust (`diff_full = 2.50e-4`, `diff_arr = 6.02e-9`); `D3(16,9)=45853` matched (`diff_full = 2.88e-4`). For Component B, exact Python SplitMix64 on `1009 x 1009` `(16, 9)` matched Rust across all `3` seeds (`max_synth_1009_seed_diff = 4.37e-11`) and exact dense `np.linalg.eigvals` (`eig_diff = 5.59e-4`).
- **Invariant $`H_d`$ Feshbach–Schur $`K_B(\lambda)`$ & Diagonal Lyapunov Checks:** Restricting to the identity coset $`H_d`$ (`dim = 350` at `781`; `dim = 216` at `3367`), dominant eigenvalues sit strictly separated from $`A_{RR}`$ (`0.018575` on `781`, `0.015768` on `3367`) with `mass_b = 0.0998` and `0.1618`, and $`K_B(\lambda)`$ attains $`\min_j \lvert \mu_j(K_B(\lambda)) - \lambda \rvert = 1.04 \times 10^{-13}`$ and $`1.61 \times 10^{-13}`$. Positive diagonal weights across $`\ell^1, \ell^2, \ell^\infty`$ satisfied $`\lVert D_w A D_w^{-1} \rVert_p \ge \lVert D_{w_B} A_{BB} D_{w_B}^{-1} \rVert_p \ge \rho(A_{BB})`$ across all `6 / 6` checks.

### 1.2 Pure Lean 4 Formalization (`formal/CollatzLab/H008BallotBridge.lean`)

- **Compiled Status:** `lake --dir formal build` succeeded (`18` jobs, `0` errors, `0` warnings, `Init`-only, zero `Classical.choice`, zero `sorry`/`axiom`/`native_decide`/`unsafe`).
- **Proven Theorems & `#print axioms`:** `loose_denom_bounds`, `ballot_diamond_even_and_small`, `pow2_mul_pow3_inj`, `bridge_disjoint_pow2_pow3`, `bridge_pairwise_disjoint`, `step0_bridge_eq` (`[propext]`), `step0_bridge_no_shortcut_B0`, `step0_bridge_no_shortcut_bridge`, `step0_vstar_no_shortcut`, `ballot_bridge_disjoint_and_no_shortcuts` (covering `j = 0..c - 1`), `raney_cyclic_rotation`, and `raney_ballot_lower_bound` (strictly `[propext, Quot.sound]`), plus axiom-free (`[]`) `decide` witnesses `witness_h008_d3367_loose` (`D3(12,6)=3367`) and `witness_h008_d45853_loose` (`D3(16,9)=45853`) checking bounds, diamond phase budgets, `step0` `j = 0..c - 1` exclusion, and Raney counts.

---

## 2. Track 2 (`[EMPIRICAL]` / `[REFUTED]` / `[OPEN]`): Feshbach–Schur & Griffiths Data

### 2.1 Component A — Ballot-Bridge vs. Complement $`A_{RR}`$ (`29` Records)

(Note: on `D3(12,6)=3367`, the full-space dominant eigenvector sits on a coset outside $`H_d`$ with `mass_b = 0.0`, so `cos_alpha_r` is reported as `null` / `—` rather than normalizing residual noise; `rho_arr` runs `480` steps matching `rho_full` using `f32` for $`d > 100\text{k}`$.)

| Family | Label | $`d`$ | $`c_k`$ | $`\rho(A_{BB})`$ | $`\rho_{\mathrm{full}}`$ | $`\rho(A_{RR})`$ | $`\cos\alpha_R`$ | $`\lVert v_B \rVert_2^2`$ | $`S_{\mathrm{smooth}}(1/5)`$ Mass |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `control` | `p=6481` | `6,481` | — | — | `0.718773` | — | — | — | `0.0080` |
| `control` | `p=84991` | `84,991` | — | — | `0.725357` | — | — | — | `0.0000` |
| `control` | `p=502841` | `502,841` | — | — | `0.722094` | — | — | — | `0.0000` |
| `loose` | `D3(12,6)=3367` | `3,367` | `6` | `0.482553` | `0.745039` | `0.745039` | — | `0.0000` | `0.3965` |
| `loose` | `D3(16,9)=45853` | `45,853` | `7` | `0.613139` | `0.779277` | `0.778850` | `+0.1241` | `0.1813` | `0.5537` |
| `loose` | `D3(18,10)=203095` | `203,095` | `7` | `0.646140` | `0.797106` | `0.796881` | `-0.2135` | `0.1211` | `0.3034` |
| `loose` | `D3(19,10)=465239` | `465,239` | `7` | `0.638411` | `0.786745` | `0.786460` | `+0.1923` | `0.3229` | `0.6545` |
| `loose` | `D3(21,12)=1565711` | `1,565,711` | `7` | `0.700031` | `0.820899` | `0.821046` | `+0.1655` | `0.1120` | `0.3281` |
| `loose` | `D3(23,13)=6794285` | `6,794,285` | `7` | `0.718177` | `0.827585` | `0.826725` | `+0.0959` | `0.1909` | `0.4445` |
| `tight` | `D3(16,10)=6487` | `6,487` | `9` | `0.577148` | `0.789100` | `0.788561` | `+0.0841` | `0.0691` | `0.6002` |
| `tight` | `D3(21,13)=502829` | `502,829` | `9` | `0.674010` | `0.810546` | `0.810193` | `+0.1281` | `0.0364` | `0.2605` |
| `tight` | `D3(24,15)=2428309` | `2,428,309` | `9` | `0.714018` | `0.829732` | `0.829732` | `+0.2412` | `0.0994` | `0.7117` |
| `tight` | `D3(27,17)=5077565` | `5,077,565` | `12` | `0.682295` | `0.802738` | `0.802390` | `-0.1154` | `0.0169` | `0.0858` |

### 2.2 Component B — Zero-Collatz Primitive Synthetic Cylinders (`12` Fixed $`k`$ + `14` Orbit-Matched)

- **Fixed $`k`$ Volume Climb (`sr == k` across all `12` runs):** `(16, 9)` climbs `0.732132` (`N=1009`) -> `0.764753` (`50021`) -> `0.797142` (`300007`) -> **`0.804539`** (`3000017`, `+0.0724`); `(21, 13)` climbs `0.732847` (`1009`) -> `0.772809` (`50021`) -> `0.791642` (`1000003`) -> **`0.795592`** (`3000017`, `+0.0627`).
- **Orbit-Matched $`N \sim \lvert D_3(k, m) \rvert`$ vs. Generic Primes:** Across all `11` coprime pairs up to `N = 3,605,633` (`(23,14)`), synthetic cylinders saturate strictly in **`[0.7376, 0.7919]`** (`k >= 18` mean **`0.7859`**, `top200` `0.9332–0.9990`, matching `H007` `rand_all = 0.7819`), whereas generic controls (`N = 6491, 84991, 502841`, `sr in {65, 278, 377}`) stay flat at mean **`0.7259`** (`top200` dropping `0.6191 -> 0.2501`).
- **Redirection to `H009` (`[OPEN]`):** `H008` proves single-bridge $`\rho(A_{BB}) \to 1`$, leaving open how multi-bridge shifted smooth paths inside $`R_k`$ and non-diagonal destructive Feshbach–Schur $`R`$-cancellation behave at $`k \ge 35\text{–}50`$ where $`\rho(A_{BB}) > 0.85`$ overtakes the `~0.79` Griffiths cylinder floor.

---

## 3. Stage 4 Adversarial Critic Audit & Resolutions

| Finding | Severity | Resolution Applied |
| :--- | :--- | :--- |
| Unmatched `$` at `HYPOTHESIS.md:51` + minor MathJax | `MAJOR` / `MINOR` | Fixed `HYPOTHESIS.md:51,114`, `results.md:26,78`, and `formal/README.md:135` ($`v_{\ast}`$); verified `0` linter issues. |
| Stale `rho(A_BB)` 6-digit table values in `results.md` | `MAJOR` | Re-extracted all values verbatim from `native_results.json` (`0.638411`, `0.718177`, etc.). |
| Spurious `cos_alpha_r` on coset-decoupled `3367` | `MAJOR` | Guarded `cos_alpha_r` in `lib.rs` with `mass_b < 1e-8` returning `None` (`null`), plus unit test `test_cos_alpha_r_null_when_vb_zero`. |
| Missing `step0(v_*)` (`j = 0`) no-shortcut proof | `MAJOR` | Added `step0_vstar_no_shortcut` & generalized Lean theorems (`H008BallotBridge.lean`) and Python `experiment.py` to `j = 0..c - 1`. |
| Tautological `N = 1009` check in `test_experiment.py` | `MAJOR` | Built exact Python SplitMix64 + dense `1009 x 1009` `eigvals` cross-check (`seed_diff = 4.37e-11`, `eig_diff = 5.59e-4`). |
| `rho_arr` step count & spec precision notes | `MINOR` | Matched `steps_arr = 480`, documented `f32` precision, aligned `HYPOTHESIS.md:107` to $`N \sim \lvert D_3 \rvert`$, tightened Lean docstrings & `results.md:49`. |

---

## 4. Reproducibility Commands Executed

```bash
cargo test --manifest-path native/Cargo.toml --release --quiet
# 10/10 unit tests passed in h008-ballot-bridge (47 total across 7 crates)

cargo run --manifest-path native/Cargo.toml --release --bin h008-ballot-bridge -- \
  --threads 8 --json research/H008_ballot_bridge_lyapunov_nogo/native_results.json
# Elapsed: 387.476s (387.463s internal), peak RSS: 1,061,240 KiB (1.0121 GiB), A=29, B_fixed=12, B_orbit=14

MPLCONFIGDIR=/tmp/matplotlib PYTHONPATH=src python3 research/H008_ballot_bridge_lyapunov_nogo/experiment.py
MPLCONFIGDIR=/tmp/matplotlib PYTHONPATH=src python3 research/H008_ballot_bridge_lyapunov_nogo/test_experiment.py -q
# Ran 12 tests in 20.226s — OK

~/.elan/bin/lake --dir formal build
# Build completed successfully (18 jobs, 0 warnings)
```

![H008 Single-Bridge Ballot Spectrum and Griffiths Scaling](figures/h008_ballot_bridge_and_griffiths.png)
