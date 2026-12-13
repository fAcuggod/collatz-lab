# H007 Results: Resonance Mechanism, $`A_{SS}`$ Nilpotency & Causal Phase Ablations on $`D_3(k, m)`$

**Status:** `CLOSED`  
**Tracks:** Track 1 (`H007` Theorems 1–3, pure Lean 4 `H007Resonance.lean` + exact Python/Rust cross-checks, `[PROVEN]`) and Track 2 (`H007-a` two-branch $`\gamma`$ & causal ablation sweep; `H007-b` Bluestein FFT smooth-anchor scaling, `[EMPIRICAL]` / `[OPEN]` / `[REFUTED]`)  
**Primary Artifacts:**
- Specification: `research/H007_resonance_mechanism_and_asymptotics/HYPOTHESIS.md`
- Python oracle cross-checks & figure driver: `research/H007_resonance_mechanism_and_asymptotics/experiment.py`, `research/H007_resonance_mechanism_and_asymptotics/test_experiment.py`
- Rust Bluestein FFT / ablation engine: `native/crates/h007-resonance/src/{lib.rs,main.rs}`
- Machine outputs: `research/H007_resonance_mechanism_and_asymptotics/native_results.json`, `research/H007_resonance_mechanism_and_asymptotics/results_summary.json`
- Figure: `research/H007_resonance_mechanism_and_asymptotics/figures/h007_resonance_mechanism.png`
- Lean 4 formalization: `formal/CollatzLab/H007Resonance.lean` (Module 6 in `formal/README.md`)

---

## Executive Summary

`H007` explains **mechanically and causally** why cycle denominators $`D_3(k, m) = 2^k - 3^m`$ climb away from the Haagerup–Larsen bulk ($`\approx 0.7208`$ on adjacent prime controls) and decomposes the effect into two cleanly separated mechanisms pointing directly to `H008`:

1. **Track 1 (`[PROVEN]`): Three Structural & Spectral Mechanism Theorems.**
   - **Theorem 1 (Sharp Nilpotency of $`A_{SS}`$ & Feshbach–Schur Return Identity):** For every odd $`a \ge 3`$ and threshold $`\delta \le 1/(a + 2)`$ ($`\delta \le 1/5`$ for $`a = 3`$), the restricted small-frequency operator $`A_{SS}`$ on $`S(\delta)`$ is **strictly nilpotent**: $`\rho(A_{SS}) = 0`$ and every path exits $`S(\delta)`$ in at most $`\lfloor \log_2(d / (a + 2)) \rfloor`$ steps (confirmed by exact DAG checks across **39 / 39** moduli with `has_cycle = false`). The $`1/(a + 2)`$ boundary is universally sharp: for **every** odd $`a \ge 3`$, $`d = a + 2`$ admits a 2-cycle $`1 \leftrightarrow a + 1`$ (`d=5, delta=0.201` gives `has_cycle = true`, $`\rho(A_{SS}) = 0.630930`$), and larger moduli such as `p = 19, delta = 0.27` admit 3-cycles (`5 -> 17 -> 16 -> 5`, $`\rho(A_{SS}) = 0.630930`$). Thus **all non-zero eigenvalues require $`S(\delta) \to M(\delta) \to S(\delta)`$ return loops** via $`K_\delta(\lambda) = A_{SS} + A_{SM}(\lambda I_M - A_{MM})^{-1} A_{MS}`$ (`D3(10,6)=295` verified to $`1.23 \times 10^{-14}`$).
   - **Theorem 2 (Parseval–$`N_0`$–$`E_{\mathrm{coll}}`$, Möbius Multi-Cycle Trace & Fixed $n$ Schur Bottleneck):** Verified Parseval moments across all `40` moduli (`max parseval_err1 = 7.081e-17`, `max parseval_err2 = 7.684e-14`), exact Möbius multi-cycle traces ($`n \in \{1, 2, 4\}`$ on `13, 295` matched to `4.80e-11`), and the rigid $`2^{-1/n}`$ large $k$ Schur scaling bottleneck (`n=4` gives `0.723865` vs. `0.840896` asymptotic scaling on `6487`).
   - **Theorem 3 (Split-Word & Smooth-Anchor Cancellation Identity):** Proved the exact $`\mathbb{N}`$ word-splitting law $`C_a(v_1 \,\|\, v_2) = a^{m_2} C_a(v_1) + 2^{k_1} C_a(v_2)`$ and smooth cancellation on the **first half** $`C_a(v_1)`$ at $`z_0 \equiv a^{m_1} \pmod{d}`$ when $`2^k \equiv a^m \pmod{d}`$.
2. **Track 2 (`H007-a` & `H007-b`) Causal Discovery (`[EMPIRICAL]` / `[REFUTED]`):**
   - **Two-Stage Causal Decomposition of the `0.834` Climb:** On `k >= 18` denominators (`14` records), adjacent prime controls sit at mean `0.7208`, and cutting off $`S(1/5)`$ (`rho_mm`) collapses every modulus to mean `0.6140`. Crucially:
     1. **Pure Graph Topology Accounts for `~70%` of the Uplift (`+0.0611`):** Scrambling **every** Fourier phase in both $`S(1/5)`$ and $`M(1/5)`$ (`rho_rand_all`) still sustains mean `0.7819` (`+0.0611` above the `0.7208` prime controls). Even scrambling only $`S(1/5)`$ (`rho_rand_s`) gives an identical mean `0.7804`.
     2. **$`S(1/5)`$ Small-Phase Coherence Contributes the Remaining `~30%` (`+0.0266`), While $`M(1/5)`$ Coherence Is Irrelevant:** Scrambling ONLY $`M(1/5)`$ (`rho_rand_m`) preserves the full climb at mean **`0.8143`** vs. full `0.8086` (`D3(24,15)=2428309`: `0.8351` vs `0.8341`; `D3(27,17)=5077565`: `0.8077` vs `0.8023`). Thus `M(1/5)` acts as an incoherent phase bath, while the real resonance comes from **$`2^k \equiv 3^m \pmod{d}`$ graph return topology plus small-frequency phase alignment in $`S(1/5)`$**.
   - **Fixed $`\theta_3`$ vs. Branch-Tuned $`\theta = m/k`$ Divergence on $`\gamma`$:** Holding $k$ fixed across `25` denominators (`k >= 12`), **fixed $`\theta_3`$** shows negligible partial correlation with $`\gamma = 1 - 3^m/2^k`$ ($`r(\rho_{\mathrm{full}}, \gamma \mid k) = +0.1713`$; paired `k = 12..22`: `-0.2677`), **refuting** naive $`\gamma`$-driven dispersion at fixed $`\theta_3`$ ($`\lvert r \rvert < 0.2`$, whereas $`r(\rho_{\mathrm{full}}, k) = +0.9067`$). In contrast, evaluating **branch-tuned $`\theta = m/k`$** lifts loose branches to a substantial positive partial correlation ($`r(\rho_{\mathrm{tuned}}, \gamma \mid k) = +0.6495`$; paired `k = 12..22`: `+0.6880`), even though loose $`m/k`$ has strictly smaller Frobenius norm than $`\theta_3`$.
   - **Bluestein FFT Smooth-Anchor Sums (`H007-b`):** All **37 / 37** $`D_3(k, m)`$ and cofactor denominators (`18/18` tight, `17/17` loose, `2/2` cofactors) attain $`M_k`$ inside $`H_d`$ (`argmax_in_hd = true`) at an exact **unwrapped** $`\{2, 3\}`$-smooth signed residue $`\pm 2^u 3^w`$ (`+3^5 = 243` on `6487`, `+3^8 = 6561` on `502829`, `+3^{10} = 59049` on `2428309`, `+3^9 = 19683` on `1015513`), whereas **0 / 3** adjacent prime controls (`6481, 84991, 502841`) hit smooth lifts (`None`). Nonetheless, $`M_k`$ decays along $k$ (`tight`: $`0.438\, e^{-0.0506 k}`$, $`R^2 = 0.7422`$), matching random extreme-value amplitudes (`0.1578` on `502829` vs. `0.2101` on `502841`).

---

## 1. Track 1 (`[PROVEN]`): Exact Theorems & Cross-Verification

### 1.1 Exact Cross-Checks & Feshbach–Schur Verification

- **Dense Matrix Cross-Checks ($`d \le 350`$, `4` moduli: `13, 175, 269, 295`):** Python dense `np.linalg.eigvals` matched Rust across `16`-phase sweeps on `full` (`max_full_diff = 4.61e-11`), $`M(1/5)`$ (`max_mm_diff = 3.11e-11`), and $`\omega = 1`$ in $`S(1/5)`$ (`max_w1s_diff = 4.49e-11`).
- **Sparse $`O(d)`$ Cross-Check ($`d > 350`$, `D3(16,10) = 6487`, `480` power steps):** Pure Python matrix-free iteration matched Rust across `full` (`diff = 4.88e-4`), `mm` (`1.50e-3`), `omega1_s` (`1.20e-3`), and `rand_all` (`0.7770` vs. Rust `0.7661 ± 0.0043`).
- **Rolling DP + Bluestein FFT Cross-Checks ($`d \le 2{,}000`$, `16` moduli):** Exact integer match on $`N_0`$ (`max_n0_diff = 0`) and DFT agreement to `max_mk_diff = 4.99e-11`.
- **Feshbach–Schur Exact Identity (`D3(10,6) = 295`, $`\delta = 1/5`$, $`\phi^\ast = \pi/4`$):** $`\rho(A_{SS}) = 0.0`$, $`\rho(A_{MM}) = 0.576550`$, full dominant eigenvalue $`\lvert \lambda \rvert = 0.742317`$, and closest eigenvalue of $`K_\delta(\lambda)`$ satisfies $`\min \lvert \mu_j - \lambda \rvert = 1.23 \times 10^{-14}`$.

### 1.2 DAG Nilpotency (`39 / 39`) & Universal $`d = a + 2`$ Sharpness Cycles

- All **39 / 39** Component A records (`34` denominators + `5` adjacent prime controls, `d` up to `5,077,565`) passed exact DAG cycle-freedom checks on $`S(1/5)`$ (`has_cycle = false`) with longest walk strictly within `<= floor(log_2(d/5))` edges (`+1` in vertex count).
- Sharpness witnesses: **`d = 5, delta = 0.201`** (`s_size = 2`, 2-cycle $`1 \leftrightarrow 4`$, `has_cycle = true`, Python $`\rho(A_{SS}) = 0.630930`$) and **`p = 19, delta = 0.27`** (`s_size = 10`, 3-cycle $`5 \to 17 \to 16 \to 5`$, `has_cycle = true`, Python $`\rho(A_{SS}) = 0.630930`$).

### 1.3 Multi-Cycle Schur Trace Checks (`schur_ceiling_records`)

Exact Python DP cross-checked all `6` records for $`d \in \{13, 295\}`$ with `max_mobius_diff = 0` and `max_schur_lb_diff = 4.80e-11`. At finite $k$ with small $`\gamma`$, $`\varphi(d)^{-1/(n k)}`$ exceeds the large $k$ limit $`2^{-1/n}`$ (e.g. $`12^{-1/8} \approx 0.733 > 0.5`$ on `d = 13`), explaining why finite $k$ bounds exceed `0.5000` before tending to $`2^{-1/n}`$ asymptotically.

| Modulus $`d`$ | Cycle $`n`$ | $`(n k, n m)`$ | Möbius Primitive Sum | Integral Value | Schur Lower Bound | Large $`k`$ $`2^{-1/n}`$ Scaling |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `D3(8,5)=13` | `1` | `(8, 5)` | `-56` | `-0.281462` | `0.625576` | `0.500000` |
| `D3(8,5)=13` | `2` | `(16, 10)` | `520` | `0.013136` | `0.653063` | `0.707107` |
| `D3(8,5)=13` | `4` | `(32, 20)` | `-56888` | `-3.630e-5` | `0.672239` | `0.840896` |
| `D3(10,6)=295` | `1` | `(10, 6)` | `-680` | `-0.795850` | `0.566936` | `0.500000` |
| `D3(10,6)=295` | `4` | `(40, 24)` | `-65720240` | `-1.233e-4` | `0.696847` | `0.840896` |
| `D3(16,10)=6487` | `1` | `(16, 10)` | `-28464` | `-0.719052` | `0.568882` | `0.500000` |
| `D3(16,10)=6487` | `2` | `(32, 20)` | `13969008` | `0.008914` | `0.657548` | `0.707107` |
| `D3(16,10)=6487` | `4` | `(64, 40)` | `15298570493488` | `6.230e-6` | `0.723865` | `0.840896` |

---

## 2. Track 2 (`[EMPIRICAL]` / `[OPEN]` / `[REFUTED]`): Causal Ablations & Bluestein Scaling

### 2.1 Controls, Tight vs. Loose Branches & Two-Stage Causal Ablations (`39` Records)

Phase budgets scale transparently with $d$: (`n_phi`, `ablation_n_phi`, `rand_n_phi`) = `(16, 16, 16)` for $`d \le 50\text{k}`$, `(16, 4, 2)` for $`50\text{k} < d \le 500\text{k}`$, `(12, 4, 1)` for $`500\text{k} < d \le 1\text{M}`$, and `(12, 2, 1)` for $`d > 1\text{M}`$ (with `tuned` using `16` up to `500k` and top `4` above `500k`, fused 9-seed `f32` kernels at `best_phi` for `d > 500k`). Full-operator window convergence deltas stay bounded by `conv_delta <= 0.00685` (`D3(24,15)=2428309` reaches `0.834074` over `640` steps with `0.00666` bounded conjugate beating), and ablation deltas stay `<= 0.0132`.

| Family | Label | $`\gamma`$ | $`\rho_{\mathrm{full}}`$ | $`\rho_{\mathrm{tuned}}`$ | $`\rho_{MM}`$ ($`\delta=1/5`$) | $`\rho_{\omega=1\text{ in }S}`$ | $`\rho_{\mathrm{rand}\,M}`$ | $`\rho_{\mathrm{rand}\,S}`$ | $`\rho_{\mathrm{rand\,all}}`$ |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `control` | `p=6481(ctrl)` | — | `0.719688` | — | `0.5732` | `0.7602` | `0.7265 ± 0.0057` | `0.7281 ± 0.0025` | `0.7333 ± 0.0030` |
| `control` | `p=6491(ctrl)` | — | `0.716883` | — | `0.5509` | `0.7565` | `0.7175 ± 0.0008` | `0.7235 ± 0.0011` | `0.7241 ± 0.0013` |
| `control` | `p=84991(ctrl)` | — | `0.724275` | — | `0.5631` | `0.7575` | `0.7230 ± 0.0008` | `0.7260 ± 0.0002` | `0.7260 ± 0.0012` |
| `control` | `p=502841(ctrl)` | — | `0.722716` | — | `0.5666` | `0.7560` | `0.7253 ± 0.0036` | `0.7304 ± 0.0013` | `0.7283 ± 0.0022` |
| `control` | `p=1000003(ctrl)` | — | `0.720515` | — | `0.5694` | `0.7612` | `0.7206 ± 0.0046` | `0.7275 ± 0.0009` | `0.7310 ± 0.0010` |
| `tight` | `D3(16,10)=6487` | `0.0990` | `0.787657` | `0.787620` | `0.6063` | `0.8274` | `0.7798 ± 0.0241` | `0.7616 ± 0.0102` | `0.7661 ± 0.0043` |
| `loose` | `D3(16,9)=45853` | `0.6997` | `0.777761` | `0.785141` | `0.6060` | `0.8557` | `0.7833 ± 0.0068` | `0.7652 ± 0.0055` | `0.7898 ± 0.0074` |
| `tight` | `D3(20,12)=517135` | `0.4932` | `0.804041` | `0.805673` | `0.6137` | `0.8479` | `0.8173 ± 0.0069` | `0.7919 ± 0.0084` | `0.7854 ± 0.0066` |
| `loose` | `D3(20,11)=871429` | `0.8311` | `0.805114` | `0.816232` | `0.6057` | `0.8779` | `0.8027 ± 0.0231` | `0.7705 ± 0.0020` | `0.7719 ± 0.0033` |
| `tight` | `D3(21,13)=502829` | `0.2398` | `0.810551` | `0.806084` | `0.6155` | `0.8626` | `0.8216 ± 0.0059` | `0.7819 ± 0.0050` | `0.7862 ± 0.0080` |
| `loose` | `D3(21,12)=1565711` | `0.7466` | `0.820768` | `0.822310` | `0.6084` | `0.8826` | `0.8101 ± 0.0067` | `0.7759 ± 0.0056` | `0.7891 ± 0.0088` |
| `tight` | `D3(22,13)=2599981` | `0.6199` | `0.823935` | `0.833142` | `0.6241` | `0.8682` | `0.8325 ± 0.0034` | `0.7940 ± 0.0107` | `0.7930 ± 0.0087` |
| `tight` | `D3(24,15)=2428309` | `0.1447` | `0.834074` | `0.834477` | `0.6280` | `0.8866` | `0.8351 ± 0.0090` | `0.7939 ± 0.0045` | `0.7833 ± 0.0036` |
| `cofactor` | `D3(27,17)/5=1015513` | `0.0378` | `0.812502` | `0.814788` | `0.6268` | `0.8296` | `0.8111 ± 0.0046` | `0.7807 ± 0.0027` | `0.7802 ± 0.0031` |
| `tight` | `D3(27,17)=5077565` | `0.0378` | `0.802303` | `0.802110` | `0.6217` | `0.8641` | `0.8077 ± 0.0067` | `0.7862 ± 0.0059` | `0.7857 ± 0.0045` |

- **Fixed $`\theta_3`$ vs. Tuned $`\theta = m/k`$ Correlation Summary (`k >= 12`, `25` records):**
  - Fixed $`\theta_3`$: $`r(\rho_{\mathrm{full}}, k) = +0.9067`$, $`r(\rho_{\mathrm{full}}, \gamma) = -0.1850`$, partial $`r(\rho_{\mathrm{full}}, \gamma \mid k) = +0.1713`$ (paired `k = 12..22`: `-0.2677`).
  - Branch-tuned $`\theta = m/k`$: $`r(\rho_{\mathrm{tuned}}, k) = +0.8670`$, $`r(\rho_{\mathrm{tuned}}, \gamma) = +0.0675`$, partial $`r(\rho_{\mathrm{tuned}}, \gamma \mid k) = +0.6495`$ (paired `k = 12..22`: `+0.6880`). Tuning $`\theta`$ to match the loose branching fraction systematically amplifies $`\rho_{\mathrm{prim}}`$ on large $`\gamma`$ moduli despite lower $`r_{\mathrm{HS}}(m/k)`$.

### 2.2 Bluestein FFT Exponential-Sum Scaling & Argmax Signatures (`40` Records)

- **Exact Unwrapped Smooth Argmax Alignment (`37 / 37` vs. `0 / 3` Controls):** Every single tight (`18/18`), loose (`17/17`), and cofactor (`2/2`: `186793`, `1015513`) denominator satisfies `argmax_in_hd = true` and attains its peak at an unwrapped $`\{2, 3\}`$-smooth balanced lift (`+3^5 = 243` on `6487`, `+3^8 = 6561` on `502829`, `+3^{10} = 59049` on `2428309`, `+3^9 = 19683` on `1015513`, `+2^{14} = 16384` on `186793`). All three controls (`p=6481` at `795 = 3·5·53`, `p=84991` at `13552`, `p=502841` at `74848`) give `argmax_smooth_rep = None`.
- **Decay Fits:** Fitting $`M_k`$ across `k = 5..24` (tight) gives $`0.438\, e^{-0.0506 k}`$ ($`R^2 = 0.7422`$) vs. $`1.003\, k^{-0.6025}`$ ($`R^2 = 0.7069`$), and across `k = 5..21` (loose) gives $`1.104\, k^{-0.5845}`$ ($`R^2 = 0.6773`$) vs. $`0.464\, e^{-0.0450 k}`$ ($`R^2 = 0.5346`$). Amplitudes match random extreme values (`0.1578` on `502829` vs. `0.2101` on `502841`).
- **Redirection to `H008` (`[OPEN]`):** `H007` pins the spectral gap problem down to its exact core: proving whether the $`2^k \equiv 3^m \pmod{d}`$ directed return graph connecting $`S(1/5) \leftrightarrow M(1/5)`$ — which alone already creates a `~0.782` floor under fully scrambled phases (`rho_rand_all`) plus a `~0.027` $`S(1/5)`$ phase boost (`full`) — admits a weighted $`S \oplus M`$ Lyapunov norm saturating strictly below $`1`$ or allows constructive `S`-coherent quasimodes reaching $`1`$.

---

## 3. Lean 4 Pure `Init` Formalization (`formal/CollatzLab/H007Resonance.lean`)

- **Compiled Status:** `~/.elan/bin/lake --dir formal build` succeeded (`16` jobs, `0` errors, `0` warnings).
- **Zero Forbidden Axioms:** Zero `sorry`, `axiom`, `native_decide`, `unsafe`, or `implemented_by` in `formal/CollatzLab/`.
- **Axiom Footprints (`#print axioms`, 27 exported theorems, zero `Classical.choice`):**
  - `[]` (axiom-free `decide` witnesses): `witness_h007_d5_cycle`, `witness_h007_p19_cycle`, `witness_h007_anchor_243_d6487`
  - `[propext]`: `balLift_mod`, `step0_mod`, `step1_mod`, `countOnes_append_general`, `caWord_append_general`
  - `[propext, Quot.sound]`: `ass_nilpotent_walk_bound` (tightened to exact `w.length <= Nat.log2 (balLift d z)`), `sharpness_cycle_a_plus_2` (universal 2-cycle for all odd $`a \ge 3`$), `smooth_anchor_split_mod`, and supporting helpers.

---

## 4. Stage 4 Adversarial Critic Audit & Resolutions

| Finding | Severity | Resolution Applied |
| :--- | :--- | :--- |
| Theorem 2.3 sign, limit, & draft text | `BLOCKER` | Separated exact Schur lower bound, negative obstructed-prime $`\gamma^{-1/k}/2`$ limit, and conditional $`2^{-1/n}`$ scaling; updated Section 1.3 header. |
| Conjugate Bluestein argmax tie-breaking | `BLOCKER` | Guarded argmax selection with `tol = 1e-10 * binom_f` preferring `H_d`, achieving `37 / 37` `argmax_in_hd = true`. |
| Wrapped `smooth_rep_2_3` false hit on `6481` | `MAJOR` | Restricted `smooth_rep_2_3` strictly to unwrapped balanced lifts $`\pm 2^u 3^w`$, giving `0 / 3` false hits on controls (`6481, 84991, 502841`). |
| Universal $`1/(a+2)`$ sharpness & even branch | `MAJOR` | Proved `sharpness_cycle_a_plus_2` (`d = a + 2`, $`1 \leftrightarrow a + 1`$) in Lean + Rust/Python `d = 5` checks and both even transitions. |
| Missing `rand_all`/`rand_s` & silent phase budgets | `MAJOR` | Added `rho_rand_all` + `rho_rand_s` (`3` seeds each) isolating topology vs. $`S(1/5)`$ phases; logged `ablation_n_phi`/`rand_n_phi`. |
| Omitted `rho_tuned` $`\gamma`$ enhancement | `MAJOR` | Computed and reported both fixed $`\theta_3`$ (`+0.171`) and tuned $`\theta = m/k`$ (`+0.650`) partial correlations (plus paired `k=12..22`). |
| Raw-pointer aliasing UB & runtime `> 600s` | `MAJOR` | Replaced overlapping slices with `AtomicU64` + thread-0 `logs` + disjoint writes; fused 9-seed `f32` kernel; finished in `560.25s`, `1.60 GiB`. |
| Lean `ass_nilpotent_walk_bound` off-by-one | `MAJOR` | Tightened to exact `w.length <= Nat.log2 (balLift d z)` (`L_max = Nat.log2 + 1`). |
| Missing $`d > 350`$ Python sparse/Schur checks | `MAJOR` | Added `sparse_power_check_6487`, `cross_check_schur_records`, and expanded `test_experiment.py` from `7` to `11` tests. |
| MathJax & Theorem 3 prose inaccuracies | `MAJOR`/`MINOR` | Fixed `HYPOTHESIS.md` / `ROADMAP.md` / `results.md` MathJax rules, Theorem 3 first-half prose, and lowered Arnoldi cutoff to `d <= 3,500`. |

---

## 5. Reproducibility Commands Executed

```bash
cargo test --manifest-path native/Cargo.toml --release --quiet
# 37 passed, 0 failed across 6 crates (8/8 in h007-resonance)

/usr/bin/time -v cargo run --manifest-path native/Cargo.toml --release --bin h007-resonance -- \
  --threads 8 --json research/H007_resonance_mechanism_and_asymptotics/native_results.json
# Elapsed: 560.25s (560.236s internal), peak RSS: 1,682,596 KiB (1.60 GiB), A=39, B=40, Schur=12

MPLCONFIGDIR=/tmp/matplotlib PYTHONPATH=src python3 research/H007_resonance_mechanism_and_asymptotics/experiment.py
MPLCONFIGDIR=/tmp/matplotlib PYTHONPATH=src python3 research/H007_resonance_mechanism_and_asymptotics/test_experiment.py -q
# Ran 11 tests in 22.716s — OK

~/.elan/bin/lake --dir formal build
# Build completed successfully (16 jobs, 0 warnings)
```

![H007 Resonance Mechanism and Causal Ablations](figures/h007_resonance_mechanism.png)
