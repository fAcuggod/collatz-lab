# H003 Results — Joint Modular Sieving (`mod 2^k · 3^r`), Algebraic Coalescence & Pareto Frontier

- **Status:** `CLOSED` (PI-approved)
- **Hypothesis & Protocol:** [HYPOTHESIS.md](HYPOTHESIS.md)
- **Implementation & Verification:** [experiment.py](experiment.py) | [test_experiment.py](test_experiment.py)

---

## Executive Verdict Summary

| Track / Claim | Verdict | Tag | Core Finding |
| :--- | :--- | :--- | :--- |
| **Track 1 — Exact Modularity, Completeness, Slope-1 & Soundness** | **`PROVEN`** | `[PROVEN]` | Exact bound $b \le m + r$ and integer pruning `(1 << (a + m + r)) <= (3**r) << j` match unpruned brute-force BFS `100%`; `0` failures across exhaustive `step_terras` replay through `(6, 4)`, `[1, 2000]` sweep, and direct `slope1` production verification. |
| **Track 2 (`H003-a`) — Five-Regime Elimination Decomposition** | **`SUPPORTED_EMPIRICALLY`** *(with `pre(r)` asymptote surprise)* | `[EMPIRICAL]` | `B(k)` beats `A(k)` on every tested $6 \le k \le 16$ (up to `40.60%` relative reduction at $k=14$; `35.53%` at $k=16$ at identical `mod 2^k`). Coupled `D` gives `0.00%` extra over `BC` for $`r \in \{1, 2, 3\}`$ and turns on at $r \ge 4$ (`0.51%–2.68%`, rescuing multiples of $3$). **Sub-claim falsified:** `pre(r)` plateaus near `53.68%`, not toward the `1/3` floor. |
| **Track 3 (`H003-b`) — Dual-Metric Pareto Frontier** | **`SUPPORTED_EMPIRICALLY`** | `[EMPIRICAL]` | Under single-table $`M = 2^k \cdot 3^r \le 65\,536`$, $r = 0$ wins $6/10$ points up to $M \le 512$, and then $r^{\ast}(M)$ saturates strictly in $`\{1, 2\}`$ across all $12$ points $`768 \le M \le 49\,152`$ (`BC(14, 1)` = `1.77409%` vs `B(16, 0)` = `2.0798%`). Under factored $2^k + 3^r$, $r^{\ast}$ climbs to $r = 7$ (`1.11644%` at `BC(16, 7)`). |

---

## 1. Track 1 — Soundness, Completeness & Slope-1 Findings (`[PROVEN]` & `[EMPIRICAL]`)

- **Exhaustive Certificate Replay (`[EMPIRICAL]`):** Across `(6, 0)`, `(8, 0)`, `(6, 1)`, `(6, 2)`, `(5, 3)`, `(4, 4)`, and `(6, 4)`, the first `3` integers $n > \mathrm{cutoff}$ in every eliminated residue class passed exact `step_terras` replay — satisfying $1 \le n' < n$ and $T^j(n) = T^L(n')$ — with `0` failures.
- **Unpruned BFS Equivalence (`[EMPIRICAL]`):** `coalescence_sieve_mod_2k(k)` ($1 \le k \le 7$) and `joint_sieve_mod_2k_3r(k, r)` ($`1 \le k \le 6, r \in \{1, 2\}`$ and $1 \le k \le 4, r = 4$) matched an independent unpruned brute-force BFS (`b_min=1`, no non-backtracking skip, no double $U_0$ skip) with `100%` identical survivor sets.
- **Inductive Sweep `[1, 2000]` (`[EMPIRICAL]`):** Using `D(6, 2)` (`M = 576`, `thr = 4`, `35/576` surviving classes), verifying only $n \le 4$ and surviving residues directly certifies all integers in `[1, 2000]` via strong induction.
- **Slope-1 Translations (`[PROVEN]` & `[EMPIRICAL]`):** `find_coalescence_certificate` strictly rejects trivial backtracking ($A = Q, B = 0$) and produces genuine downward slope-1 translations when restricted to $b = m$ (e.g., `j = 11, m = 7, C = 4591` yields $n' = n - 2$ with `cutoff = 0`). Across all surviving `B(k)` nodes for $k \le 16$, however, `slope1_count == 0`: surviving `A(k)` classes concentrate odd steps early — minimizing $C(v)$ — or are already pruned by shorter strict contractions ($A < Q$) before reaching length $j$. (**Scope caveat:** completeness holds over single uniform certificates of depth $j \le k$, not unions of distinct certificates splitting at depth $k + 1$.)

---

## 2. Track 2 (`H003-a`) — Five-Regime Elimination Decomposition (`[EMPIRICAL]`)

### 2.1 Pure Ternary Preimage Sieve `pre(r)` mod `3^r` (`j = 0`, `thr = 0`)

| `r` | Modulus `3^r` | Survivors | Exact Fraction $`S_{\mathrm{pre}}(r)`$ | Surviving (%) | Dead-Leaf Margin above `1/3` |
| :---: | :---: | :---: | :---: | :---: | :---: |
| `0` | `1` | `1` | `1` | `100.0000%` | `+66.67 pp` |
| `1` | `3` | `2` | `2/3` | `66.6667%` | `+33.33 pp` |
| `2` | `9` | `5` | `5/9` | `55.5556%` | `+22.22 pp` |
| `3` | `27` | `15` | `5/9` | `55.5556%` | `+22.22 pp` |
| `4` | `81` | `44` | `44/81` | `54.3210%` | `+20.99 pp` |
| `5` | `243` | `132` | `44/81` | `54.3210%` | `+20.99 pp` |
| `6` | `729` | `394` | `394/729` | `54.0466%` | `+20.71 pp` |
| `7` | `2187` | `1174` | `1174/2187` | `53.6808%` | `+20.35 pp` |
| `8` | `6561` | `3522` | `1174/2187` | `53.6808%` | `+20.35 pp` |

- **Sub-claim correction (`H003-a` part 2):** While `pre(r)` confirms the sharp early drops at $r = 1$ ($2/3$) and $r = 2$ ($5/9$) and rapid saturation for $r \ge 3$, its plateau sits at **`1174/2187 = 53.6808%`** ($r = 7, 8$), `20.35` percentage points **above** the loose `1/3` dead-leaf floor predicted in `HYPOTHESIS.md`.

### 2.2 Binary Descent `A(k)` vs. Free Coalescence `B(k)` mod `2^k` (`1 <= k <= 16`)

| `k` | Modulus `2^k` | `A(k)` Surv. (%) | `B(k)` Surv. (%) | `thr` | Tree `B` Contractions | Rel. Reduction vs. `A(k)` |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `4` | `16` | `3` (`18.7500%`) | `3` (`18.7500%`) | `1` | `0` | `0.00%` |
| `5` | `32` | `4` (`12.5000%`) | `4` (`12.5000%`) | `4` | `0` | `0.00%` |
| `6` | `64` | `8` (`12.5000%`) | `7` (`10.9375%`) | `4` | `1` | `12.50%` |
| `8` | `256` | `19` (`7.4219%`) | `16` (`6.2500%`) | `24` | `7` | `15.79%` |
| `10` | `1024` | `64` (`6.2500%`) | `46` (`4.4922%`) | `24` | `41` | `28.12%` |
| `12` | `4096` | `226` (`5.5176%`) | `144` (`3.5156%`) | `24` | `196` | `36.28%` |
| `14` | `16384` | `734` (`4.4800%`) | `436` (`2.6611%`) | `24` | `848` | `40.60%` |
| `16` | `65536` | `2114` (`3.2257%`) | `1363` (`2.0798%`) | `24` | `3442` | `35.53%` |

- On every tested $k \in [6, 16]$, `B(k)` strictly outperforms `A(k)` using the **exact same power-of-two modulus** `2^k` and the **same threshold** (`thr <= 24`), eliminating `12.50%–40.60%` of `A(k)`'s survivors (`k=16`: `2114 -> 1363`, `-35.53%`) with zero ternary division overhead.

### 2.3 Pure Coupled Gain `D(k, r)` vs. `BC(k, r)` (`67` pairs, $`M = 2^k \cdot 3^r \le 65\,536`$)

| `r` | Tested `k` Range | Min Extra vs. `BC` | Max Extra vs. `BC` | Representative Pairs (`D` extra / `BC` surv., rescued $3 \mid n$) |
| :---: | :---: | :---: | :---: | :--- |
| `1` | `1..14` | `0.00%` | `0.00%` | `(14, 1)`: `0 / 872` (`0.00%`), `0` rescued |
| `2` | `1..12` | `0.00%` | `0.00%` | `(12, 2)`: `0 / 720` (`0.00%`), `0` rescued |
| `3` | `1..11` | `0.00%` | `0.00%` | `(10, 3)`: `0 / 690` (`0.00%`), `0` rescued |
| `4` | `1..9` | `0.00%` (`k=1..3`) | `2.10%` (`k=9`) | `(4, 4)`: `1 / 132` (`0.76%`, `1` rescued); `(6, 4)`: `5 / 308` (`1.62%`, `5` rescued) |
| `5` | `1..8` | `0.00%` (`k=1..3`) | `1.99%` (`k=8`) | `(8, 5)`: `42 / 2112` (`1.99%`, `42` rescued) |
| `6` | `1..6` | `0.51%` (`k=1,2,3`) | `2.68%` (`k=6`) | `(1, 6)`: `2 / 394` (`0.51%`, `1` rescued); `(6, 6)`: `74 / 2758` (`2.68%`, `67` rescued) |
| `7` | `1..4` | `1.28%` (`k=1,2,3`) | `2.67%` (`k=4`) | `(4, 7)`: `94 / 3522` (`2.67%`, `72` rescued) |
| `8` | `1..3` | `1.28%` (`k=1,2,3`) | `1.28%` (`k=3`) | `(3, 8)`: `90 / 7044` (`1.28%`, `48` rescued) |

- **Why `BC` baseline matters:** Comparing `D` only against `C = A × pre(r)` would falsely credit coupling for `~35%–40%` gains that actually come from `B(k)` alone. Against `BC`, genuine coupling (`D`) is **identically zero** for all tested $`r \in \{1, 2, 3\}`$ and caps at **`2.68%`** for $r \ge 4$, satisfying `H003-a` part (3)'s $< 10\%$ falsification bound.
- **Dead-leaf rescue witness (`[PROVEN]`):** At `(4, 4)` (`M = 1296`), residue `(11 mod 16, 60 mod 81)` corresponds via CRT to $n_0 = 1275$ (which satisfies $3 \mid 1275$, unprunable at $j = 0$). After $4$ forward Terras steps ($m = 3, C = 23$), $T^4(1275) = 2153$ escapes multiples of $3$ and merges along `word = (0, 0, 1, 1, 1, 0, 1, 1, 1, 1)` ($L = 10, a = 3, b = 7$) into $n' = (64n - 33)/81 < n$ (`cutoff = 0`, $1275 \mapsto 1007$, $T^4(1275) = T^{10}(1007) = 2153$).

---

## 3. Track 3 (`H003-b`) — Dual-Metric Pareto Frontier (`[EMPIRICAL]`)

![H003 Joint Modular Sieve Pareto](figures/h003_joint_sieve_pareto.png)

### 3.1 Single-Modulus Budget ($`M = 2^k \cdot 3^r \le 65\,536`$, `22` exact Pareto points)

- **Small-budget regime ($M \le 512$):** $r = 0$ (`A` or `B`) holds `6` of the first `10` Pareto points (`A(1,0)`, `A(2,0)`, `A(5,0)`, `B(6,0)`, `B(8,0)`, `B(9,0)`), interleaved with `r = 1` (`C(2,1)`, `C(5,1)`, `BC(6,1)`, `BC(7,1)`).
- **Large-budget regime ($`768 \le M \le 49\,152`$):** Across all `12` consecutive Pareto steps, the optimal ternary depth $r^{\ast}(M)$ saturates strictly in **`{1, 2}`** (`BC(k, 1)` alternating with `BC(k-1, 2)`):
  - `M = 768` ($\log_2 M = 9.58$): `BC(8, 1)` -> `4.16667%` (`1/24`), `thr = 24`
  - `M = 2304` ($\log_2 M = 11.17$): `BC(8, 2)` -> `3.47222%` (`5/144`), `thr = 24`
  - `M = 12288` ($\log_2 M = 13.58$): `BC(12, 1)` -> `2.34375%` (`3/128`), `thr = 24`
  - `M = 36864` ($\log_2 M = 15.17$): `BC(12, 2)` -> `1.95312%` (`5/256`), `thr = 24`
  - `M = 49152` ($\log_2 M = 15.58$): `BC(14, 1)` -> **`1.77409%`** (`109/6144`), `thr = 24` — strictly outperforming pure binary `B(16, 0)` (`2.0798%` at `M = 65,536`) in **25% less table memory** (note: `(15, 1)` has `M = 98,304 > 65,536` and lies outside the grid cap).
- **Coupling & ties:** Whenever `r in {1, 2}`, `D(k, r)` and `BC(k, r)` tie exactly on `(budget, surviving_fraction, threshold)` and tie-breaking favors simpler `BC`; every active `r >= 4` coupled `D(k, r)` configuration is strictly Pareto-dominated because its `<= 2.68%` extra reduction cannot offset multiplying table size by `3^4 = 81`.

### 3.2 Factored Two-Bitset Budget ($2^k + 3^r$, `43` exact Pareto points across $1 \le k \le 16, 0 \le r \le 8$)

- When $n \bmod 2^k$ and $n \bmod 3^r$ are stored in two separate bitsets (paying additive memory $2^k + 3^r$ rather than multiplicative $2^k \cdot 3^r$), larger $r$ stay cheap enough that $r^{\ast}(\text{budget})$ climbs to **`r = 7`** (`BC(16, 7)` at `67,723` entries gives `1.11644%`). However, incremental gains past $r = 2$ are tiny: at $k = 16$, going from `BC(16, 2)` (`65,545` entries, `1.15543%`) to `BC(16, 7)` (`67,723` entries, `1.11644%`) saves just `0.0390` percentage points (`3.37%` relative) for `+2,178` entries.

### 3.3 Practical Engineering Caveats (Beyond Entry Count)
- **Division vs. bitmask cost:** `A` and `B` index a table using a single bitmask `n & ((1 << k) - 1)`, whereas `D` requires `n % 3^r` on `100%` of lookups. Factored `BC(k, r)` avoids most divisions by checking the binary bitset first and running `n % 3^r` only on the `~2%–6%` binary survivors.
- **Threshold step-ups:** Along the frontier, `thr` jumps `0 -> 1` ($k=2$), `1 -> 4` ($k=5$), and `4 -> 24` ($k=8$), remaining constant at `24` for $8 \le k \le 16$.

---

## 4. Stage 4 Adversarial Critic Audit & Resolutions

The Stage 4 Adversarial Critic (`Pro`) audited [HYPOTHESIS.md](HYPOTHESIS.md), [experiment.py](experiment.py), and [test_experiment.py](test_experiment.py), yielding 8 findings all resolved or documented:

| # | Critic Finding | Resolution |
| :---: | :--- | :--- |
| 1 | `HYPOTHESIS.md:58` typo stated `"canceling 3^b"` instead of canceling $3^m$ | Fixed to `"canceling $3^m$"` in [HYPOTHESIS.md](HYPOTHESIS.md). |
| 2 | Exactness of pruning, double $U_0$ skip, `b_min=m+1`, and `forbid_first` | Verified sound (`PASS`). |
| 3 | Untested production `slope1` branch and zero test coverage for $r \ge 4$ (`D` rescues) | Wired real `find_coalescence_certificate` `slope1` call (`j=11, m=7, b_min=7`) and `(4, 4)`, `(6, 4)` tests (replay, unpruned BFS cross-check, accounting, rescued dead leaves) into [test_experiment.py](test_experiment.py). |
| 4 | `joint_sieve_mod_2k_3r` did not validate mismatched external `b_res`/`pre_res` | Added `ValueError` guards in [experiment.py](experiment.py) and unit tests in [test_experiment.py](test_experiment.py). |
| 5 | Factored budget truncated `k=16, r>=1` at `65,536`, plus runtime/%`3^r` & `D==BC` tie caveats | Evaluated `factored_points` across full computed `(1..16, 0..8)` grid in [experiment.py](experiment.py) and documented runtime/threshold/tie caveats in Section 3. |
| 6 | `HYPOTHESIS.md` predicted `pre(r)` saturates `"toward 1/3"`, whereas data plateaus at `53.68%` | Explicitly recorded as a falsified sub-claim in Executive Verdict and Section 2.1. |
| 7 | Guard range-specific statements (`r <= 3` zero coupling on $k \le 14$, `B > A` on $6 \le k \le 16$, `(6,6)` max `2.68%`) | Tagged explicitly with exact verified ranges `[EMPIRICAL]`. |
| 8 | Clarify $r = 0$ winning small `M <= 512`, `BC` vs `D`, and `r*(budget) = 7` on factored frontier | Explicitly detailed in Section 3.1 and Section 3.2. |

---

## 5. Exact Reproducibility & Verification Commands

```bash
MPLCONFIGDIR=/tmp/matplotlib PYTHONPATH=src python3 research/H003_joint_modular_sieve/experiment.py
MPLCONFIGDIR=/tmp/matplotlib PYTHONPATH=src python3 -m unittest discover -s research/H003_joint_modular_sieve -p "test_*.py" -v
MPLCONFIGDIR=/tmp/matplotlib PYTHONPATH=src python3 -m unittest discover -s tests -v
```

- `experiment.py` runtime: `2.051s` (generated [h003_joint_sieve_pareto.png](figures/h003_joint_sieve_pareto.png)).
- Test suites after final code/doc edits: `44/44` core + `14/14` `H001` + `8/8` `H002` + `10/10` `H003` = **`76/76` passing**.
- **Native Rust Scaling Follow-up (`[PROVEN]` / `[EMPIRICAL]`):** Scaled `pre(r)` to $r = 20$ ($3^{20} \approx 3.49 \times 10^9$ classes, revealing active drops continue slowly past `53.68%` down to `53.227301%` via an exact Plateau Theorem), `A(k)`/`B(k)` to $k = 24$, bottom-up lookahead, and a `100M`-integer CPU benchmark in [SCALING_RESULTS.md](SCALING_RESULTS.md).
