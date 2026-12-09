# Research Workflow v2 — `collatz-lab`

Authoritative scientific protocol governing hypothesis design, native Rust scaling, Lean 4 formalization, and adversarial verification in `collatz-lab`.

---

## 1. Dual-Track Governance

### Track A — Full Track (New `H<NNN>` Hypotheses)
Every newly proposed investigation follows all six stages with explicit Principal Investigator (`[GATE PI]`) checkpoints:

1. **Stage 0 — Paper & Barrier Extraction:** Before proposing a hypothesis, identify the nearest reference papers, summarize *which algebraic or analytic technique* they use, and state **explicitly where their proof stalls** (recorded in [ROADMAP.md](ROADMAP.md)).
2. **Stage 1 `[GATE PI]` — Formal Statement & Falsification:** State exact definitions, separate `[PROVEN]` algebraic lemmas from `[OPEN]` empirical conjectures, register strict falsification criteria, and present a zero-jargon educational bridge + code bridge + 2 criterion questions. Wait for PI approval before creating hypothesis files.
3. **Stage 2 `[GATE PI]` — Experimental Architecture:** Define exact algorithms, complexity, small initial exact-arithmetic range, oracle cross-checks, and visualization plan + 2 criterion questions. Wait for PI approval before writing code.
4. **Stage 3 — Reproducible Exact Oracle (`Python`) & Plotting:** Implement exact `int` / `fractions.Fraction` code reusing `src/collatz_lab/`, write `unittest` coverage, run experiments, and inspect generated dark-mode figures (`collatz_lab.viz._style`).
5. **Stage 4 — Mandatory Adversarial Critic:** Delegate adversarial audit (`Model: "pro"`, capped at 20 lines with `file:line`), resolve every legitimate bug, scope gap, or overclaim, and re-run all verification suites.
6. **Stage 5 `[GATE PI]` — Honest Verdict & Closing:** Record honest verdicts (`PROVEN`, `SUPPORTED_EMPIRICALLY`, `REFUTED`, `INCONCLUSIVE`) in `results.md`, update [INDEX.md](INDEX.md) and out-of-repo learning log, run the GitHub MathJax/CommonMark audit, and wait for PI OK before editing `README.md` or running `git commit` / `git push`.

### Track B — Fast Track (Approved `H<NNN>` Rust Scaling & Lean 4 Formalization)
Once the PI has approved a hypothesis, scaling it to native Rust or formalizing its Track 1 claims in Lean 4 runs autonomously end-to-end without intermediate `[GATE PI]` pauses:

1. **Execution Manifesto:** Announce upfront *what* will be built, *why*, the exact algorithms, hardware caps, and planned subagent delegations.
2. **Autonomous Build & Verification:** Implement zero-dependency Rust (or pure Lean 4), validate bit-for-bit against the exact Python oracle on overlapping ranges and independent brute-force checks, execute benchmarks, run the Stage 4 Adversarial Critic (`Model: "pro"`), fix any findings, re-verify all tests, and audit all Markdown docs.
3. **Single Final `[GATE PI]`:** Deliver verified findings, educational bridge, and **2 direct explanatory takeaways** (explaining *why* each optimization/scaling improvement occurred and *what* it implies — without re-quizzing the PI on already-approved technical mechanics), waiting for PI approval before updating `README.md` or running `git commit` / `git push`. (Interactive 2-question criterion checks remain reserved for Track A gates on newly proposed `H<NNN>` hypotheses.)

---

## 2. Repository Architecture Standard

- `src/collatz_lab/`: **Pure Python stdlib exact oracle** (zero core dependencies; optional `matplotlib`/`numpy` for `viz`).
- `native/`: **Unified zero-dependency Rust Cargo workspace** (`std` + `std::thread::scope` only; no external crates on crates.io so builds remain 100% offline and auditable). Shared exact primitives live in `collatz-core`; per-hypothesis binaries link `collatz-core` cleanly.
- `formal/`: **Unified Lean 4 Lake project** (Phase 1: pure `Init` / `Std` using `omega` and `decide` for modular/inductive lemmas; Phase 2: Mathlib added only when a theorem requires algebraic localization, trace operators, or analytic bounds).
- `research/H<NNN>_<slug>/`: Reproducible hypothesis folder containing `HYPOTHESIS.md`, `experiment.py`, `test_experiment.py`, `results.md`, optional `SCALING_RESULTS.md`, and `figures/`.

---

## 3. Resource & Subagent Caps

| Resource | Default Limit | Override Condition |
| :--- | :--- | :--- |
| CPU Threads (Rust) | `<= 8` threads (`std::thread::scope`) | Explicit PI OK |
| RAM Footprint | `<= 4 GiB` | Explicit PI OK |
| Standard Run Wall-Clock | `<= 2 min` | Escalate if exceeded |
| Heavy Run Wall-Clock | `<= 10 min` | Explicit PI OK or `/goal` |

- **Subagent Routing:** Use `flash` / `flash_lite` for file exploration, syntax checks, and duplicate searches; reserve `pro` / `inherit` for Adversarial Critic reviews, paper-barrier analysis, and Lean 4 proof audits. All subagent replies are capped at 20 lines with `file:line` citations.

---

## 4. Scientific Epistemology & GitHub MathJax Rules

- **Claim Tags:** Tag every mathematical/empirical claim explicitly as `[PROVEN]`, `[EMPIRICAL]` (with exact verified range), `[HEURISTIC]`, or `[OPEN]`. Never fabricate literature, bounds, or unprinted numbers.
- **GitHub CommonMark + MathJax Audit Rules (Mandatory for all `.md` files):**
  1. Never use `\_` inside inline `$...$`.
  2. Place all display math in column-0 fenced `math` code blocks with blank lines around them (never raw double-dollar delimiters and never indented display blocks inside list items).
  3. Never use bare `*` inside inline `$...$` (use `\cdot` or `^{\ast}`).
  4. Never use `\operatorname` inside math (use `\mathrm{...}`).
  5. Never let quotes (`"`, `'`) or hyphens (`-`) touch `$` delimiters.
  6. Wrap inline math containing two or more punctuation-flanked underscores in `` $`...`$ `` or display math.
  7. Never place inline `$...$` inside `*...*` italic spans.
  8. Never write double closing parentheses around inline math (`($...)$)`).
  9. Never place raw `|` inside backticks within Markdown table rows (use `\mid` in math or prose).
  10. Maintain 100% English across all repository files (`mod`, not `modulo`), keeping learning logs strictly in the out-of-repo artifact directory.
