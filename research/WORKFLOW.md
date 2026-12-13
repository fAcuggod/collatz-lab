# Research Workflow v2 — `collatz-lab`

Authoritative scientific protocol governing hypothesis design, native Rust scaling, Lean 4 formalization, and adversarial verification in `collatz-lab`.

---

## 1. Dual-Track Governance

### Track A — Full Track (New `H<NNN>` Hypotheses)
Every newly proposed investigation follows all six stages with explicit Principal Investigator (`[GATE PI]`) checkpoints:

1. **Stage 0 — Paper & Barrier Extraction:** Before proposing a hypothesis, delegate to `literature-scout` (`Model: "flash"`) to identify the nearest reference papers, summarize *which algebraic or analytic technique* they use, and state **explicitly where their proof stalls** (recorded in [ROADMAP.md](ROADMAP.md)), then optionally synthesize 2–3 falsifiable `H<NNN>` candidates via `hypothesis-theorist` (`Model: "pro"`).
2. **Stage 1 `[GATE PI]` — Formal Statement & Falsification:** Screen candidate proposals first via `adversarial-critic` (`Model: "pro"`) for hidden assumptions or weak quantifiers; then present exact definitions, separate `[PROVEN]` algebraic lemmas from `[OPEN]` empirical conjectures, register strict falsification criteria, and include a zero-jargon educational bridge + code bridge + 2 criterion questions. Wait for PI approval before creating hypothesis files.
3. **Stage 2 `[GATE PI]` — Experimental Architecture:** Define exact algorithms, complexity, small initial exact-arithmetic range, oracle cross-checks, and visualization plan + 2 criterion questions. Wait for PI approval before writing code.
4. **Stage 3 — Reproducible Exact Oracle (`Python`) & Plotting:** Implement exact `int` / `fractions.Fraction` code reusing `src/collatz_lab/`, write `unittest` coverage, run experiments, and inspect generated dark-mode figures (`collatz_lab.viz._style`). (Formalize Track 1 algebraic cores via `lean-prover` in `formal/CollatzLab/` whenever scheduled.)
5. **Stage 4 — Mandatory Adversarial Critic:** Delegate adversarial audit to `adversarial-critic` (`Model: "pro"`, capped at `<= 20` lines with `file:line`), resolve every legitimate bug, scope gap, or overclaim, and re-run verification suites (`repo-mapper-linter` quiet test + MathJax lint).
6. **Stage 5 `[GATE PI]` — Honest Verdict & Closing:** Record honest verdicts (`PROVEN`, `SUPPORTED_EMPIRICALLY`, `REFUTED`, `INCONCLUSIVE`) in `results.md`, update [INDEX.md](INDEX.md), out-of-repo learning log, and out-of-repo `repo-map.md`, confirm `TOTAL_ISSUES: 0` via the GitHub MathJax/CommonMark audit, and wait for PI OK before editing `README.md` or running `git commit` / `git push`.

### Track B — Fast Track (Approved `H<NNN>` Rust Scaling & Lean 4 Formalization)
Once the PI has approved a hypothesis, scaling it to native Rust or formalizing its Track 1 claims in Lean 4 runs autonomously end-to-end without intermediate `[GATE PI]` pauses:

1. **Execution Manifesto:** Announce upfront *what* will be built, *why*, the exact algorithms, hardware caps, and planned subagent delegations (`rust-scaler`, `lean-prover`, `adversarial-critic`, `repo-mapper-linter`).
2. **Autonomous Build & Verification:** Delegate zero-dependency Rust scaling (`rust-scaler`, `Workspace: "share"` if parallelized) or pure Lean 4 proofs (`lean-prover`), validate bit-for-bit against the exact Python oracle on overlapping ranges and independent brute-force checks, execute benchmarks, run the Stage 4 `adversarial-critic` (`Model: "pro"`), fix any findings, re-verify all tests, and audit all Markdown docs via `repo-mapper-linter`.
3. **Single Final `[GATE PI]`:** Deliver verified findings, educational bridge, and **2 direct explanatory takeaways** (explaining *why* each optimization/scaling improvement occurred and *what* it implies — without re-quizzing the PI on already-approved technical mechanics), waiting for PI approval before updating `README.md` or running `git commit` / `git push`. (Interactive 2-question criterion checks remain reserved for Track A gates on newly proposed `H<NNN>` hypotheses.)

---

## 2. Repository Architecture Standard

- `src/collatz_lab/`: **Pure Python stdlib exact oracle** (zero core dependencies; optional `matplotlib`/`numpy` for `viz`).
- `native/`: **Unified zero-dependency Rust Cargo workspace** (`std` + `std::thread::scope` only; no external crates on crates.io so builds remain 100% offline and auditable). Shared exact primitives live in `collatz-core`; per-hypothesis binaries link `collatz-core` cleanly.
- `formal/`: **Unified Lean 4 Lake project** (Phase 1: pure `Init` / `Std` using `omega` and `decide` for modular/inductive lemmas; Phase 2: Mathlib added only when a theorem requires algebraic localization, trace operators, or analytic bounds).
- `research/H<NNN>_<slug>/`: Reproducible hypothesis folder containing `HYPOTHESIS.md`, `experiment.py`, `test_experiment.py`, `results.md`, optional `SCALING_RESULTS.md`, and `figures/`.

---

## 3. Resource, Workteam & Context Hygiene Caps

| Resource | Default Limit | Override Condition |
| :--- | :--- | :--- |
| CPU Threads (Rust) | `<= 8` threads (`std::thread::scope`) | Explicit PI OK |
| RAM Footprint | `<= 4 GiB` | Explicit PI OK |
| Standard Run Wall-Clock | `<= 2 min` | Escalate if exceeded |
| Heavy Run Wall-Clock | `<= 10 min` | Explicit PI OK or `/goal` |

### Registered Research Workteam

The 6 workteam roles live persistently in the workspace plugin `.agents/plugins/collatz-research/agents/` and are routed from root `AGENTS.md` (`Model` defaults and CPT hygiene rules):

| Role (`TypeName`) | Default `Model` | Write / Workspace Scope | Primary Stage & Mandate |
| :--- | :--- | :--- | :--- |
| `literature-scout` | `"flash"` | Read-only + web search | Stage 0: locate papers, summarize algebraic/analytic methods, cite verified URLs or `file:line` |
| `repo-mapper-linter` | `"flash_lite"` | Out-of-repo artifacts only (`repo-map.md`) | Maintain `repo-map.md`, run tests quietly (`-q` / `--quiet`), lint MathJax/CommonMark/English |
| `hypothesis-theorist` | `"pro"` | Read-only | Stage 0/1: synthesize Stage 0 barriers into 2–3 falsifiable `H<NNN>` options + Lean feasibility |
| `adversarial-critic` | `"pro"` | Read-only | Stage 1 pre-`[GATE PI]` and Stage 4 post-build referee (`BLOCKER`, `MAJOR`, `MINOR` with `file:line`) |
| `lean-prover` | `"inherit"` | `formal/CollatzLab/` | Iterate `lake build` + `#print axioms` (`Init`-only; zero `sorry`/`axiom`/`native_decide`/`unsafe`) |
| `rust-scaler` | `"inherit"` | `native/crates/` (`Workspace: "share"` if parallel) | Track B native engines (`std` + `collatz-core` only), Python bit-parity checks, `cargo test` |

### Context & Token Hygiene Rules

- **Consult `repo-map.md` first:** Always read the out-of-repo `<Artifact Directory Path>/repo-map.md` before scanning workspace directories or re-discovering closed hypotheses.
- **Scoped file reading:** Read targeted `StartLine`..`EndLine` blocks (`<= 150` lines) via `grep`/`rg` anchors; avoid dumping whole large JSON/source files into coordinator context.
- **Quiet verification output:** Run tests with `-q` / `--quiet` (or delegate full sweeps to `repo-mapper-linter`), surfacing full tracebacks only on failure.
- **Strict `<= 20`-line subagent cap:** Every subagent reply is capped at `<= 20` lines citing exact `file:line` or verified URLs. Use `flash` / `flash_lite` for mechanical work, saving `pro` / `inherit` for proofs, criticism, and theory.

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
