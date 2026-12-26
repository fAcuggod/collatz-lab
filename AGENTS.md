# `collatz-lab` — Orchestration & Cost-Per-Token (CPT) Rules

Always route specialized research work through `.agents/plugins/collatz-research/agents/` with the explicit `Model` below, keeping the coordinator lean.

## 1. Subagent Model Routing (`invoke_subagent`)

| `TypeName` | Default `Model` | Primary Trigger & Scope |
| :--- | :--- | :--- |
| `repo-mapper-linter` | `"flash_lite"` | Run `-q` / `--quiet` tests, MathJax/English linters, and update out-of-repo `repo-map.md` |
| `literature-scout` | `"flash"` | Stage 0 multi-portal sweep (`arXiv`, `Zenodo`, `rStation`, `Preprints.org`, `Lean4Human`, `GitHub`) + synonym/annex expansion (`<= 30` lines) |
| `hypothesis-theorist` | `"pro"` | Stage 0–1 synthesis of 2–3 falsifiable `H<NNN>` options (`[PROVEN]` vs `[OPEN]`) |
| `adversarial-critic` | `"pro"` | Stage 1 pre-`[GATE PI]` proposal screen and Stage 4 full audit (`BLOCKER`/`MAJOR`/`MINOR`) |
| `lean-prover` | `"inherit"` | Pure Lean 4 (`formal/CollatzLab/`, `Init`-only) — iterate `lake build` & `#print axioms` |
| `rust-scaler` | `"inherit"` | Track B Rust (`native/crates/`, `Workspace: "share"` if parallel; `std` + `collatz-core` only) |

## 2. Context & CPT Hygiene Guards

- **Map before scan:** Read out-of-repo `<Artifact Directory Path>/repo-map.md` before scanning the codebase.
- **Scoped reads:** Use `rg -n` to locate anchors, then `read_file` with bounded line ranges (`<= 150` lines); never dump large JSON or long source files into coordinator context.
- **Quiet verification:** Run tests with `-q` / `--quiet` (or via `repo-mapper-linter`); inspect full output only on failure.
- **Capped subagent replies:** Enforce `<= 20`-line subagent outputs (`<= 30` lines for Stage 0 multi-portal `literature-scout` with Venue Coverage matrix) citing exact `file:line` or verified URLs; complement Stage 0 with coordinator `gh api search/code` checks across public `.lean` repos and the `WORKFLOW.md` §5 active watchlist.

## 3. Governance & Documentation Standards

- **Strict `[GATE PI]` boundaries:** Never edit `README.md`, `research/INDEX.md`, or `src/collatz_lab/`, and never run `git commit` or `git push` without explicit PI approval.
- **PI Communication Mode:** At `[GATE PI]` checkpoints, skip rhetorical comprehension questions; instead, provide a direct, grounded explanation of new mathematical concepts from first-principles Collatz intuition and state clearly what each result implies.
- **On-demand protocol:** Read `research/WORKFLOW.md` when initiating or closing an `H<NNN>` investigation (full dual-track stages, `<= 8` threads / `<= 4 GiB` Rust caps, 3-tier external repo audit, claim tags, MathJax rules).
- **Hygiene & Pre-Push Gate:** Keep all repository files 100% English and GitHub MathJax-safe (`` $`...`$ `` for complex inline math); keep `repo-map.md` and `diario-de-aprendizaje.md` strictly in the out-of-repo artifact directory. Before any commit or push touching `.md` files, `python3 tests/test_markdown_mathjax.py --live-github` (and `.githooks/pre-commit` / `.githooks/pre-push`) must pass with `0` static and `0` live GitHub defects.
