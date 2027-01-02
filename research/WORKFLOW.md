# Research Workflow v2 — `collatz-lab`

Authoritative scientific protocol governing hypothesis design, native Rust scaling, Lean 4 formalization, and adversarial verification in `collatz-lab`.

---

## 1. Dual-Track Governance

### Track A — Full Track (New `H<NNN>` Hypotheses)
Every newly proposed investigation follows all six stages with explicit Principal Investigator (`[GATE PI]`) checkpoints:

1. **Stage 0 — Multi-Portal Paper, Code & Barrier Extraction:** Before proposing any hypothesis, run **both** (a) `literature-scout` (`Model: "flash"`, capped at `<= 30` lines) across **all four external portal families** (`arXiv`/`HAL`/`OSF`/`ResearchGate`, `Zenodo`/`Preprints.org`, `rStation`/`Lean4Human`/`r/Collatz`, and `GitHub`) using synonym/annex query expansion plus **Domain-Blind Cross-Pollination** (Section 6, Habit 3), **and** (b) coordinator-side `gh api search/code` sweeps across public `.lean` files plus recent-push checks on the Active Collatz & Lean 4 Watchlist (Section 5). Record exact techniques, proven frontiers, and proof barriers in [ROADMAP.md](ROADMAP.md), classify every candidate theorem upfront as `[OPEN / NO PRIOR PROOF IN CHECKED VENUES]`, `[INDEPENDENT FORMALIZATION]`, or `[SUPERSEDED — DO NOT DUPLICATE]`, and optionally synthesize 2–3 falsifiable `H<NNN>` candidates via `hypothesis-theorist` (`Model: "pro"`). Any external GitHub repository, computational certificate, or unrefereed Lean 4 formalization cited in Stage 0 or a preprint must pass the 3-Tier External Repository Audit Protocol (Section 5).
2. **Stage 1 `[GATE PI]` — Formal Statement & Falsification:** Screen candidate proposals first via `adversarial-critic` (`Model: "pro"`) for hidden assumptions, weak quantifiers, and compliance with the **Research Unblocking & Positive-Progress Protocol** (Section 6: counterexample-first worst-case check, evaluator-guided search when constructing objects, and anti-tunnel positive-progress discipline); then present exact definitions, separate `[PROVEN]` algebraic lemmas from `[OPEN]` empirical conjectures, register strict falsification criteria, and include a zero-jargon educational bridge + code bridge + 2 criterion questions. Wait for PI approval before creating hypothesis files.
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
| `literature-scout` | `"flash"` | Read-only + web search | Stage 0: multi-portal sweep (`arXiv`, `Zenodo`, `rStation`, `Preprints.org`, `Lean4Human`, `GitHub`), synonym/annex expansion, verified URLs (`<= 30` lines) |
| `repo-mapper-linter` | `"flash_lite"` | Out-of-repo artifacts only (`repo-map.md`) | Maintain `repo-map.md`, run tests quietly (`-q` / `--quiet`), lint MathJax/CommonMark/English |
| `hypothesis-theorist` | `"pro"` | Read-only | Stage 0/1: synthesize Stage 0 barriers into 2–3 falsifiable `H<NNN>` options + Lean feasibility |
| `adversarial-critic` | `"pro"` | Read-only | Stage 1 pre-`[GATE PI]` and Stage 4 post-build referee (`BLOCKER`, `MAJOR`, `MINOR` with `file:line`) |
| `lean-prover` | `"inherit"` | `formal/CollatzLab/` | Iterate `lake build` + `#print axioms` (`Init`-only; zero `sorry`/`axiom`/`native_decide`/`unsafe`) |
| `rust-scaler` | `"inherit"` | `native/crates/` (`Workspace: "share"` if parallel) | Track B native engines (`std` + `collatz-core` only), Python bit-parity checks, `cargo test` |

### Context & Token Hygiene Rules

- **Consult `repo-map.md` first:** Always read the out-of-repo `<Artifact Directory Path>/repo-map.md` before scanning workspace directories or re-discovering closed hypotheses.
- **Scoped file reading:** Read targeted `StartLine`..`EndLine` blocks (`<= 150` lines) via `grep`/`rg` anchors; avoid dumping whole large JSON/source files into coordinator context.
- **Quiet verification output:** Run tests with `-q` / `--quiet` (or delegate full sweeps to `repo-mapper-linter`), surfacing full tracebacks only on failure.
- **Strict `<= 20`-line subagent cap (`<= 30` lines for Stage 0 `literature-scout`):** Every subagent reply is capped at `<= 20` lines (`<= 30` lines for `literature-scout` to include its mandatory multi-portal Venue Coverage matrix) citing exact `file:line` or verified URLs. Use `flash` / `flash_lite` for mechanical work, saving `pro` / `inherit` for proofs, criticism, and theory.

---

## 4. Scientific Epistemology & GitHub MathJax Rules

- **Claim Tags & Novelty Discipline:** Tag every mathematical/empirical claim explicitly as `[PROVEN]`, `[EMPIRICAL]` (with exact verified range), `[HEURISTIC]`, or `[OPEN]`. Never fabricate literature, bounds, or unprinted numbers. Never write an unqualified `[NO PRIOR PROOF FOUND]` claim — always state `[NO PRIOR PROOF FOUND IN CHECKED VENUES: <portals & queries>]` after completing the Stage 0 multi-portal sweep and GitHub Lean code search.
- **GitHub CommonMark + MathJax Audit Rules (Mandatory for all `.md` files — enforced by `tests/test_markdown_mathjax.py`):**
  1. Never use `\_` inside bare inline `$...$`.
  2. Place all display math in column-0 fenced `math` code blocks with blank lines around them (never raw double-dollar delimiters and never indented display blocks inside list items).
  3. Never use bare `*` inside bare inline `$...$` (use `\cdot`, `^{\ast}`, or `` $`...`$ ``).
  4. Never use `\operatorname` inside math (use `\mathrm{...}`).
  5. Never let quotes (`"`, `'`) or hyphens (`-`) touch opening `$` delimiters (nor quotes touch closing `$`).
  6. Wrap ANY inline math containing punctuation-flanked underscores (`[^A-Za-z0-9]_` or `_[^A-Za-z0-9]`, e.g. `}_{`, `}_`, `_{`) in `` $`...`$ `` so CommonMark never pairs `_` across formulas into `<em>`.
  7. Never place inline math (`$...$` or `` $`...`$ ``) inside `*...*` italic spans.
  8. Never write double closing parentheses around inline math (`($...)$)`).
  9. Never place raw `|` or `\|` inside backticks or math within Markdown table rows (use `\lvert`, `\rvert`, `\lVert`, `\rVert`, `\mid`, `\parallel` in math or words in prose).
  10. Never use CommonMark-stripped backslash-punctuation escapes (`\{`, `\}`, `\|`, `\,`, `\;`, `\!`, `\:`, `\\`) inside bare `$...$` (wrap in `` $`...`$ `` or use `\lbrace`/`\rbrace`/`\lvert`/`\rvert`/`\lVert`/`\rVert`).
  11. Never follow a column-0 fenced `math` block (which terminates an enclosing list in CommonMark) with a `>= 4`-space indented continuation line, which GitHub turns into a raw `<pre><code>` block swallowing all Markdown and MathJax.
  12. Never place inline math inside Markdown link text `[...](url)` (place math outside the link brackets).
  13. Keep all math delimiters and `{`/`}` braces balanced (`python3 tests/test_markdown_mathjax.py --live-github` must report `0` static and `0` live GitHub defects).
  14. Maintain 100% English across all repository files (`mod`, not `modulo`), keeping learning logs strictly in the out-of-repo artifact directory.
- **Mandatory Pre-Commit / Pre-Push Automation Gate:** Activate versioned git hooks with `git config core.hooksPath .githooks`. `.githooks/pre-commit` enforces `python3 tests/test_markdown_mathjax.py`, `git diff --cached --check`, and pure-ASCII LaTeX preprint checks on every commit; `.githooks/pre-push` runs `PYTHONPATH=src python3 -m unittest discover -s tests -q` plus `python3 tests/test_markdown_mathjax.py --live-github` on all changed `.md` files before pushing; and `.github/workflows/markdown-mathjax-audit.yml` mirrors the full static + live GitHub `/markdown` audit in CI on every push and pull request.

---

## 5. External Repository & Citation Audit Protocol

Never cite an unrefereed GitHub repository, computational certificate, or Lean 4 formalization on faith. Audit external dependencies proportionally across three tiers to guarantee kernel-level rigor without saturating local workstation resources (`13 GiB` RAM class):

| Tier | Trigger | Environment & Resource Cap | Required Verification |
| :--- | :--- | :--- | :--- |
| **Tier 0** | Mandatory in Stage 0 for every external repo | Remote `gh api` / read-only (`0 B` disk, `< 30 s`) | Record exact 40-char commit SHA, `lean-toolchain`, `lakefile`, CI status, anti-vacuity check of core mathematical definitions, and remote search for `sorry` / `axiom` / `native_decide`. |
| **Tier 1** | Citing unrefereed code, tables, or numerical certificates | Out-of-repo shallow clone (`< 100 MiB` temp disk, `< 20 s`, no Mathlib) | Comment- and string-stripped static hygiene sweep (`sorry`, `axiom`, `admit`, `native_decide`, `unsafe`, `implemented_by`) plus clean-room exact Python (`int` / `Fraction`) re-verification of certificate data; remove sandbox immediately. |
| **Tier 2** | Depending on an unrefereed Lean 4 proof or preparing an arXiv preprint | Ephemeral GitHub Actions cloud sandbox (preferred) or single-repo capped local fallback | Build target logical core + representative shards, run `#print axioms` on every cited theorem, verify axioms lie strictly inside `{propext, Classical.choice, Quot.sound}` (or empty set), and log SHA + axioms in out-of-repo `diario-de-aprendizaje.md`. |

### Tier 2 Execution Standards

- **Preferred Path — Ephemeral Cloud Sandbox (`.github/workflows/external-lean-audit.yml`):**
  Trigger manually via `workflow_dispatch`:
  ```bash
  gh workflow run external-lean-audit.yml \
    -f repo_url="https://github.com/<owner>/<repo>" \
    -f commit_sha="<40-char-sha>" \
    -f subdir="." \
    -f target_modules="<Module.One Module.Two>" \
    -f theorems="<Namespace.thm1 Namespace.thm2>"
  ```
  The runner executes on a clean `ubuntu-latest` VM with `permissions: {}` (`0 B` local disk, `0%` local CPU/RAM, isolated from host credentials) and emits a permanent, publicly verifiable audit certificate in `$GITHUB_STEP_SUMMARY`.
- **Fallback Path — Capped Local Sandbox (only when CI is unavailable and the target is lightweight):**
  Audit strictly **one repository at a time** (never parallel Mathlib builds), pin CPU with `taskset -c 0-1` (`<= 2` cores), require `lake exe cache get` whenever Mathlib is present (abort locally and route to cloud if Mathlib would compile from scratch), compile only the logical core + `#print axioms` + `1`–`2` representative shards, and immediately delete `<Artifact Directory Path>/scratch/audit_repos/` and uninstall temporary toolchains via `elan toolchain uninstall`.
- **Kernel Acceptance Standard & Honest Scope:**
  Any occurrence of `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or a custom `axiom` in `#print axioms` is an immediate `BLOCKER`. When brute-force certificate replay exceeds practical wall-clock limits (e.g., multi-hour `decide` shards), verify the logical core and representative shards in the Lean kernel and verify `100%` of the certificate data in clean-room exact Python, documenting the exact kernel-verified vs. Python-verified boundary explicitly in the preprint and out-of-repo learning log.

### Mandatory Stage 0b Multi-Portal & Active Watchlist Checklist

Before presenting any Stage 1 `[GATE PI]` proposal, complete and log all five checks:
1. **Traditional Preprints:** `site:arxiv.org`, `site:hal.science`, `site:osf.io`, `site:researchgate.net`.
2. **Open-Access & AI-Era Preprint Archives:** `site:zenodo.org`, `site:preprints.org`, `site:hexagonmath.org` (Hexagon Mathematics Foundation preprint server for human and AI-assisted mathematics), `site:alphaxiv.org` (searching both headline conjecture names and 2–3 alternative technical phrasings for results embedded in annexes).
3. **AI-Research & Formalization Registries / Platforms:** `site:palomar-registry.org` (Lean FRO / ICARM mechanical Lean 4 proof registry + Lean Zulip `#Palomar`), `site:rstation.ai/problems/collatz` (`#536+` papers as of Jan 2027 — always treat automated "Accept" reports as Tier-0), `site:lean4human.org`, `site:proofatlas.ai`, `site:ccchallenge.org`, `site:reddit.com/r/Collatz`, and `github.com/google-deepmind/formal-conjectures`.
4. **GitHub Code Search (Coordinator `gh api`):** Run targeted `gh api search/code` queries over public `.lean` files for mathematical symbols/keywords (never rely solely on top-level repository READMEs — inspect subdirectories such as `conditioned-residue-laws/`).
5. **Active Collatz & Lean 4 Watchlist (check recent commits/releases; treat all unrefereed repos as Tier-0 until audited):**
   - `github.com/neljaouh` (`uniform-syracuse-atoms-lean`, `ConjectureA`, Lean4Human repos) & N. El Jaouhari Zenodo records (e.g. `10.5281/zenodo.24143728`)
   - `github.com/anotb` (R. Banthia, X `@Anot`): `collatz-density` & `collatz-density-local` (`K = 4`, `1 / 2^{38,053}`, Palomar-registered e.g. `PALOMAR-2026-12-13-000034`, plus modular `collatz-density-{pairs,sources,visits,foundation}`), `collatz-first-entrance` (Tier-0 checked at `0b0ef107c7`, Jan 2027, `v4.35.0-rc2`, `0` forbidden tokens, Palomar `Challenge`/`Solution` format — density-1 obstruction to power saving in Tao Prop. 1.11 windows, `q = 3` only), and `github.com/AxiomMath/CollatzPositiveDensity` (K. Lau / Axiom Math `K = 163`)
   - `github.com/EvanOman/collatz-lean` (`Wave` Lean 4 + Mathlib4 Collatz & `q`-adic Syracuse measure modules; Tier-2 audited on `Wave 252` `7817f37928`) & `github.com/Abd0r/syracuse-tilted-fourier-decay` (S. A. R. Ali, Zenodo `24605430`)
   - `github.com/moreisee/collatz-conjecture-lean` (Tier-0 mass-wave Lean 4 repo, `2.57M` LOC as of Dec 2026: Wall-1/Wall-2 Bellman bounds incl. finite super-$`L^2`$ $`5x+1`$ `0.570`, 3-term carry-convolution entropy, Barrier `#68`, entropic Ruzsa on `ZMod N`, Kakutani–Hellinger dichotomy — monitor conceptually, never cite without Tier-2 audit)
   - `github.com/IgnatiusPang/collatz-lean4-draft-manuscripts` (Tier-0 Dec 2026 Lean 4 Doeblin/Parseval carry-shell barriers, `q = 3`) & `github.com/dpalmqvist/kollatz` / `doi:10.5281/zenodo.21728792` (`q = 3` finite `k = 20` KL LP `x^{0.9145}`)
   - `rstation.ai/problems/collatz` (`u/fourier_wren`, `u/hailstone_trio`, `u/cassian_mahler`, tilted Syracuse entropy threads)
   - `principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5` (Principia collaborative Collatz Lean 4 + Mathlib4 ledger, `q = 3`-focused, importing `FormalConjectures`/`Erdos1135`; **filtered Tier-0 read-only MCP check** via targeted `collatz_notes` — including the 6-hourly `news-agent` outside-news digest covering arXiv, Hexagon, rStation, Palomar/Zulip, and `formal-conjectures` — and `collatz_find` only; never bulk-scan micro-generated ledger files and always enforce the full 3-Tier audit before citing any result)
   - `github.com/msharpe248/collatz` & `github.com/Menta2357/collatz-classical`
   - Recent `arXiv` / `Zenodo` / `Preprints.org` / `Hexagon` authors on Collatz measures, KL bounds, and self-similar entropy growth: Chronopoulos, Tavares, M. C. Siegel & O'Dwyer (`arXiv:2609.33018`), Sharma (`arXiv:2612.47507`), Varjú (`arXiv:2509.22042`), Shmerkin–Usuki (`arXiv:2611.00962`), Müller, Ni–Yang, Mazur, Banthia.

---

## 6. Research Unblocking & Positive-Progress Protocol

Permanent methodological rules governing every future `H<NNN>` investigation, especially once local obstruction walls have been mapped and research reaches an irreducible open core:

1. **Habit 1 — Counterexample-First / Worst-Case Analysis (`Adversarial Construction Mode`):**
   Before committing heavy formalization effort to an ambitious universal positive claim (e.g., `ColdPointExclusionQ` or `SparseWordKernelQ`), run a bounded adversarial probe attempting to explicitly construct a worst-case input or counterexample (mirroring worst-case adversary analysis in algorithms and data structures). Either the adversary succeeds (yielding an immediate refutation or sharper quantifier) or the exact structural reason every adversarial construction fails exposes the invariant needed for the positive proof.
2. **Habit 2 — Evaluator-Guided Search for Constructive Objects:**
   Whenever a hypothesis requires discovering an explicit test vector, weight schedule, kernel, or Lyapunov/Bellman witness (such as `SparseWordKernelQ` weights or finite-depth $`\gamma_L`$ schedules), pair theoretical design with lightweight exact-evaluator-guided search or optimization (Python/Rust) rather than guessing formulas purely in prose. Inspect, simplify, and formally verify any surviving candidate structure before trusting it.
3. **Habit 3 — Domain-Blind Cross-Pollination in Stage 0:**
   To prevent tunnel vision across both human reasoning and agent context, require `literature-scout` to execute at least one Stage 0 sweep *excluding* `"Collatz"` and `"Syracuse"` keywords, translating the active open target into adjacent-field vocabulary (for example: overlapping $`q`$-adic self-similar measures, negative $`L^q`$-spectrum, tropical Lyapunov exponents, or multiscale inverse entropy and additive-combinatorial flattening on $`\mathbb{Z}/q^n\mathbb{Z}`$) so genuinely external theorems are imported into `hypothesis-theorist`.
4. **Habit 4 — Anti-Tunnel Positive-Progress Discipline, Anti-Slop Acid Test & Living Meet-in-the-Middle Maps:**
   Once a family of shortcuts has been closed by proven obstruction walls, every newly proposed `H<NNN>` must target either (a) an **unconditional positive stepping-stone theorem** (including well-calibrated toy models, benign parameter regimes such as $`q \ge 7`$, or intermediate milestones such as $`\mathcal{D}_n / n \to 0`$) or (b) a **constructive refutation** — never an isolated new obstruction wall without a genuinely new positive mechanism, and never a redundant conditional bridge to an equally hard open axiom.
   - **Anti-Slop Acid Test (Equivalent & Analogous Theorems):** Every proposed equivalence or analogy must pass a strict door-opening test: it is **valuable** only if it (i) acts as a cross-domain dictionary importing external machinery, (ii) logically decouples or weakens an existing obstruction, (iii) exposes a genuine contrast/phase transition invisible in the base case, or (iv) is explicitly tagged `[INDEPENDENT FORMALIZATION]` where no mechanical proof exists. Reject as `BLOCKER` slop any cosmetic repackaging of known predicates, disguised finite-`k` brute force (e.g., finite-depth certificates weaker than direct monotonicity), or chains of conditional bridges that leave the core open difficulty unchanged.
   - **Living Meet-in-the-Middle Maps:** On an open frontier where the full proof architecture is not yet known, avoid fabricating rigid top-down blueprints; instead maintain a compact, living `OR`-branch dependency map combining top-down reductions with bottom-up unconditional lemmas (meet-in-the-middle), updating branches only as verified theorems land.
