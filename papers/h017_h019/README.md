# Preprint Bundle (`H017`--`H019`: Entropic Barriers & Conditional Convergence Reductions for `q >= 5`)

Self-contained arXiv (`math.NT`, secondary `math.DS` / `cs.LO`) and Overleaf LaTeX sequel to `papers/h014_h016/` synthesizing our strictly `q >= 5` obstruction theory and conditional generalized Krasikov--Lagarias convergence reductions across `H017`, `H018`, `H018DarkBandG3ANoGo`, and `H019` (`5` Lean 4 + `Mathlib4` modules, `10,499` lines, `85` public theorems and `190` public lemmas = `275` proved public declarations plus `2` private helper lemmas, `0` `sorry`, `0` custom axioms, and `3` zero-dependency Rust scaling crates):

- `main.tex` -- Complete standalone manuscript (`\documentclass[11pt]{article}`, pure ASCII, standard arXiv TeXLive packages only, zero `hyperref`/overfull warnings).
- `references.bib` -- Pure-ASCII BibTeX bibliography (`19` verified primary-source entries, zero uncited keys).
- `figures/` -- Local copies of all `6` summary figures from `H017`, `H018`, and `H019`.
- `main.pdf` -- Compiled PDF preview rendered via `pdflatex` + `bibtex`.

## Compilation Instructions

### Option 1 -- Local TeXLive / MiKTeX Build
```bash
cd papers/h017_h019
pdflatex main.tex
bibtex main
pdflatex main.tex
pdflatex main.tex
```

### Option 2 -- arXiv (`math.NT`) Submission Package
arXiv expects the LaTeX source, figures, and compiled `main.bbl` (omitting `main.pdf`, `.aux`, `.log`, `.out`, and `.blg`):
```bash
cd papers/h017_h019
pdflatex main.tex && bibtex main && pdflatex main.tex && pdflatex main.tex
zip -r h017_h019_arxiv_source.zip main.tex main.bbl figures/
```

## Scope & Verification Baseline
- **Lean 4 + `Mathlib4` (`v4.37.1`):** `formal_mathlib/CollatzAnalytic/H017SpineSpreadingAndCoreWitness.lean`, `H018EntropicPhaseAndDarkBand.lean`, `H018DarkBandG3ANoGo.lean`, `H018SparseWordKernelAndCoreWitness.lean`, and `H019Wall6AndTailL2Bridge.lean` (`6,461` Lake jobs, `0` errors, `0` warnings, `0` `sorry`, all audited declarations strictly `[propext, Classical.choice, Quot.sound]`).
- **External Tier-2 Cloud Verification:** `EvanOman/collatz-lean` `Wave 252` (`7817f37928dd53fe4628e32257f5c347eff6f903`, Lean `v4.36.0`) independently kernel-verified via GitHub Actions Runs `52401867983` and `52438530028` (`0` static scan hits, `5/5` theorems strictly `[propext, Classical.choice, Quot.sound]`), matched definition-by-definition as the interface `BiasedQuasipolyFourierDecayQ`.
- **Rust Engines (`#![forbid(unsafe_code)]`, `std` + `collatz-core` only):** `h017-spine-mixing`, `h018-sparse-kernel`, and `h019-balanced-tail` (Python oracle parity `<= 7.77e-15`, peak RSS `<= 2.97 GiB` / `3,040.03 MiB`, `0` `clippy` warnings).
- **Epistemic Integrity:** Clearly distinguishes `[PROVEN]` unconditional walls (`M2`, `1E`, `D2`/`D2+`, `D3`, `W6`) and conditional implications (`B4-R`, `T1`--`T2`) from `[OPEN]` analytical bricks (`TailCollisionL2Q`, `SparseWordKernelQ`) and `[EMPIRICAL]` diagnostics (including `H019-b`'s refuted left-vs.-right ballot prediction and monotone off-diagonal growth).
