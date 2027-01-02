# Capstone Preprint Bundle (`H020`--`H022` & 11-Wall `H014`--`H022` Synthesis for `q >= 5`)

Self-contained **arXiv** (`math.NT`, secondary `math.DS` / `cs.LO`) and **Hexagon** (`hexagonmath.org`) LaTeX capstone completing the strictly `q >= 5` generalized Krasikov--Lagarias trilogy (`papers/h014_h016/`, `papers/h017_h019/`, `papers/h020_h022/`). It formalizes and proves `H020`--`H022` (`5` new Lean 4 + `Mathlib4 v4.37.1` modules, `14,964` lines, `95` public theorems + `146` public lemmas = `241` proved public declarations plus `28` private helper lemmas, `0` `sorry`, `0` warnings, `0` custom axioms) and consolidates the complete **11-Wall (`W1`--`W11`)** obstruction and frontier ledger across the entire `H014`--`H022` `q >= 5` arc (`16` modules, `38,217` lines, `1,026` public + `56` private proved declarations):

- `main.tex` -- Complete standalone manuscript (`\documentclass[11pt]{article}`, 100% pure ASCII, standard arXiv TeXLive packages only, zero undefined citations/references, zero non-ASCII bytes).
- `references.bib` -- Pure-ASCII BibTeX bibliography (`24` verified primary-source entries, zero uncited keys).
- `figures/` -- Local copies of all `5` publication figures from `H020`, `H021`, and `H022`.
- `main.pdf` -- Compiled PDF preview rendered via `pdflatex` + `bibtex`.

## Submission & Build Instructions

### Option 1 -- Local TeXLive / MiKTeX Build
```bash
cd papers/h020_h022
pdflatex main.tex
bibtex main
pdflatex main.tex
pdflatex main.tex
```

### Option 2 -- arXiv (`math.NT`) Submission Package
arXiv expects the pure-ASCII LaTeX source, figures, and compiled `main.bbl` (omitting `main.pdf`, `.aux`, `.log`, `.out`, and `.blg`):
```bash
cd papers/h020_h022
pdflatex main.tex && bibtex main && pdflatex main.tex && pdflatex main.tex
zip -r h020_h022_arxiv_source.zip main.tex main.bbl figures/
```

### Option 3 -- Hexagon (`hexagonmath.org`) & Palomar (`palomar-registry.org`) Submission
- **Hexagon (`hexagonmath.org`):** Upload the compiled `main.pdf` together with the LaTeX bundle above. Section 8 of `main.tex` includes an explicit human/AI contribution and mechanical-verification disclosure statement matching Hexagon provenance norms.
- **Palomar Registry (`palomar-registry.org`):** Machine-checkable `v0.4` metadata and headline-theorem alignment for the complete `CollatzAnalytic` formalization are maintained in [formal_mathlib/formalization.yaml](../../formal_mathlib/formalization.yaml) and [formal_mathlib/palomar/README.md](../../formal_mathlib/palomar/README.md) (`0` `sorry`, strictly `[propext, Classical.choice, Quot.sound]`).

## Scope & Verification Baseline
- **Lean 4 + `Mathlib4` (`v4.37.1`):** `H020MultistepNoGoAndLpBridges.lean`, `H021WallsAndCollapse.lean`, `H021ExactFrontierAndColdPoints.lean`, `H021LogFiberKLDeficit.lean`, and `H022Wall11AndFeketeEntropy.lean` (`6,487` Lake jobs across all `20` `CollatzAnalytic` modules, `0` errors, `0` warnings, `0` `sorry`, every audited public theorem/lemma strictly inside `[propext, Classical.choice, Quot.sound]`).
- **Exact Python Oracles (`Fraction` + `float64`):** `research/H020_multistep_nogo_and_lp_bridges/`, `research/H021_exact_frontier_and_kl_deficit/`, and `research/H022_wall11_and_fekete_entropy/` (`16/16` non-circular unit tests passing, exact rational `0/1` identities and machine-precision `<= 5.11e-15` float64 parity).
- **Epistemic Integrity:** Explicitly separates `[PROVEN]` unconditional walls (`W1`--`W11`), exact frontier equivalences, Fekete subadditivity, and cofinal reductions from `[EMPIRICAL]` diagnostics (`exp(-c*sqrt(n))` scaling of `delta_n`) and `[OPEN]` irreducible analytic inputs (`ColdPointExclusionQ` along a cofinal sequence, or multiscale `M1` deficit summability + `SparseWordKernelQ`).
