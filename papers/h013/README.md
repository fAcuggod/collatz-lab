# Preprint Bundle (`H013`)

Self-contained arXiv (`math.NT`, secondary `math.DS` / `cs.LO`) and Overleaf LaTeX source for the revised `H013` preprint, reframed strictly along the axis orthogonal to `u/fourier_wren` (Oct 2026, rStation Paper 14 v3) and N. El Jaouhari (Nov 2026, Zenodo `10.5281/zenodo.24143728`) --- generalized `qn + c` unit-group orbit structure and `3n +- 1` conjugacy (`T5c`), exact transcritical bifurcation at `q = 4` and branching-process infeasibility wall (`T5d`, recovering Kontorovich--Lagarias 2010 Theorem 8.10 at `q = 5`), explicit universal spread bound $`4^{3^{k-1}-1}`$, standalone finite-level `H010` marginal consistency (`T5a`), and multi-`q` Rust scaling probing open `O(1/k)` sharpness:

- `main.tex` -- Complete manuscript (`\documentclass[11pt]{article}`, pure ASCII, standard arXiv TeXLive packages only, zero `hyperref`/overfull warnings).
- `references.bib` -- Pure-ASCII BibTeX bibliography (`13` verified entries, zero uncited keys).
- `figures/` -- Local copies of all three `H013` summary figures (`h013_fig1_kl_h010_bridge.png`, `h013_fig2_oscillation_decay.png`, `h013_fig3_q_phase_dichotomy.png`).
- `main.pdf` -- Compiled PDF preview rendered via `pdflatex` + `bibtex`.

## Compilation Instructions

### Option 1 -- Local TeXLive / MiKTeX Build
```bash
cd papers/h013
pdflatex main.tex
bibtex main
pdflatex main.tex
pdflatex main.tex
```

### Option 2 -- arXiv (`math.NT`) Submission Package
arXiv expects the LaTeX source, figures, and compiled `main.bbl` (omitting `main.pdf`, `.aux`, `.log`, `.out`, and `.blg`):
```bash
cd papers/h013
pdflatex main.tex && bibtex main && pdflatex main.tex && pdflatex main.tex
zip -r h013_arxiv_source.zip main.tex main.bbl figures/
```

## Notes
- The bundled PNGs use the dark scientific theme matching `research/H013_kl_spine_duality/figures/`. For print-ready journal pages, light-background figures can be regenerated from the exact same `native_results.json` and `results_summary.json` datasets.
- Code, Rust (`h013-kl-duality`), and Lean 4 + Mathlib4 (`formal_mathlib/`, `166` public theorems/lemmas, `0` warnings, `0` `sorry`) verification baseline: `H013` in `collatz-lab` (`formal_mathlib/CollatzAnalytic/H013*.lean`).
- Recommended arXiv primary/secondary categories: `math.NT` (Number Theory), secondary `math.DS` (Dynamical Systems) and `cs.LO` (Logic in Computer Science).
