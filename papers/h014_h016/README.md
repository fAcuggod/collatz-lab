# Preprint Bundle (`H014`--`H016`: Generalized `q >= 5` Theory)

Self-contained arXiv (`math.NT`, secondary `math.DS` / `cs.LO`) and Overleaf LaTeX source synthesizing our strictly `q >= 5` generalized Syracuse and Krasikov--Lagarias theory across `H014`, `H015`, and `H016` (`6` Lean 4 + `Mathlib4` modules, `12,754` lines, `515` public theorems and lemmas plus `26` private helper lemmas, `0` `sorry`, `0` custom axioms, and `3` zero-dependency Rust scaling crates):

- `main.tex` -- Complete standalone manuscript (`\documentclass[11pt]{article}`, pure ASCII, standard arXiv TeXLive packages only, zero `hyperref`/overfull warnings).
- `references.bib` -- Pure-ASCII BibTeX bibliography (`19` verified primary-source entries, zero uncited keys).
- `figures/` -- Local copies of all `8` summary figures from `H014`, `H015`, and `H016`.
- `main.pdf` -- Compiled PDF preview rendered via `pdflatex` + `bibtex`.

## Compilation Instructions

### Option 1 -- Local TeXLive / MiKTeX Build
```bash
cd papers/h014_h016
pdflatex main.tex
bibtex main
pdflatex main.tex
pdflatex main.tex
```

### Option 2 -- arXiv (`math.NT`) Submission Package
arXiv expects the LaTeX source, figures, and compiled `main.bbl` (omitting `main.pdf`, `.aux`, `.log`, `.out`, and `.blg`):
```bash
cd papers/h014_h016
pdflatex main.tex && bibtex main && pdflatex main.tex && pdflatex main.tex
zip -r h014_h016_arxiv_source.zip main.tex main.bbl figures/
```

## Scope & Verification Baseline
- **Lean 4 + `Mathlib4` (`v4.37.1`):** `formal_mathlib/CollatzAnalytic/H014*.lean`, `H015*.lean`, `H016*.lean` (`6,451` Lake jobs, `0` errors, `0` warnings, `0` `sorry`, all audited declarations strictly `[propext, Classical.choice, Quot.sound]`).
- **Rust Engines (`#![forbid(unsafe_code)]`, `std` + `collatz-core` only):** `h014-adic-measure`, `h015-kl-tilted-dual`, and `h016-golden-bridge` (`30/30` crate tests pass, `0` `clippy` warnings, peak RSS `<= 1.31 GiB`, Python bit-parity `<= 1.54e-12`).
- **Prior-Art Separation:** Strictly `q >= 5` orthogonal axis, explicitly attributing `q = 3` breakthroughs to `u/fourier_wren` (Oct 2026), N. El Jaouhari (Nov 2026), and S. A. R. Ali (Nov 2026); `q >= 5` unformalized singularity to A. D. Chronopoulos (Aug 2026); and the `5x + 1` stochastic branching exponent `0.650919` to A. V. Kontorovich and J. C. Lagarias (2010, Theorem 8.10).
