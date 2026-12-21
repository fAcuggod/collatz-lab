# Preprint Bundle (`H010--H012`)

Self-contained arXiv / Overleaf LaTeX source for the `H010--H012` inverse Syracuse transfer, duality, and generalized affine dynamics sequence:

- `main.tex` -- Complete manuscript (`\documentclass[11pt]{article}`, pure ASCII, standard arXiv TeXLive packages only).
- `references.bib` -- Pure-ASCII BibTeX bibliography (`6` verified entries, zero uncited keys).
- `figures/` -- Local copies of all `H010--H012` summary figures (`10` PNGs total, including `h012_fig5_a1_tail_control.png` for the `H012` Section 2.5 high-`N_prim` `3n+1 (a=1)` addendum).

## Compilation Instructions

### Option 1 -- Overleaf or arXiv Upload
Zip the entire `paper/h010_h012/` directory (`main.tex`, `references.bib`, `figures/*.png`) and upload directly to Overleaf or arXiv (`pdflatex` + `bibtex`; omit `main.pdf` when uploading to arXiv).

### Option 2 -- Local TeXLive / MiKTeX Build
```bash
cd paper/h010_h012
pdflatex main.tex
bibtex main
pdflatex main.tex
pdflatex main.tex
```

*(Note: `main.pdf` is included for rendered preview on GitHub; omit `main.pdf` and upload sources + generated `.bbl` when submitting to arXiv.)*

## Notes
- The bundled PNGs use the dark scientific theme matching the repository figures. For print-ready journal pages, re-render light-background versions without altering the underlying datasets.
- Commit baseline at drafting time: `2100297` (`H012` closed with Section 2.5 addendum).
