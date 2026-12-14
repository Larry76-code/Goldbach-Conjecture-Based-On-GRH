# The paper

**Zero-Pair Rigidity for Dirichlet $L$-Functions: the Reduction Ladder from
Hypothesis $S$ to $R(A)$ and Binary Goldbach**

`main.pdf` is the compiled paper; its LaTeX sources are `main.tex`, `sections/`,
and `refs.bib`.

The paper states the main reduction, the equivalence $B_1\Leftrightarrow R(A)$,
the quantitative gap, and (Appendix E) the fixed-$h$ relative bound $W_1$ with its
explicit constants.  The Lean library and the interval certificates that support the
paper are in the repository root; see `../README.md`.

## Build

With TeX Live 2026:

```bash
latexmk -pdf main.tex
```

The paper uses `amsmath`, `amsthm`, `booktabs`, `enumitem`, `hyperref`, `url` and
`microtype`.
