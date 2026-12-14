# GHProof — machine-checked reductions for the binary Goldbach problem

Companion repository for the paper

> **Zero-Pair Rigidity for Dirichlet $L$-Functions: the Reduction Ladder from
> Hypothesis $S$ to $R(A)$ and Binary Goldbach**

The paper is in [`paper/main.pdf`](paper/main.pdf); its LaTeX sources are in
[`paper/`](paper).  The Lean 4 library in this repository formalizes the algebraic
and finite-dimensional core of the paper and of the fixed-$h$ relative bound $W_1$
of Appendix E.  The approximate statements alone are not proofs; every theorem
quoted from the literature is labelled as an input in the paper and in the sources.

The repository URL is
<https://github.com/Larry76-code/Goldbach-Conjecture-Based-On-GRH>.

---

## What the paper proves (and what it does not)

The paper studies the conditional route to the binary Goldbach conjecture through
the spectral operator $T_N$ attached to Dirichlet $L$-functions modulo a squarefree
even integer $N$.  Its main results are:

* an elementary ladder $B_1 \Rightarrow S \Rightarrow \text{Goldbach}$, where $S$ is
  Li–Liu's spectral hypothesis and $B_1$ is the operator-norm condition
  $\|T_N\|\le C(\log N)^{-A}$ for some $A>0$;
* the equivalence $B_1 \Leftrightarrow R(A)$ (with exponent shift $c=0$) between the
  decay condition and a zero-pair rigidity statement;
* a quantitative localization of the remaining gap: the paired explicit formula
  reduces the distance to the family $2$-level density from $(\log N)^{4+A+\varepsilon}$
  to $(\log N)^{1+A+\varepsilon}$;
* a fixed-$h$ relative bound $W_1$ (Appendix E), strictly weaker than $B_1$, which
  already implies $G(N)\ge(1-1/(2\sqrt3))c_\varphi S(N)>0$, with an explicit constant
  and a machine-checked sufficiency proof.

**None of $S$, $B_1$, $R(A)$, $R$, $W_1$, $W_2$, $\mathrm{GRH}(N)$ or the binary
Goldbach conjecture is proved here.**  The main theorem is an equivalence between
hypotheses, i.e. a conditional reduction.  The analytic inputs (partial fractions of
$L'/L$, contour identities, the explicit formula) are cited from the literature or
recorded as assumptions; the finite-dimensional and algebraic deductions are proved
in Lean.

---

## Repository contents

* **`paper/`** — the paper: LaTeX sources, bibliography and the compiled `main.pdf`.
* **`GHProof/`** — the Lean 4 formalization (16 modules) and the root `GHProof.lean`.
* **`certs/`** — Arb / mpmath interval certificates for all numerical constants.
* **`scripts/`** — build, axiom-audit, certificate-audit and certificate-recomputation
  scripts.
* **`BUILD.md`** — the environment and the recorded verification run.
* **`PAPER_MAP.md`** — paper item ↔ Lean declaration correspondence.
* **`certs/CERTIFICATES.md`** — certificate file ↔ paper claim correspondence.

---

## Quick start

Prerequisites: [elan](https://github.com/leanprover/elan) (the Lean toolchain is
pinned by `lean-toolchain` and installed automatically), `git`, `python3`, and about
6 GB of disk for the mathlib build cache.  Network access is needed once, to download
mathlib and its prebuilt oleans.

```bash
git clone git@github.com:Larry76-code/Goldbach-Conjecture-Based-On-GRH.git
cd Goldbach-Conjecture-Based-On-GRH
make
```

`make` downloads the mathlib cache, builds the library sequentially and runs the
axiom audit and the certificate audit.  The sequential build is the default on purpose:
each module imports Mathlib, so a parallel build can exceed the memory of a typical
machine.  Machines with more memory can use `make build-parallel`.

On Windows (PowerShell):

```powershell
.\scripts\verify.ps1
```

Without `make`:

```bash
lake exe cache get
bash scripts/build_sequential.sh
python3 scripts/verify_build.py --log build.log
python3 scripts/verify_certs.py
```

If a local mathlib checkout at the pinned revision is already available, point the
`mathlib` requirement in `lakefile.toml` at it (a local path works in place of the git
URL) and run `lake build`.

The reference environment is Lean `v4.37.0-rc1` with mathlib
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`; both are pinned in the repository.

---

## Verification

`make` (equivalently `scripts/verify.sh` or `scripts/verify.ps1`) performs three checks:

1. **Build.** Each module ends with `#print axioms` commands, so the build log is also
   an axiom audit.
2. **No escape hatches.** `scripts/verify_build.py` strips comments from every Lean
   file and rejects `sorry`, `admit`, `native_decide`, `implemented_by`, `unsafe`,
   and `axiom`/`opaque` declarations.  It also checks that every axiom report lists
   only `propext`, `Classical.choice` and `Quot.sound`.
3. **Certificates.** `scripts/verify_certs.py` reads every certificate in `certs/`,
   checks its structural invariants, re-evaluates the recorded symbolic expressions
   (with python-flint when available, otherwise mpmath), and verifies the E3 anchor
   identity at all four anchor moduli.

For the current tree the checks report:

```
scanned 17 Lean files
build log: 184 axiom reports parsed
OK: no sorry/admit/axiom escape hatches; axioms are within
    ['Classical.choice', 'Quot.sound', 'choice', 'propext']

ALL CERTIFICATES PASS (201 checks over 30 files; flint=True, mpmath=True)
```

CI (`.github/workflows/ci.yml`) runs the same checks on every push.

---

## The machine-checked core

| Module | Content |
|---|---|
| `GHProof.Ladder` | elementary ladder $B_1\Rightarrow S$: $\eta$-substitution, $h>0$, threshold inequality, $\eta\to0$ |
| `GHProof.E1E6` | objects and finite identities behind E1–E6: odd orthogonality, partial-fraction rearrangement, $T_N=P_N-D_N-K_N$, Rayleigh/Gram core, the $c=0$ map |
| `GHProof.FiniteCore` | finite geometric synthesis, square-sum identities, positivity/monotonicity of $C_{\mathrm{abs}}$ |
| `GHProof.BlockIdentity` | block objects $P,D,M$ and the identity $P=D-M$ (documented statement-only module) |
| `GHProof.Newton` | Newton–Girard identities and the D2 equivalence |
| `GHProof.Compression` | Schatten compression; Hilbert–Schmidt case proved, general Schatten-$p$ recorded as a statement |
| `GHProof.CycleClasses` | cyclic-class classification of the fourth-moment trace |
| `GHProof.PositiveSublemmas` | positive sublemmas on the $D$-side and Bernstein factors |
| `GHProof.CrossMap` | the equivalence bridge: $R(A)\Rightarrow B_1$ (conditional), family identities, E3 anchors |
| `GHProof.Reduction`, `Statement`, `PairedExplicit`, `WeilIdentity`, `PSD` | integrated finite cores of E1–E6 and of the quantitative gap: PSD/Gram lemmas, paired-window decomposition and cross bounds, finite discrete Weil identity, variance identities, Lemma D |
| `GHProof.W1Sufficiency` | sufficiency of the fixed-$h$ relative bound: $G\ge(1-1/(2\sqrt3))cS$ and the fixed-$h$ dictionary |
| `GHProof.W1Spec` | abstract statements of $W_1$, $W_2$ and $S$; $W_2\Rightarrow G>0$ |

`PAPER_MAP.md` gives the theorem-by-theorem correspondence with the paper.
**Statement-only** items (declarations named `*Statement` or `*Stmt`, and
`def ... : Prop` hooks) reproduce statements whose proofs live in the analytic
literature or are too large to formalize here; they are documented as such in the
source and are never used as if they were proved.

---

## Certificates

`certs/` contains the interval certificates quoted in the paper.  The main families are:

* E3 anchor table and independent recomputation: `e3_core.json`, `ANCHOR_BASE.json`;
* $C'$ scalars: `Cprime_S.json`, `Cprime_constants.json`, `ANCHOR_arb_Cprime_bounds.json`, `ANCHOR_arb_S_N.json`;
* paired explicit formula: `Paired_*.json`;
* family identity: `WeilFamily_certs.json`;
* PSD / Lemma D / Bernstein factors: `PSD_*.json`, `bernstein_*.json`;
* other finite anchors: `ladder_eta30030.json`, `E3_anchor.json`, `block_identity_probe.json`, `ratio_newton.json`, `geometric_series.json`, `rayleigh_example.json`, `schur_const.json`;
* fixed-$h$ relative bound: `W1_H0.json` and its independent 512-bit recomputation `W1_H0_recheck512.json`.

`certs/CERTIFICATES.md` maps each file to the paper claim it supports.
`scripts/verify_certs.py` is the independent re-check shipped here; the constants of
$W_1$ can be recomputed with `python3 scripts/w1_constants.py` (requires
`python-flint`).

---

## Repository layout

```
lakefile.toml        Lean package definition (mathlib pinned)
lean-toolchain       pinned Lean toolchain
GHProof.lean         library root (imports all modules)
GHProof/             the 16 formalization modules
certs/               Arb / mpmath certificates (JSON) + CERTIFICATES.md
paper/               paper sources + main.pdf
scripts/             build, verification and certificate scripts
Makefile             build + verify targets
BUILD.md             reference build / verification record
PAPER_MAP.md         paper item ↔ Lean declaration correspondence
```

---

## Status and honesty notes

* The library is a **conditional reduction**: it does not prove $S$, $B_1$, $R(A)$,
  $W_1$ or the binary Goldbach conjecture.  The machine-checked part is the algebraic
  and finite-dimensional core of the equivalences and of the $W_1$ sufficiency; the
  analytic inputs are cited.
* `GHProof.BlockIdentity` is a documented statement-only module: its object definitions
  are formalized, its central identities are kept as `Prop` statements.
* `GHProof.Compression` formalizes the Hilbert–Schmidt ($p=2$) case; the general
  Schatten-$p$ version is not in mathlib and is recorded as a statement.
* The fixed-$h$ proof shows that $B_1$ is sufficient but not minimal; it does not
  remove the analytic obstruction that separates the current literature from the
  family $2$-level density.

## Citation

```
The GH-Proof Collaboration.  Zero-Pair Rigidity for Dirichlet L-Functions:
the Reduction Ladder from Hypothesis S to R(A) and Binary Goldbach.  Preprint, 2026.
```

BibTeX metadata is in `CITATION.cff`.

## License

Apache-2.0 (see `LICENSE`).
