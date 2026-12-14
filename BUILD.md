# Build and verification record

This file records a complete, reproducible build of the library, as evidence that the
repository builds and that the no-`sorry` policy holds.  It also records the
certificate audit and the paper build.

## Environment

| item | value |
|---|---|
| Lean toolchain | `leanprover/lean4:v4.37.0-rc1` (pinned by `lean-toolchain`) |
| mathlib revision | `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` (pinned by `lakefile.toml`) |
| OS | Windows 11, 32 GB RAM |
| build command | `scripts/build_sequential.ps1` (`lake build` module by module, then the root) |
| python | 3.12 with `python-flint` and `mpmath` for the certificate audit |

> The build is sequential on purpose: every module imports Mathlib, so a parallel
> `lake build` can exceed the memory of a typical machine.  The sequential script keeps
> the peak near 5 GB.  On a machine with more memory, `lake build` can be used directly.

## Module results

All sixteen library modules and the root module compile:

```
GHProof.Ladder            exit=0
GHProof.E1E6              exit=0
GHProof.FiniteCore        exit=0
GHProof.BlockIdentity     exit=0
GHProof.Newton            exit=0
GHProof.Compression       exit=0
GHProof.CycleClasses      exit=0
GHProof.PositiveSublemmas exit=0
GHProof.CrossMap          exit=0
GHProof.Reduction         exit=0
GHProof.Statement         exit=0
GHProof.PairedExplicit    exit=0
GHProof.WeilIdentity      exit=0
GHProof.PSD               exit=0
GHProof.W1Sufficiency     exit=0
GHProof.W1Spec            exit=0
GHProof (root)            exit=0
```

## Axiom and no-sorry audit

`scripts/verify_build.py --log build.log` reports

```
scanned 17 Lean files
build log: 184 axiom reports parsed

OK: no sorry/admit/axiom escape hatches; axioms are within ['Classical.choice', 'Quot.sound', 'choice', 'propext']
```

Every `#print axioms` line printed during the build lists only `propext`,
`Classical.choice`/`choice` and `Quot.sound`.  The string `sorryAx` does not occur in
the build log, and no Lean source contains a `sorry`, `admit`, `native_decide`,
`implemented_by`, `unsafe`, or `axiom`/`opaque` declaration (comments are stripped
before scanning).

## Certificate audit

`scripts/verify_certs.py` reads every JSON certificate in `certs/`, checks the
recorded intervals and checks the E3 anchor identity.  It reports

```
ALL CERTIFICATES PASS (201 checks over 30 files; flint=True, mpmath=True)
```

The constants of Appendix E are in `certs/W1_H0.json`;
`certs/W1_H0_recheck512.json` records an independent 512-bit recomputation.  The
script `scripts/w1_constants.py` recomputes the four constants and compares them with
the certificate.

## Paper

The paper is `paper/main.pdf`.  It is rebuilt from the sources by

```bash
cd paper && latexmk -pdf main.tex
```

with TeX Live 2026.

## Note on the reference run

The recorded run used a local mirror of mathlib at the pinned revision.  The Lean
sources, the toolchain pin and the mathlib revision are exactly those in the
repository; on a fresh machine, `lake exe cache get` supplies the same oleans.
