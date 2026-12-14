import GHProof.Ladder
import GHProof.E1E6
import GHProof.FiniteCore
import GHProof.BlockIdentity
import GHProof.Newton
import GHProof.Compression
import GHProof.CycleClasses
import GHProof.PositiveSublemmas
import GHProof.CrossMap
import GHProof.Reduction
import GHProof.Statement
import GHProof.PairedExplicit
import GHProof.WeilIdentity
import GHProof.PSD
import GHProof.W1Sufficiency
import GHProof.W1Spec

/-!
# GHProof — machine-checked core of the S ⇒ R(A) reduction

Lean 4 (mathlib-only) formalization accompanying the paper
*From a Spectral Hypothesis to Zero-Pair Rigidity*.

Every module closes with `#print axioms` commands, so a plain `lake build` prints the
axiom dependencies of every exported declaration. Project policy: **no `sorry`** —
all declarations must depend only on `propext`, `Classical.choice`, `Quot.sound`.

Module map: see README.md and PAPER_MAP.md. Appendix E of the paper states the
fixed-h relative bound W1; its sufficiency proof is in GHProof.W1Sufficiency and
its abstract statement is in GHProof.W1Spec.
-/
