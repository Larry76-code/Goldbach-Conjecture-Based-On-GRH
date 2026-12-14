/-
  Abstract statements of the three targets used in Appendix E.

  W1:  the fixed-h relative bound  ||T_N|| <= c * S(N), with zero-free parameter
       1 - eta, where eta = EtaW1 H0 logN N S = H0^2 * logN^3 / (N*S).
  W2:  the single-quadratic-form positive-proportional lower bound
       qform <= (1-delta) * cphi * S  (so G = cphi*S - qform > 0).
  S:   the family version, where the width parameter h = h(N) tends to infinity;
       eta = EtaS h logN N S = h^2 * logN^3 / (N*S).

  ZeroFree : R -> Prop is an abstract zero-free region predicate, applied
  to the real parameter 1 - eta (the relative width).  No analytic object
  X_N or T_N is constructed: the three targets are kept as abstract
  propositions, which is enough to state the bookkeeping W1 -> W2 -> positivity.
-/
import Mathlib

set_option linter.unusedVariables false

namespace GHProof.W1Spec

/-- The W1 zero-free parameter: fixed H0, eta = H0^2 * logN^3 / (N*S). -/
noncomputable def EtaW1 (H0 logN N S : ℝ) : ℝ := H0 ^ 2 * logN ^ 3 / (N * S)

/-- The S zero-free parameter: width h, eta = h^2 * logN^3 / (N*S). -/
noncomputable def EtaS (h logN N S : ℝ) : ℝ := h ^ 2 * logN ^ 3 / (N * S)

/-- W1 (fixed H0): the zero-free relative bound at the relative width
1 - EtaW1 H0 logN N S. -/
def W1 (ZeroFree : ℝ → Prop) (H0 logN N S : ℝ) : Prop :=
  ZeroFree (1 - EtaW1 H0 logN N S)

/-- W2: single quadratic form positive-proportional lower bound
qform <= (1-delta) * cphi * S (with 0 < delta < 1, 0 < cphi). -/
def W2 (qform cphi S delta : ℝ) : Prop := qform ≤ (1 - delta) * cphi * S

/-- S (family with h = h(N)): the zero-free region at the relative width
1 - EtaS h logN N S; the family parameter h = h(N) tends to infinity. -/
def SHyp (ZeroFree : ℝ → Prop) (h logN N S : ℝ) : Prop :=
  ZeroFree (1 - EtaS h logN N S)

/-- Bookkeeping from W2 to positivity of the gap: a positive-proportional lower
bound for a single quadratic form forces G = cphi*S - qform > 0. -/
theorem spec_implication_W2_to_pos (qform cphi S delta : ℝ)
    (hdelta0 : 0 < delta) (hdelta1 : delta < 1)
    (hcphi : 0 < cphi) (hS : 0 < S)
    (hW2 : W2 qform cphi S delta) :
    0 < cphi * S - qform := by
  unfold W2 at hW2
  have hcs : 0 < cphi * S := mul_pos hcphi hS
  nlinarith

-- Axiom audit: the theorem below must report only the three standard axioms.
#print axioms spec_implication_W2_to_pos

end GHProof.W1Spec
