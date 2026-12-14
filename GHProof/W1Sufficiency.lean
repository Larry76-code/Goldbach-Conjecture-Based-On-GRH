/-
  The fixed-h relative bound W1: sufficiency of the operator-norm inequality

      ||T_N|| <= c * S(N),        c = 1 / (sqrt 3 * H_0),   H_0 = 2 C_Q / c_phi.

  Setting.  S c CQ G q T QN : R, with H0 := 2*CQ/c inlined in the hypothesis hT.
  Assumptions:

      0 < S,  0 < c,  0 < CQ,  0 <= QN,  QN <= CQ,  0 <= T,
      T <= S / (sqrt 3 * H0),   |q| <= QN * T,   G = c*S - q.

  Conclusions:

    * w1_sufficiency        :  G >= (2/3) * (c*S)  and  0 < G;
    * w1_sufficiency_sharp  :  G >= (1 - 1/(2*sqrt 3)) * (c*S)  and  0 < G,
      the exact coefficient 1 - 1/(2*sqrt 3) ~ 0.7113 of this route;
    * w1_of_zeroFreeWidth   :  the fixed-h dictionary substitution
      eta <= 1/4, T <= S/(2*H0*sqrt(1-eta))  ==>  T <= S/(sqrt 3 * H0).

  Proof route:

      G = cS - q >= cS - |q| >= cS - QN*T >= cS - CQ*T
        >= cS - CQ*S/(sqrt 3 * H0)
         = cS - cS/(2*sqrt 3)            -- H0 = 2*CQ/c
         = (1 - 1/(2*sqrt 3)) * cS > 0,

  and cS/(2*sqrt 3) <= cS/3 (because 2*sqrt 3 >= 3, i.e. 12 >= 9) yields the
  weaker constant 2/3.  The #print axioms audit at the end of the file certifies
  that only the three standard axioms are used; an audit of a theorem covers its
  helper lemmas transitively.
-/
import Mathlib

set_option linter.unusedVariables false

namespace GHProof.W1Sufficiency

/-- Shared chain of the W1 route: from the W1 hypotheses (with H0 = 2*CQ/c
inlined in hT) one gets G >= c*S - c*S/(2*sqrt 3). -/
private theorem w1_chain (S c CQ G q T QN : ℝ)
    (hc : 0 < c) (hCQ : 0 < CQ)
    (hQ : QN ≤ CQ) (hT0 : 0 ≤ T)
    (hT : T ≤ S / (Real.sqrt 3 * (2 * CQ / c)))
    (hq : |q| ≤ QN * T) (hG : G = c * S - q) :
    c * S - c * S / (2 * Real.sqrt 3) ≤ G := by
  -- 1) q <= |q| <= QN*T
  have h1 : q ≤ QN * T := by
    have h := le_abs_self q
    linarith
  -- 2) QN*T <= CQ*T  (T >= 0, QN <= CQ)
  have h2 : QN * T ≤ CQ * T := mul_le_mul_of_nonneg_right hQ hT0
  -- 3) CQ*T <= c*S/(2*sqrt 3)
  have h3 : CQ * T ≤ c * S / (2 * Real.sqrt 3) := by
    have h3a : CQ * T ≤ CQ * (S / (Real.sqrt 3 * (2 * CQ / c))) :=
      mul_le_mul_of_nonneg_left hT (le_of_lt hCQ)
    have h3b : CQ * (S / (Real.sqrt 3 * (2 * CQ / c))) = c * S / (2 * Real.sqrt 3) := by
      field_simp
    linarith
  -- assemble the chain
  have hG1 : c * S - QN * T ≤ G := by linarith
  have hG2 : c * S - CQ * T ≤ c * S - QN * T := by linarith
  have hG3 : c * S - c * S / (2 * Real.sqrt 3) ≤ c * S - CQ * T := by linarith
  linarith

/-- c*S/(2*sqrt 3) <= c*S/3, i.e. 2*sqrt 3 >= 3 (from 12 >= 9). -/
private theorem div_sqrt3_le_div_three (S c : ℝ) (hc : 0 < c) (hS : 0 < S) :
    c * S / (2 * Real.sqrt 3) ≤ c * S / 3 := by
  have h3le : (3:ℝ) ≤ 2 * Real.sqrt 3 := by
    have hs : (2 * Real.sqrt 3)^2 = (12:ℝ) := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
      norm_num
    nlinarith [Real.sqrt_nonneg 3, hs]
  rw [div_le_div_iff₀ (by positivity : (0:ℝ) < 2 * Real.sqrt 3)
    (by norm_num : (0:ℝ) < 3)]
  have hcs : 0 ≤ c * S := le_of_lt (mul_pos hc hS)
  nlinarith

/-- W1 sufficiency, constant 2/3: the relative lower bound G >= (2/3)*(c*S) and
the positivity 0 < G, where G = c*S - q and H0 := 2*CQ/c is inlined in hT. -/
theorem w1_sufficiency (S c CQ G q T QN : ℝ)
    (hS : 0 < S) (hc : 0 < c) (hCQ : 0 < CQ)
    (hQN : 0 ≤ QN) (hQ : QN ≤ CQ)
    (hT0 : 0 ≤ T)
    (hT : T ≤ S / (Real.sqrt 3 * (2 * CQ / c)))
    (hq : |q| ≤ QN * T)
    (hG : G = c * S - q) :
    G ≥ (2 / 3) * (c * S) ∧ 0 < G := by
  have hchain : c * S - c * S / (2 * Real.sqrt 3) ≤ G :=
    w1_chain S c CQ G q T QN hc hCQ hQ hT0 hT hq hG
  have h4 : c * S / (2 * Real.sqrt 3) ≤ c * S / 3 :=
    div_sqrt3_le_div_three S c hc hS
  have hpos : (0:ℝ) < (2 / 3) * (c * S) := by
    have hcs : 0 < c * S := mul_pos hc hS
    nlinarith
  constructor
  · linarith
  · linarith

/-- W1 sufficiency with the exact coefficient 1 - 1/(2*sqrt 3) ~ 0.7113:
G >= (1 - 1/(2*sqrt 3)) * (c*S) and 0 < G. -/
theorem w1_sufficiency_sharp (S c CQ G q T QN : ℝ)
    (hS : 0 < S) (hc : 0 < c) (hCQ : 0 < CQ)
    (hQN : 0 ≤ QN) (hQ : QN ≤ CQ)
    (hT0 : 0 ≤ T)
    (hT : T ≤ S / (Real.sqrt 3 * (2 * CQ / c)))
    (hq : |q| ≤ QN * T)
    (hG : G = c * S - q) :
    G ≥ (1 - 1 / (2 * Real.sqrt 3)) * (c * S) ∧ 0 < G := by
  have hchain : c * S - c * S / (2 * Real.sqrt 3) ≤ G :=
    w1_chain S c CQ G q T QN hc hCQ hQ hT0 hT hq hG
  have hEq : (1 - 1 / (2 * Real.sqrt 3)) * (c * S)
      = c * S - c * S / (2 * Real.sqrt 3) := by
    field_simp
  have hcoef : (0:ℝ) < 1 - 1 / (2 * Real.sqrt 3) := by
    have h1 : (1:ℝ) ≤ Real.sqrt 3 := Real.one_le_sqrt.mpr (by norm_num)
    have hpos : (0:ℝ) < 2 * Real.sqrt 3 := by positivity
    have hlt : (1:ℝ) < 2 * Real.sqrt 3 := by linarith
    have hinv : 1 / (2 * Real.sqrt 3) < 1 := by
      rw [div_lt_iff₀ hpos]
      linarith
    linarith
  have hcs : 0 < c * S := mul_pos hc hS
  have hposG : (0:ℝ) < (1 - 1 / (2 * Real.sqrt 3)) * (c * S) := mul_pos hcoef hcs
  constructor
  · linarith
  · linarith

/-- Wrapper: fixed-h dictionary substitution.  If the zero-free region is
eta <= 1/4 and T <= S / (2*H0*sqrt(1-eta)), then T <= S / (sqrt 3 * H0)
follows, because 1-eta >= 3/4 implies sqrt(1-eta) >= sqrt 3 / 2, hence
2*H0*sqrt(1-eta) >= sqrt 3 * H0. -/
theorem w1_of_zeroFreeWidth (S H0 eta T : ℝ)
    (hS : 0 < S) (hH0 : 0 < H0)
    (heta0 : 0 ≤ eta) (heta : eta ≤ 1 / 4)
    (hT : T ≤ S / (2 * H0 * Real.sqrt (1 - eta))) :
    T ≤ S / (Real.sqrt 3 * H0) := by
  have h34 : (3:ℝ) / 4 ≤ 1 - eta := by linarith
  have hsqrt34 : Real.sqrt (3 / 4) = Real.sqrt 3 / 2 := by
    rw [show (3:ℝ)/4 = 3/4 by norm_num, Real.sqrt_div (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  have hsqrtle : Real.sqrt (3 / 4) ≤ Real.sqrt (1 - eta) := Real.sqrt_le_sqrt h34
  have h2 : Real.sqrt 3 ≤ 2 * Real.sqrt (1 - eta) := by linarith
  have hD2le : Real.sqrt 3 * H0 ≤ 2 * H0 * Real.sqrt (1 - eta) := by
    have h := mul_le_mul_of_nonneg_right h2 (le_of_lt hH0)
    linarith
  have hD1 : 0 < 2 * H0 * Real.sqrt (1 - eta) := by positivity
  have hD2 : 0 < Real.sqrt 3 * H0 := by positivity
  have hle : S / (2 * H0 * Real.sqrt (1 - eta)) ≤ S / (Real.sqrt 3 * H0) := by
    rw [div_le_div_iff₀ hD1 hD2]
    nlinarith [hS, hD2le]
  linarith

-- Axiom audit: each theorem below must report only the three standard axioms.
#print axioms w1_sufficiency

#print axioms w1_sufficiency_sharp

#print axioms w1_of_zeroFreeWidth

end GHProof.W1Sufficiency
