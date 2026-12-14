import Mathlib

















noncomputable section

open Filter
open scoped Topology

namespace GHProof.Ladder

set_option maxHeartbeats 4000000

/-! ## 目标 1：η 代换恒等式
m0-f1-ladder.md:47-48 步骤 b(ii)：
η_N = h²(log N)³/(N S(N)) = S(N)(log N)^{2A+3}/(4C²N)。纯代数。 -/

/-- η 代换恒等式：η = h²L³/(NS)，h = S·L^A/(2C) ⟹ η = S·L^(2A+3)/(4C²N)。 -/
theorem eta_identity (N S C A h η : ℝ)
    (hN : 1 < N) (hS : 0 < S) (hC : 0 < C)
    (hdef : h = S * (Real.log N)^A / (2*C))
    (hη : η = h^2 * (Real.log N)^3 / (N*S)) :
    η = S * (Real.log N)^(2*A+3) / (4*C^2*N) := by
  have hL : 0 < Real.log N := Real.log_pos hN
  have hLA0 : 0 ≤ (Real.log N)^A := Real.rpow_nonneg hL.le A
  have hSLA0 : 0 ≤ S * (Real.log N)^A := mul_nonneg hS.le hLA0
  have h2C0 : 0 ≤ 2*C := le_of_lt (mul_pos (by norm_num : 0 < (2:ℝ)) hC)
  -- 核心：h²·4C² = S²·L^(2A)
  have hcore : h^2 * (4*C^2) = S^2 * (Real.log N)^(2*A) := by
    rw [hdef]
    rw [← Real.rpow_natCast (S * (Real.log N)^A / (2*C)) 2]
    rw [Real.div_rpow hSLA0 h2C0]
    rw [Real.mul_rpow hS.le hLA0]
    rw [Real.rpow_natCast S 2]
    rw [Real.rpow_natCast (2*C) 2]
    rw [← Real.rpow_mul hL.le A ((2 : ℕ) : ℝ)]
    conv_lhs => ring_nf
    field_simp [hC.ne', (show (2:ℝ) ≠ 0 by norm_num)]
  have hsq : h^2 = S^2 * (Real.log N)^(2*A) / (4*C^2) := by
    field_simp [(show 4*C^2 ≠ 0 by positivity)]
    simpa [mul_assoc] using hcore
  have hpow : (Real.log N)^(2*A) * (Real.log N)^3 = (Real.log N)^(2*A+3) := by
    rw [← Real.rpow_natCast (Real.log N) 3]
    rw [← Real.rpow_add hL]
    norm_num
  calc
    η = h^2 * (Real.log N)^3 / (N*S) := hη
    _ = (S^2 * (Real.log N)^(2*A) / (4*C^2)) * (Real.log N)^3 / (N*S) := by
      rw [hsq]
    _ = (S^2 * ((Real.log N)^(2*A) * (Real.log N)^3) / (4*C^2)) / (N*S) := by
      ring
    _ = (S^2 * (Real.log N)^(2*A+3) / (4*C^2)) / (N*S) := by
      rw [hpow]
    _ = S * (Real.log N)^(2*A+3) / (4*C^2*N) := by
      field_simp [hS.ne', hC.ne', (show N ≠ 0 by linarith)]

/-! ## 目标 2：h > 0 -/

/-- h = S·L^A/(2C) > 0（S>0, C>0, L>0）。m0-f1-ladder.md:44 h 选取的良定义性。 -/
theorem h_pos (N S C A h : ℝ) (hN : 1 < N) (hS : 0 < S) (hC : 0 < C)
    (hdef : h = S * (Real.log N)^A / (2*C)) : 0 < h := by
  rw [hdef]
  exact div_pos (mul_pos hS (Real.rpow_pos_of_pos (Real.log_pos hN) A))
    (mul_pos (by norm_num : 0 < (2:ℝ)) hC)

/-! ## 目标 3：sqrt 单调性 -/





theorem one_le_inv_sqrt (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η < 1) :
    1 ≤ 1 / Real.sqrt (1 - η) := by
  have hpos : 0 < Real.sqrt (1 - η) := by
    rw [Real.sqrt_pos]
    linarith
  have hle : Real.sqrt (1 - η) ≤ 1 := by
    rw [Real.sqrt_le_one]
    linarith
  rw [one_div]
  exact (one_le_inv₀ hpos).2 hle


theorem one_le_inv_sqrt_of_le_fourth (η : ℝ) (hη0 : 0 ≤ η) (hη : η ≤ 1/4) :
    1 ≤ 1 / Real.sqrt (1 - η) :=
  one_le_inv_sqrt η hη0 (by linarith)

/-! ## 目标 4：阶梯核心（代换等式 + 不等式链）
m0-f1-ladder.md:64-66 步骤 b(iii)：
S(N)/(2h√(1−η_N)) = C(log N)^{-A}/√(1−η_N) ≥ C(log N)^{-A}。 -/

/-- 代换等式：S/(2h) = C·L^(-A)。 -/
theorem ladder_substitution (N S C A h : ℝ) (hN : 1 < N) (hS : 0 < S) (hC : 0 < C)
    (hdef : h = S * (Real.log N)^A / (2*C)) :
    S / (2*h) = C * (Real.log N)^(-A) := by
  rw [hdef]
  have hL : 0 < Real.log N := Real.log_pos hN
  have hLA : 0 < (Real.log N)^A := Real.rpow_pos_of_pos hL A
  rw [Real.rpow_neg hL.le]
  rw [show 2 * (S * (Real.log N)^A / (2*C)) = S * (Real.log N)^A / C by ring]
  rw [div_div_eq_mul_div]
  field_simp [hS.ne', hLA.ne', mul_ne_zero hS.ne' hLA.ne']

/-- 不等式链：T ≤ C·L^(-A)，0≤η<1 ⟹ T ≤ S/(2h√(1−η))。 -/
theorem ladder_ineq_chain (N S C A h η T : ℝ)
    (hsub : S / (2*h) = C * (Real.log N)^(-A))
    (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hCL : 0 ≤ C * (Real.log N)^(-A))
    (hT : T ≤ C * (Real.log N)^(-A)) :
    T ≤ S / (2*h * Real.sqrt (1 - η)) := by
  have hinv : 1 ≤ 1 / Real.sqrt (1 - η) := one_le_inv_sqrt η hη0 hη1
  calc
    T ≤ C * (Real.log N)^(-A) := hT
    _ ≤ (C * (Real.log N)^(-A)) * (1 / Real.sqrt (1 - η)) := by
      simpa using (mul_le_mul_of_nonneg_left hinv hCL)
    _ = (S / (2*h)) * (1 / Real.sqrt (1 - η)) := by rw [hsub]
    _ = S / (2*h * Real.sqrt (1 - η)) := by
      ring_nf

/-- 阶梯核心（合成版；完整假设含 η 定义，与 m0-f1-ladder.md:64-66 对齐）。
B1 型界 T ≤ C·L^(-A) ⟹ S(N;h) 型界 T ≤ S/(2h√(1−η))。 -/
theorem ladder_core (N S C A h η T : ℝ)
    (hN : 1 < N) (hS : 0 < S) (hC : 0 < C)
    (hdef : h = S * (Real.log N)^A / (2*C))
    (_hηdef : η = h^2 * (Real.log N)^3 / (N*S))
    (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hT : T ≤ C * (Real.log N)^(-A)) :
    T ≤ S / (2*h * Real.sqrt (1 - η)) := by
  refine ladder_ineq_chain N S C A h η T ?_ hη0 hη1 ?_ hT
  · exact ladder_substitution N S C A h hN hS hC hdef
  · exact mul_nonneg hC.le (Real.rpow_nonneg (Real.log_pos hN).le (-A))

/-! ## 目标 5：η → 0 渐近（加分项，真证）
m0-f1-ladder.md:48-49 步骤 b(ii)：η_N ≪ (log log N)(log N)^{2A+3}/N → 0。
这里证其主项：(log N)^{2A+3}·log(log N)/N → 0（atTop）。 -/

/-- (log N)^{2A+3} · log(log N) / N → 0（N → ∞）。 -/
theorem eta_tendsto_zero (A : ℝ) :
    Tendsto (fun N : ℝ => (Real.log N)^(2*A+3) * Real.log (Real.log N) / N) atTop (𝓝 0) := by
  have h1 : (fun x : ℝ => (Real.log x)^(2*A+3)) =o[atTop] fun x => x^(1/2:ℝ) :=
    isLittleO_log_rpow_rpow_atTop (2*A+3) (by norm_num : 0 < (1/2:ℝ))
  have h2 : (fun x : ℝ => Real.log (Real.log x)) =o[atTop] fun x => x^(1/2:ℝ) := by
    have hbig : (fun x : ℝ => (Real.log x)^(1/2:ℝ)) =O[atTop] fun x => x^(1/2:ℝ) := by
      refine Asymptotics.IsBigO.of_norm_eventuallyLE ?_
      filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
      have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx
      have hloglex : Real.log x ≤ x := by
        exact (Real.log_le_sub_one_of_pos (by linarith : 0 < x)).trans (by linarith)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlog0 _)]
      exact Real.rpow_le_rpow hlog0 hloglex (by norm_num : 0 ≤ (1/2:ℝ))
    have hlog : (fun x : ℝ => Real.log x) =o[atTop] fun x => x^(1/2:ℝ) :=
      isLittleO_log_rpow_atTop (by norm_num : 0 < (1/2:ℝ))
    exact (hlog.comp_tendsto Real.tendsto_log_atTop).trans_isBigO hbig
  have h3 : (fun x : ℝ => (Real.log x)^(2*A+3) * Real.log (Real.log x)) =o[atTop]
      fun x => x^(1/2:ℝ) * x^(1/2:ℝ) := h1.mul h2
  have h4 : (fun x : ℝ => (Real.log x)^(2*A+3) * Real.log (Real.log x)) =o[atTop] fun x => x := by
    refine (Asymptotics.isLittleO_congr (Filter.EventuallyEq.refl atTop _) ?_).1 h3
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    rw [← Real.rpow_add' hx (by norm_num : (1/2:ℝ) + (1/2:ℝ) ≠ 0)]
    norm_num
  simpa using h4.tendsto_div_nhds_zero





def EffectiveThresholdOK (NS : ℝ) : Prop := NS ≤ (4 * 10^18 : ℝ)

/-! ## axioms 核验（每一定理逐条 #print axioms） -/

#print axioms eta_identity
#print axioms h_pos
#print axioms one_le_inv_sqrt
#print axioms one_le_inv_sqrt_of_le_fourth
#print axioms ladder_substitution
#print axioms ladder_ineq_chain
#print axioms ladder_core
#print axioms eta_tendsto_zero
#print axioms EffectiveThresholdOK

end GHProof.Ladder
