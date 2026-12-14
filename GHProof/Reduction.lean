































import Mathlib

noncomputable section

open scoped BigOperators
open scoped InnerProductSpace

namespace GHProof.Reduction

open Matrix

/-! ## Lemma 1：有限维 PSD Gram -/

section Gram

variable {n E : Type*}

/-- 内积空间向量族的 Gram 矩阵（mathlib 内建 Matrix.gram）。 -/
@[simp]
theorem gram_apply [Inner ℝ E] (v : n → E) (i j : n) :
    (Matrix.gram ℝ v) i j = ⟪v i, v j⟫_ℝ :=
  rfl

/-- Lemma 1（有限维 PSD Gram）：有限向量族 v : n → E 的 Gram 矩阵
G i j = ⟪v i, v j⟫_ℝ 正半定。 -/
theorem gram_posSemidef [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] (v : n → E) :
    (Matrix.gram ℝ v).PosSemidef :=
  Matrix.posSemidef_gram ℝ v

/-- Gram 矩阵 Hermitian（实数域下即对称）。 -/
theorem gram_isHermitian [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] (v : n → E) :
    (Matrix.gram ℝ v).IsHermitian :=
  (gram_posSemidef v).isHermitian

end Gram

/-! ## Lemma 2：Rayleigh 商不等式 + Cauchy–Schwarz -/

section Rayleigh

variable {n E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Gram 矩阵的二次型等于对应线性组合的范数平方：xᵀ G x = ‖∑ᵢ xᵢ vᵢ‖²。 -/
theorem gram_dotProduct_eq_norm_sq [Fintype n] (v : n → E) (x : n → ℝ) :
    x ⬝ᵥ (Matrix.gram ℝ v) *ᵥ x = ‖∑ i, x i • v i‖ ^ 2 := by
  have h := Matrix.star_dotProduct_gram_mulVec (𝕜 := ℝ) v x x
  calc
    x ⬝ᵥ (Matrix.gram ℝ v) *ᵥ x
        = star x ⬝ᵥ (Matrix.gram ℝ v) *ᵥ x := by simp
    _ = ⟪∑ i, x i • v i, ∑ i, x i • v i⟫_ℝ := h
    _ = ‖∑ i, x i • v i‖ ^ 2 := real_inner_self_eq_norm_sq _

/-- Gram 矩阵的迹等于向量范数平方和：trace G = ∑ᵢ ‖vᵢ‖²。 -/
theorem gram_trace_eq_sum_norm_sq [Fintype n] (v : n → E) :
    (Matrix.gram ℝ v).trace = ∑ i, ‖v i‖ ^ 2 := by
  simp [Matrix.trace, Matrix.diag, Matrix.gram_apply]

/-- Lemma 2a（Rayleigh 商不等式，迹界）：对 Gram 矩阵 G，
xᵀ G x ≤ trace G · (∑ᵢ xᵢ²)。Euclid 范数下 ∑ᵢ xᵢ² = ‖x‖²。 -/
theorem gram_rayleigh_trace [Fintype n] (v : n → E) (x : n → ℝ) :
    x ⬝ᵥ (Matrix.gram ℝ v) *ᵥ x ≤ (Matrix.gram ℝ v).trace * (∑ i, x i ^ 2) := by
  rw [gram_dotProduct_eq_norm_sq]
  calc
    ‖∑ i, x i • v i‖ ^ 2
        ≤ (∑ i, |x i| * ‖v i‖) ^ 2 := by
            apply pow_le_pow_left₀ (norm_nonneg _)
            calc
              ‖∑ i, x i • v i‖ ≤ ∑ i, ‖x i • v i‖ := by
                simpa using (norm_sum_le (s := Finset.univ) (f := fun i => x i • v i))
              _ = ∑ i, |x i| * ‖v i‖ := by simp [norm_smul, Real.norm_eq_abs]
    _ ≤ (∑ i, ‖v i‖ ^ 2) * (∑ i, x i ^ 2) := by
            have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
              (f := fun i => ‖v i‖) (g := fun i => |x i|)
            calc
              (∑ i, |x i| * ‖v i‖) ^ 2 = (∑ i, ‖v i‖ * |x i|) ^ 2 := by simp [mul_comm]
              _ ≤ (∑ i, ‖v i‖ ^ 2) * (∑ i, x i ^ 2) := by simpa [sq_abs] using hcs
    _ = (Matrix.gram ℝ v).trace * (∑ i, x i ^ 2) := by
            rw [gram_trace_eq_sum_norm_sq, mul_comm]

/-- Lemma 2b（Cauchy–Schwarz 形式）：Gram 矩阵元满足 |Gᵢⱼ| ≤ √(Gᵢᵢ · Gⱼⱼ)。
用内积 Cauchy–Schwarz 证，非三角不等式。 -/
theorem gram_entrywise_abs_le (v : n → E) (i j : n) :
    |(Matrix.gram ℝ v) i j| ≤ Real.sqrt ((Matrix.gram ℝ v) i i * (Matrix.gram ℝ v) j j) := by
  calc
    |(Matrix.gram ℝ v) i j| = |⟪v i, v j⟫_ℝ| := by rw [Matrix.gram_apply]
    _ ≤ ‖v i‖ * ‖v j‖ := abs_real_inner_le_norm _ _
    _ = Real.sqrt ⟪v i, v i⟫_ℝ * Real.sqrt ⟪v j, v j⟫_ℝ := by
        rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
    _ = Real.sqrt (⟪v i, v i⟫_ℝ * ⟪v j, v j⟫_ℝ) := by
        rw [← Real.sqrt_mul (real_inner_self_nonneg (x := v i)) (⟪v j, v j⟫_ℝ)]
    _ = Real.sqrt ((Matrix.gram ℝ v) i i * (Matrix.gram ℝ v) j j) := by
        simp [Matrix.gram_apply]

end Rayleigh

/-! ## Lemma 3：几何级数收敛 + 平方和差恒等式 -/

section Series

/-- 公比在 (0,1) 内的几何级数部分和有与 B 无关的一致上界。 -/
theorem geom_partial_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (B : ℕ) :
    (∑ j ∈ Finset.range B, r ^ j) ≤ (1 - r)⁻¹ := by
  have h := geom_sum_Ico_le_of_lt_one (x := r) (m := 0) (n := B) hr0 hr1
  rw [Finset.range_eq_Ico]
  simpa using h

/-- 对 α > 0，公比 2 ^ (-α) 严格落在 (0, 1) 内。 -/
theorem rpow_two_neg_pos_lt_one {α : ℝ} (hα : 0 < α) :
    0 < (2 : ℝ) ^ (-α) ∧ (2 : ℝ) ^ (-α) < 1 := by
  constructor
  · exact Real.rpow_pos_of_pos (by norm_num) _
  · exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hα)

/-- Lemma 3a（几何级数收敛）：对 α > 0，
Σ_{j=0}^{B-1} (2^(-α))^j ≤ 1/(1 - 2^(-α))，上界与 B 无关。 -/
theorem geometric_sum_two_le {α : ℝ} (hα : 0 < α) (B : ℕ) :
    (∑ j ∈ Finset.range B, ((2 : ℝ) ^ (-α)) ^ j) ≤ (1 - (2 : ℝ) ^ (-α))⁻¹ := by
  have hq := rpow_two_neg_pos_lt_one hα
  exact geom_partial_sum_le hq.1.le hq.2 B

/-- 平方和分解（off-diagonal 形式）：(∑ b)² = ∑ b² + ∑_{j≠j'} bⱼ bⱼ'。 -/
theorem sq_sum_eq_sum_sq_add_sum_offDiag {ι : Type*} [DecidableEq ι] [CommSemiring R]
    (s : Finset ι) (b : ι → R) :
    (∑ j ∈ s, b j) ^ 2 =
      ∑ j ∈ s, (b j) ^ 2 + ∑ j ∈ s, ∑ j' ∈ s, if j' ≠ j then b j * b j' else 0 := by
  calc
    (∑ j ∈ s, b j) ^ 2
        = (∑ j ∈ s, b j) * (∑ j ∈ s, b j) := by rw [pow_two]
    _ = ∑ j ∈ s, ∑ j' ∈ s, b j * b j' := by rw [Finset.sum_mul_sum]
    _ = ∑ j ∈ s, ∑ j' ∈ s,
            ((if j' = j then b j * b j' else 0) + (if j' ≠ j then b j * b j' else 0)) := by
        apply Finset.sum_congr rfl
        intro j hj
        apply Finset.sum_congr rfl
        intro j' hj'
        by_cases h : j' = j <;> simp [h]
    _ = (∑ j ∈ s, ∑ j' ∈ s, if j' = j then b j * b j' else 0)
        + (∑ j ∈ s, ∑ j' ∈ s, if j' ≠ j then b j * b j' else 0) := by
        simp_rw [Finset.sum_add_distrib]
    _ = ∑ j ∈ s, (b j) ^ 2 + ∑ j ∈ s, ∑ j' ∈ s, if j' ≠ j then b j * b j' else 0 := by
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.sum_ite_eq']
        simp [hj, pow_two]

/-- 对称性：off-diagonal 和 = 2 倍上三角（j < j'）和。 -/
theorem sum_offDiag_eq_two_mul_sum_lt {ι : Type*} [LinearOrder ι] [DecidableEq ι]
    [CommSemiring R] (s : Finset ι) (b : ι → R) :
    (∑ j ∈ s, ∑ j' ∈ s, if j' ≠ j then b j * b j' else 0)
      = 2 * (∑ j ∈ s, ∑ j' ∈ s, if j < j' then b j * b j' else 0) := by
  classical
  have hsymm : (∑ j ∈ s, ∑ j' ∈ s, if j' < j then b j * b j' else 0)
      = (∑ j ∈ s, ∑ j' ∈ s, if j < j' then b j * b j' else 0) := by
    calc
      (∑ j ∈ s, ∑ j' ∈ s, if j' < j then b j * b j' else 0)
          = ∑ j' ∈ s, ∑ j ∈ s, if j' < j then b j * b j' else 0 := Finset.sum_comm
      _ = ∑ j ∈ s, ∑ j' ∈ s, if j < j' then b j' * b j else 0 := rfl
      _ = ∑ j ∈ s, ∑ j' ∈ s, if j < j' then b j * b j' else 0 := by
          apply Finset.sum_congr rfl
          intro j hj
          apply Finset.sum_congr rfl
          intro j' hj'
          by_cases h : j < j' <;> simp [h, mul_comm]
  have hsplit : (∑ j ∈ s, ∑ j' ∈ s, if j' ≠ j then b j * b j' else 0)
      = (∑ j ∈ s, ∑ j' ∈ s, if j < j' then b j * b j' else 0)
        + (∑ j ∈ s, ∑ j' ∈ s, if j' < j then b j * b j' else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j' hj'
    rcases lt_trichotomy j j' with hlt | rfl | hgt
    · simp [hlt, ne_of_gt hlt, lt_asymm hlt]
    · simp
    · simp [hgt, ne_of_lt hgt, lt_asymm hgt]
  calc
    (∑ j ∈ s, ∑ j' ∈ s, if j' ≠ j then b j * b j' else 0)
        = (∑ j ∈ s, ∑ j' ∈ s, if j < j' then b j * b j' else 0)
          + (∑ j ∈ s, ∑ j' ∈ s, if j' < j then b j * b j' else 0) := hsplit
    _ = (∑ j ∈ s, ∑ j' ∈ s, if j < j' then b j * b j' else 0)
          + (∑ j ∈ s, ∑ j' ∈ s, if j < j' then b j * b j' else 0) := by rw [hsymm]
    _ = 2 * (∑ j ∈ s, ∑ j' ∈ s, if j < j' then b j * b j' else 0) := by rw [two_mul]

/-- Lemma 3b（平方和差恒等式）：(Σⱼ bⱼ)² - Σⱼ bⱼ² = 2·Σ_{j<j'} bⱼ bⱼ'。
令 bⱼ = √aⱼ（或 aⱼ = bⱼ²）即任务所述形态。 -/
theorem sq_sum_sub_sum_sq_eq_two_mul_sum_lt {ι : Type*} [LinearOrder ι] [DecidableEq ι]
    [CommRing R] (s : Finset ι) (b : ι → R) :
    (∑ j ∈ s, b j) ^ 2 - ∑ j ∈ s, (b j) ^ 2
      = 2 * (∑ j ∈ s, ∑ j' ∈ s, if j < j' then b j * b j' else 0) := by
  rw [sq_sum_eq_sum_sq_add_sum_offDiag, add_sub_cancel_left, sum_offDiag_eq_two_mul_sum_lt]

end Series

/-! ## Lemma 2c：PSD ⟹ diag ≤ ‖M‖（entrywise 算子范数桥） -/

section DiagOpNorm

open scoped Matrix.Norms.L2Operator RealInnerProductSpace

variable {n : Type*} [Fintype n] [DecidableEq n]





theorem posSemidef_diag_le_l2_opNorm {M : Matrix n n ℝ} (_hM : M.PosSemidef) (i : n) :
    M i i ≤ ‖M‖ := by
  let e : EuclideanSpace ℝ n := EuclideanSpace.single i 1
  have h_inner : ⟪toEuclideanCLM (𝕜 := ℝ) M e, e⟫_ℝ = M i i := by
    rw [real_inner_comm]
    rw [inner_toEuclideanCLM]
    simp [e, EuclideanSpace.single]
  have h_norm : ‖toEuclideanCLM (𝕜 := ℝ) M e‖ ≤ ‖M‖ * ‖e‖ := by
    calc
      ‖toEuclideanCLM (𝕜 := ℝ) M e‖
          ≤ ‖toEuclideanCLM (𝕜 := ℝ) M‖ * ‖e‖ := (toEuclideanCLM (𝕜 := ℝ) M).le_opNorm e
      _ = ‖M‖ * ‖e‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM]
  have h_e : ‖e‖ = 1 := by
    simp [e, EuclideanSpace.single]
  calc
    M i i = ⟪toEuclideanCLM (𝕜 := ℝ) M e, e⟫_ℝ := h_inner.symm
    _ ≤ ‖toEuclideanCLM (𝕜 := ℝ) M e‖ * ‖e‖ := real_inner_le_norm _ _
    _ ≤ (‖M‖ * ‖e‖) * ‖e‖ := by
        exact mul_le_mul_of_nonneg_right h_norm (norm_nonneg _)
    _ = ‖M‖ := by simp [h_e]

/-- |M i i| ≤ ‖M‖：由 PSD 性 0 ≤ M i i（Matrix.PosSemidef.diag_nonneg）得
|M i i| = M i i，再套用 posSemidef_diag_le_l2_opNorm。 -/
theorem posSemidef_diag_abs_le_l2_opNorm {M : Matrix n n ℝ} (hM : M.PosSemidef) (i : n) :
    |M i i| ≤ ‖M‖ := by
  rw [abs_of_nonneg (hM.diag_nonneg)]
  exact posSemidef_diag_le_l2_opNorm hM i

end DiagOpNorm

end GHProof.Reduction

#print axioms GHProof.Reduction.gram_apply
#print axioms GHProof.Reduction.gram_posSemidef
#print axioms GHProof.Reduction.gram_isHermitian
#print axioms GHProof.Reduction.gram_dotProduct_eq_norm_sq
#print axioms GHProof.Reduction.gram_trace_eq_sum_norm_sq
#print axioms GHProof.Reduction.gram_rayleigh_trace
#print axioms GHProof.Reduction.gram_entrywise_abs_le
#print axioms GHProof.Reduction.geom_partial_sum_le
#print axioms GHProof.Reduction.rpow_two_neg_pos_lt_one
#print axioms GHProof.Reduction.geometric_sum_two_le
#print axioms GHProof.Reduction.sq_sum_eq_sum_sq_add_sum_offDiag
#print axioms GHProof.Reduction.sum_offDiag_eq_two_mul_sum_lt
#print axioms GHProof.Reduction.sq_sum_sub_sum_sq_eq_two_mul_sum_lt
#print axioms GHProof.Reduction.posSemidef_diag_le_l2_opNorm
#print axioms GHProof.Reduction.posSemidef_diag_abs_le_l2_opNorm
