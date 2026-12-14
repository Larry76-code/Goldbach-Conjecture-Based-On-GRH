import Mathlib






































noncomputable section

open scoped BigOperators
open scoped InnerProductSpace
open scoped ComplexOrder ComplexConjugate
open Matrix

namespace GHProof.PositiveSublemmas





section KernelPSD

variable {ι n E : Type*}

/-- Lemma (i)-1：Gram 核正性（复值 Hermitian，mathlib 现成）。
K j k = ⟪v j, v k⟫_ℂ 正半定。 -/
theorem gram_posSemidef [SeminormedAddCommGroup E] [InnerProductSpace ℂ E] (v : n → E) :
    (Matrix.gram ℂ v).PosSemidef :=
  Matrix.posSemidef_gram ℂ v

-- 复值 rank-1 和 Σ_χ f_χ f_χᴴ ⇒ PSD：由上方 gram_posSemidef（ℂ，Gram 形态 = rank-1 和）
-- 覆盖（mathlib GramMatrix.lean:88 posSemidef_gram 对 RCLike 𝕜 成立）；显式 rank-1 和见下方
-- posSemidef_sum_rankOne（ℝ，StarOrderedRing ℝ 直路）。复值 Hermitian 核 K(s,z)=Σ_χ u_χ(s)conj(u_χ(z))
-- 是 Gram 约定 Σ_χ conj(u_χ(s))u_χ(z) 的共轭转置，二者同 PSD（posSemidef_conjTranspose_iff）。

/-- Lemma (i)-2b：rank-1 和 ⇒ PSD（实值版，StarOrderedRing ℝ 直路）。 -/
theorem posSemidef_sum_rankOne [Fintype ι] (u : ι → n → ℝ) :
    ((∑ χ, vecMulVec (star (u χ)) (u χ)) : Matrix n n ℝ).PosSemidef :=
  posSemidef_sum Finset.univ (fun χ _ => posSemidef_vecMulVec_star_self (u χ))

/-- Lemma (i)-3：Cauchy–Schwarz 形式（实内积）：|K i j| ≤ √(K i i · K j j)。 -/
theorem gram_entrywise_abs_le [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : n → E) (i j : n) :
    |(Matrix.gram ℝ v) i j| ≤ Real.sqrt ((Matrix.gram ℝ v) i i * (Matrix.gram ℝ v) j j) := by
  calc
    |(Matrix.gram ℝ v) i j| = |⟪v i, v j⟫_ℝ| := by rw [Matrix.gram_apply]
    _ ≤ ‖v i‖ * ‖v j‖ := abs_real_inner_le_norm _ _
    _ = Real.sqrt ⟪v i, v i⟫_ℝ * Real.sqrt ⟪v j, v j⟫_ℝ := by
        rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
    _ = Real.sqrt (⟪v i, v i⟫_ℝ * ⟪v j, v j⟫_ℝ) := by
        rw [← Real.sqrt_mul (real_inner_self_nonneg (x := v i)) (⟪v j, v j⟫_ℝ)]
    _ = Real.sqrt ((Matrix.gram ℝ v) i i * (Matrix.gram ℝ v) j j) := by
        simp only [Matrix.gram_apply]

/-- Lemma (i)-3'：Cauchy–Schwarz 形式（复内积）：‖K i j‖ ≤ ‖v i‖ · ‖v j‖。 -/
theorem norm_gram_entrywise_le [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : n → E) (i j : n) :
    ‖(Matrix.gram ℂ v) i j‖ ≤ ‖v i‖ * ‖v j‖ := by
  rw [Matrix.gram_apply]
  exact norm_inner_le_norm _ _

end KernelPSD



section Deviation

variable {ι σ : Type*} [Fintype ι] [DecidableEq ι]

/-- 截断核（有限模型）：K^S(s,z) = (2/|S|)·Σ_{χ∈S} u_χ(s)·conj(u_χ(z))。 -/
def kernelS (S : Finset ι) (u : ι → σ → ℂ) (s z : σ) : ℂ :=
  (2 / (S.card : ℝ)) • (∑ χ ∈ S, u χ s * star (u χ z))

/-- 全族核（同一归一化 2/|S|，遍历全部 χ；偏差即尾部 Σ_{χ∉S}）。 -/
def kernelFull (S : Finset ι) (u : ι → σ → ℂ) (s z : σ) : ℂ :=
  (2 / (S.card : ℝ)) • (∑ χ, u χ s * star (u χ z))

/-- 尾部（补集）和。 -/
def tailSum (S : Finset ι) (u : ι → σ → ℂ) (s z : σ) : ℂ :=
  ∑ χ ∈ (Finset.univ \ S), u χ s * star (u χ z)

/-- Lemma (ii)-1：偏差 = (2/|S|)·尾部（恒等式）。 -/
theorem kernelFull_sub_kernelS (S : Finset ι) (u : ι → σ → ℂ) (s z : σ) :
    kernelFull S u s z - kernelS S u s z = (2 / (S.card : ℝ)) • tailSum S u s z := by
  simp only [kernelFull, kernelS, tailSum]
  rw [← smul_sub]
  rw [← Finset.sum_sdiff (Finset.subset_univ S)]
  congr 1
  ring

/-- Lemma (ii)-2：尾部三角界 ‖Σ_{χ∈T} u_χ(s)·conj(u_χ(z))‖ ≤ Σ_{χ∈T} ‖u_χ(s)‖·‖u_χ(z)‖。 -/
theorem tailSum_norm_le (S : Finset ι) (u : ι → σ → ℂ) (s z : σ) :
    ‖tailSum S u s z‖ ≤ ∑ χ ∈ (Finset.univ \ S), ‖u χ s‖ * ‖u χ z‖ := by
  calc
    ‖tailSum S u s z‖ = ‖∑ χ ∈ (Finset.univ \ S), u χ s * star (u χ z)‖ := rfl
    _ ≤ ∑ χ ∈ (Finset.univ \ S), ‖u χ s * star (u χ z)‖ :=
        norm_sum_le (Finset.univ \ S) (fun χ => u χ s * star (u χ z))
    _ = ∑ χ ∈ (Finset.univ \ S), ‖u χ s‖ * ‖u χ z‖ := by
        apply Finset.sum_congr rfl
        intro χ hχ
        rw [norm_mul, RCLike.star_def, RCLike.norm_conj]

/-- Lemma (ii)-3：显式常数（每 χ 有界上界 M）。 -/
theorem tailSum_norm_le_const (S : Finset ι) (u : ι → σ → ℂ) (s z : σ) (M : ℝ)
    (hM : ∀ χ t, ‖u χ t‖ ≤ M) (hM0 : 0 ≤ M) :
    ∑ χ ∈ (Finset.univ \ S), ‖u χ s‖ * ‖u χ z‖ ≤ ((Finset.univ \ S).card : ℝ) * (M * M) := by
  have hterm : ∀ χ ∈ (Finset.univ \ S), ‖u χ s‖ * ‖u χ z‖ ≤ M * M := by
    intro χ hχ
    exact mul_le_mul (hM χ s) (hM χ z) (norm_nonneg (u χ z)) hM0
  calc
    ∑ χ ∈ (Finset.univ \ S), ‖u χ s‖ * ‖u χ z‖
        ≤ ∑ χ ∈ (Finset.univ \ S), (M * M) := Finset.sum_le_sum (fun χ hχ => hterm χ hχ)
    _ = ((Finset.univ \ S).card : ℝ) * (M * M) := by simp

/-- Lemma (ii)-4：综合偏差界 ‖K − K^S‖ ≤ (2/|S|)·|ι∖S|·M²。 -/
theorem kernel_deviation_norm_le (S : Finset ι) (u : ι → σ → ℂ) (s z : σ) (M : ℝ)
    (hS : S.Nonempty) (hM : ∀ χ t, ‖u χ t‖ ≤ M) :
    ‖kernelFull S u s z - kernelS S u s z‖
      ≤ (2 / (S.card : ℝ)) * ((Finset.univ \ S).card : ℝ) * (M * M) := by
  have hM0 : 0 ≤ M := by
    rcases hS with ⟨χ, _⟩
    exact (norm_nonneg (u χ s)).trans (hM χ s)
  rw [kernelFull_sub_kernelS]
  have hc : 0 ≤ (2 / (S.card : ℝ)) := div_nonneg (by norm_num) (Nat.cast_nonneg _)
  calc
    ‖(2 / (S.card : ℝ)) • tailSum S u s z‖
        = ‖(2 / (S.card : ℝ))‖ * ‖tailSum S u s z‖ := norm_smul _ _
    _ = (2 / (S.card : ℝ)) * ‖tailSum S u s z‖ := by rw [Real.norm_of_nonneg hc]
    _ ≤ (2 / (S.card : ℝ)) * (∑ χ ∈ (Finset.univ \ S), ‖u χ s‖ * ‖u χ z‖) :=
        mul_le_mul_of_nonneg_left (tailSum_norm_le S u s z) hc
    _ ≤ (2 / (S.card : ℝ)) * (((Finset.univ \ S).card : ℝ) * (M * M)) :=
        mul_le_mul_of_nonneg_left (tailSum_norm_le_const S u s z M hM hM0) hc
    _ = (2 / (S.card : ℝ)) * ((Finset.univ \ S).card : ℝ) * (M * M) := by ring

end Deviation










section LemmaD

set_option linter.unusedSectionVars false

variable {ι m : Type*} [Fintype ι] [DecidableEq ι] [Fintype m]

/-- ℓ² 范数平方（避免 sup-范数歧义）：l2NormSq f = Σ_k f k²。 -/
def l2NormSq (f : m → ℝ) : ℝ := ∑ k, f k * f k

/-- rank-1 矩阵 f fᵀ（ℝ 上 star = id）。 -/
def rankOne (f : m → ℝ) : Matrix m m ℝ := vecMulVec f (star f)

/-- 尾部（χ∉S）PSD 和。 -/
def tailRankOne (f : ι → m → ℝ) (S : Finset ι) : Matrix m m ℝ :=
  ∑ i ∈ (Finset.univ \ S), rankOne (f i)

/-- rank-1 矩阵 PSD。 -/
theorem rankOne_posSemidef (f : m → ℝ) : (rankOne f).PosSemidef :=
  posSemidef_vecMulVec_self_star f

/-- Lemma D(a)：尾部（χ∉S 的 rank-1 和）仍 PSD。 -/
theorem tailRankOne_posSemidef (f : ι → m → ℝ) (S : Finset ι) :
    (tailRankOne f S).PosSemidef := by
  exact posSemidef_sum (Finset.univ \ S) (fun i _ => rankOne_posSemidef (f i))

/-- tr(f fᵀ) = l2NormSq f（恒等式）。 -/
theorem trace_rankOne (f : m → ℝ) : (rankOne f).trace = l2NormSq f := by
  simp [rankOne, l2NormSq, Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply]

/-- Lemma D(c)：tr Δ_S = Σ_{χ∉S} l2NormSq(f_χ)（恒等式级）。 -/
theorem tailRankOne_trace_eq (f : ι → m → ℝ) (S : Finset ι) :
    (tailRankOne f S).trace = ∑ i ∈ (Finset.univ \ S), l2NormSq (f i) := by
  rw [tailRankOne, Matrix.trace_sum]
  simp [trace_rankOne]

/-- Lemma D(b)：Rayleigh/eval 下界。对 j∉S 与任意 x，xᵀ Δ_S x ≥ xᵀ (f_j f_jᵀ) x
（因 Δ_S = f_j f_jᵀ + (其余 χ 的 PSD 和)，其余项二次型 ≥ 0）。 -/
theorem tailRankOne_dotProduct_ge (f : ι → m → ℝ) (S : Finset ι) {j : ι} (hj : j ∉ S)
    (x : m → ℝ) :
    x ⬝ᵥ (tailRankOne f S) *ᵥ x ≥ x ⬝ᵥ (rankOne (f j)) *ᵥ x := by
  let rest : Matrix m m ℝ := ∑ i ∈ ((Finset.univ \ S).erase j), rankOne (f i)
  have hrest : rest.PosSemidef := by
    exact posSemidef_sum ((Finset.univ \ S).erase j) (fun i _ => rankOne_posSemidef (f i))
  have hnonneg : 0 ≤ x ⬝ᵥ rest *ᵥ x := (hrest.dotProduct_mulVec_nonneg x)
  have hmem : j ∈ Finset.univ \ S := by simp [hj]
  have hsplit : tailRankOne f S = rankOne (f j) + rest := by
    change (∑ i ∈ (Finset.univ \ S), rankOne (f i))
        = rankOne (f j) + ∑ i ∈ (Finset.univ \ S).erase j, rankOne (f i)
    rw [← Finset.add_sum_erase (Finset.univ \ S) (fun i => rankOne (f i)) hmem]
  calc
    x ⬝ᵥ (tailRankOne f S) *ᵥ x = x ⬝ᵥ (rankOne (f j) + rest) *ᵥ x := by rw [hsplit]
    _ = x ⬝ᵥ (rankOne (f j)) *ᵥ x + x ⬝ᵥ rest *ᵥ x := by
        simp [add_mulVec, dotProduct_add]
    _ ≥ x ⬝ᵥ (rankOne (f j)) *ᵥ x := le_add_of_nonneg_right hnonneg

end LemmaD










section Bernstein

-- zpow (−200 : ℤ) 的 whnf 深度超过默认 maxRecDepth=1000（Int 负数逐字展开 × zpowRec 嵌套；

-- Lean 官方 remedy 即提高选项；配套 maxHeartbeats=4e6（项目上限）。仅本 section 生效，不加公理。
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000


def bernsteinFactor (ρ : ℝ) : ℝ := ρ ^ (-200 : ℤ) / (ρ - 1)

/-- 等价形式：bernsteinFactor ρ = (ρ^200)⁻¹ · (ρ-1)⁻¹（任意 ρ）。 -/
theorem bernsteinFactor_eq (ρ : ℝ) :
    bernsteinFactor ρ = (ρ ^ 200)⁻¹ * (ρ - 1)⁻¹ := by
  unfold bernsteinFactor
  rw [div_eq_mul_inv]
  rfl

/-- 正性：ρ > 1 ⟹ bernsteinFactor ρ > 0。 -/
theorem bernsteinFactor_pos {ρ : ℝ} (hρ : 1 < ρ) : 0 < bernsteinFactor ρ := by
  have hρ0 : 0 < ρ := by linarith
  have hρm1 : 0 < ρ - 1 := by linarith
  rw [bernsteinFactor_eq]
  exact mul_pos (inv_pos_of_pos (pow_pos hρ0 200)) (inv_pos_of_pos hρm1)

/-- 单调递减：2 ≤ a ≤ b ⟹ bernsteinFactor b ≤ bernsteinFactor a。 -/
theorem bernsteinFactor_antitone {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    bernsteinFactor b ≤ bernsteinFactor a := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have ha1 : 0 < a - 1 := by linarith
  have hb1 : 0 < b - 1 := by linarith
  have hpow : a ^ 200 ≤ b ^ 200 := pow_le_pow_left₀ (le_of_lt ha0) hab 200
  have hpa : 0 < a ^ 200 := pow_pos ha0 200
  have hpb : 0 < b ^ 200 := pow_pos hb0 200
  have hinv1 : (b ^ 200)⁻¹ ≤ (a ^ 200)⁻¹ := (inv_le_inv₀ hpb hpa).mpr hpow
  have hinv2 : (b - 1)⁻¹ ≤ (a - 1)⁻¹ := (inv_le_inv₀ hb1 ha1).mpr (by linarith)
  have hnn2 : 0 ≤ (a ^ 200)⁻¹ := inv_nonneg.mpr (le_of_lt hpa)
  have hnn3 : 0 ≤ (b - 1)⁻¹ := inv_nonneg.mpr (le_of_lt hb1)
  calc
    bernsteinFactor b = (b ^ 200)⁻¹ * (b - 1)⁻¹ := bernsteinFactor_eq b
    _ ≤ (a ^ 200)⁻¹ * (b - 1)⁻¹ := mul_le_mul_of_nonneg_right hinv1 hnn3
    _ ≤ (a ^ 200)⁻¹ * (a - 1)⁻¹ := mul_le_mul_of_nonneg_left hinv2 hnn2
    _ = bernsteinFactor a := (bernsteinFactor_eq a).symm

/-- 上界（ρ ≥ 2）：bernsteinFactor ρ ≤ bernsteinFactor 2 = 2^{-200}。 -/
theorem bernsteinFactor_le_two {ρ : ℝ} (hρ : 2 ≤ ρ) :
    bernsteinFactor ρ ≤ bernsteinFactor (2 : ℝ) :=
  bernsteinFactor_antitone (ha := by norm_num) (hab := hρ)

/-- 数值锚（norm_num）：bernsteinFactor 2 = 2^{-200}/(2-1) = 2^{-200}。 -/
theorem bernsteinFactor_two : bernsteinFactor (2 : ℝ) = (2 : ℝ) ^ (-200 : ℤ) := by
  change (2 : ℝ) ^ (-200 : ℤ) / ((2 : ℝ) - 1) = (2 : ℝ) ^ (-200 : ℤ)
  rw [show (2 : ℝ) - 1 = 1 by norm_num, div_one]

/-- 数值锚：bernsteinFactor 2 = 1/2^{200}。 -/
theorem bernsteinFactor_two_inv_pow : bernsteinFactor (2 : ℝ) = ((2 : ℝ) ^ 200)⁻¹ := by
  rw [bernsteinFactor_eq (2 : ℝ)]
  rw [show (2 : ℝ) - 1 = 1 by norm_num]
  norm_num

/-- 正性锚：0 < bernsteinFactor 2。 -/
theorem bernsteinFactor_two_pos : 0 < bernsteinFactor (2 : ℝ) :=
  bernsteinFactor_pos (by norm_num)

/-- 上界锚：bernsteinFactor 2 < 1。 -/
theorem bernsteinFactor_two_lt_one : bernsteinFactor (2 : ℝ) < 1 := by
  rw [bernsteinFactor_two_inv_pow]
  exact inv_lt_one_of_one_lt₀ (by norm_num : (1 : ℝ) < (2 : ℝ) ^ 200)

end Bernstein
















section P1a












def P1aTypeBound (C_R : ℝ) (logDeriv : ℂ → ℂ) (q : ℕ) (N : ℕ) (T : ℝ) : Prop :=
  let L : ℝ := Real.log ((q : ℝ) * (T + 3))
  ∀ s : ℂ, ((1 / 2 : ℝ) ≤ s.re ∧ s.re ≤ (5 / 8 : ℝ) ∧ (0 : ℝ) ≤ s.im ∧ s.im ≤ T) →
    ‖logDeriv s‖ ≤
      1.976 * L ^ 2 + 1.273 * L * (Real.logb 2 L + 2) + (220.6 + C_R) * L +
        9.6 * Real.sqrt (Real.log (N : ℝ))

end P1a

end GHProof.PositiveSublemmas

#print axioms GHProof.PositiveSublemmas.gram_posSemidef
#print axioms GHProof.PositiveSublemmas.posSemidef_sum_rankOne
#print axioms GHProof.PositiveSublemmas.gram_entrywise_abs_le
#print axioms GHProof.PositiveSublemmas.norm_gram_entrywise_le
#print axioms GHProof.PositiveSublemmas.tailSum_norm_le
#print axioms GHProof.PositiveSublemmas.tailSum_norm_le_const
#print axioms GHProof.PositiveSublemmas.kernel_deviation_norm_le
#print axioms GHProof.PositiveSublemmas.kernelFull_sub_kernelS
#print axioms GHProof.PositiveSublemmas.tailRankOne_posSemidef
#print axioms GHProof.PositiveSublemmas.tailRankOne_trace_eq
#print axioms GHProof.PositiveSublemmas.tailRankOne_dotProduct_ge
#print axioms GHProof.PositiveSublemmas.rankOne_posSemidef
#print axioms GHProof.PositiveSublemmas.trace_rankOne
#print axioms GHProof.PositiveSublemmas.bernsteinFactor_eq
#print axioms GHProof.PositiveSublemmas.bernsteinFactor_pos
#print axioms GHProof.PositiveSublemmas.bernsteinFactor_antitone
#print axioms GHProof.PositiveSublemmas.bernsteinFactor_le_two
#print axioms GHProof.PositiveSublemmas.bernsteinFactor_two
#print axioms GHProof.PositiveSublemmas.bernsteinFactor_two_inv_pow
#print axioms GHProof.PositiveSublemmas.bernsteinFactor_two_pos
#print axioms GHProof.PositiveSublemmas.bernsteinFactor_two_lt_one
