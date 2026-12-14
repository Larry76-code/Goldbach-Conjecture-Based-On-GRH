/- Provenance: adapted from the internal Step-10 formalization of the PSD/lemma-D card.
   Proof bodies preserved verbatim (internal source sha256 5a0c7f6b...). Namespace renamed. -/




















import Mathlib

noncomputable section

open scoped BigOperators
open scoped InnerProductSpace
open scoped ComplexOrder ComplexConjugate
open Matrix

namespace GHProof.PSD

/-! ## (i) PSD 恒等式层 -/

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

/-! ## (ii) 有限模型偏差界 -/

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

/-! ## 引理 D（P8）：χ 截断误差的有限族结构下界

设 ι 有限、每 χ 给 rank-1 矩阵 f_χ f_χᵀ（ℝ），S ⊆ ι。Δ_S = Σ_{χ∉S} f_χ f_χᵀ。
(a) Δ_S 仍 PSD；(b) Rayleigh/eval 下界：xᵀ Δ_S x ≥ xᵀ (f_j f_jᵀ) x（j∉S）；
(c) trace 恒等式：tr Δ_S = Σ_{χ∉S} l2NormSq(f_χ)。
算子范数版（‖Δ_S‖ ≥ max_{χ∉S}(2/φ)‖f_χ‖²、‖Δ_S‖ ≥ tr Δ_S / m）由 (b)(c) 经
「算子范数 ≥ 单位向量 Rayleigh 商」得，此处以 Rayleigh/eval 形式陈述（矩阵默认
范数是 sup 范数而非算子范数，见 Matrix/Normed.lean:84）。 -/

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

end GHProof.PSD

#print axioms GHProof.PSD.gram_posSemidef
#print axioms GHProof.PSD.posSemidef_sum_rankOne
#print axioms GHProof.PSD.gram_entrywise_abs_le
#print axioms GHProof.PSD.norm_gram_entrywise_le
#print axioms GHProof.PSD.tailSum_norm_le
#print axioms GHProof.PSD.tailSum_norm_le_const
#print axioms GHProof.PSD.kernel_deviation_norm_le
#print axioms GHProof.PSD.kernelFull_sub_kernelS
#print axioms GHProof.PSD.tailRankOne_posSemidef
#print axioms GHProof.PSD.tailRankOne_trace_eq
#print axioms GHProof.PSD.tailRankOne_dotProduct_ge
#print axioms GHProof.PSD.rankOne_posSemidef
#print axioms GHProof.PSD.trace_rankOne
