/- Provenance: adapted from the internal Step-10 formalization of the Guinand-Weil family identity card.
   Proof bodies preserved verbatim (internal source sha256 c32c6ab3...). Namespace renamed. -/




























import Mathlib

set_option linter.unusedSectionVars false

noncomputable section

open scoped BigOperators
open ZMod

namespace GHProof.WeilIdentity

variable {N : ℕ} [NeZero N]

/-! ## 1. 有限 Fourier 对偶（有限 Poisson 求和 / DFT 自伴） -/

section FourierDuality

/-- DFT 的乘法版应用式（ℂ 值，把标量乘法 • 换成 *）。 -/
lemma dft_apply_mul (a : ZMod N → ℂ) (k : ZMod N) :
    𝓕 a k = ∑ j, stdAddChar (-(j * k)) * a j := by
  simp only [ZMod.dft_apply, smul_eq_mul]

/-- 有限 Fourier 对偶（有限 Poisson 求和）：DFT 关于逐点乘积配对 B(f,g)=Σ_n f n·g n
对称，即 ⟨𝓕 a, w⟩ = ⟨a, 𝓕 w⟩。等价于「Σ_n â(n)·w(n) = Σ_n a(n)·ŵ(n)」
（â:=𝓕 a，ŵ:=𝓕 w）——这是有限 Fourier 级数系数的对偶恒等式（Poisson 求和有限版）。 -/
theorem dft_sum_mul (a w : ZMod N → ℂ) :
    ∑ k, 𝓕 a k * w k = ∑ j, a j * 𝓕 w j := by
  calc
    ∑ k, 𝓕 a k * w k
        = ∑ k, (∑ j, stdAddChar (-(j * k)) * a j) * w k := by simp only [dft_apply_mul]
    _ = ∑ k, ∑ j, stdAddChar (-(j * k)) * a j * w k := by simp only [Finset.sum_mul]
    _ = ∑ j, ∑ k, stdAddChar (-(j * k)) * a j * w k := Finset.sum_comm
    _ = ∑ j, a j * (∑ k, stdAddChar (-(j * k)) * w k) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
    _ = ∑ j, a j * 𝓕 w j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [dft_apply_mul]
        apply congrArg (fun t => a j * t)
        refine Finset.sum_congr rfl ?_
        intro k _
        rw [mul_comm j k]

end FourierDuality

/-! ## 2. 有限零点集离散 Weil 恒等式 -/

section WeilIdentity

/-- 零点集 Z 的指示函数（离散谱计数测度）。 -/
def indicator (Z : Finset (ZMod N)) (γ : ZMod N) : ℂ := if γ ∈ Z then 1 else 0

/-- Weil「算术系数」a(n)：由零点集 Z 决定的谱测度 Fourier 系数
a(n) = Σ_{γ∈Z} stdAddChar(γ·n)。（与 𝓕 (indicator Z) (-n) 相等，见下方引理。） -/
def weilCoeff (Z : Finset (ZMod N)) (n : ZMod N) : ℂ :=
  ∑ γ ∈ Z, stdAddChar (γ * n)

/-- a(n) = 𝓕(indicator Z)(-n)：Weil 系数正是零点计数测度的 Fourier 变换。 -/
theorem weilCoeff_eq_dft_indicator (Z : Finset (ZMod N)) (n : ZMod N) :
    weilCoeff Z n = 𝓕 (indicator Z) (-n) := by
  simp [weilCoeff, indicator, ZMod.dft_apply, smul_eq_mul, mul_neg, neg_neg, mul_comm]

/-- 有限离散 Weil 恒等式（无除形式）：(N:ℂ)·Σ_{γ∈Z} w γ = Σ_n a(n)·ŵ(n)，
其中 a(n)=weilCoeff Z n（由 Z 决定）、ŵ(n)=𝓕 w n（由 w 决定）。精确恒等式，无 rate 误差。 -/
theorem weilIdentity_no_div (Z : Finset (ZMod N)) (w : ZMod N → ℂ) :
    (N : ℂ) * (∑ γ ∈ Z, w γ) = ∑ n, weilCoeff Z n * 𝓕 w n := by
  calc
    (N : ℂ) * (∑ γ ∈ Z, w γ)
        = ∑ γ ∈ Z, (N : ℂ) * w γ := by rw [Finset.mul_sum]
    _ = ∑ γ ∈ Z, 𝓕 (𝓕 w) (-γ) := by
        apply Finset.sum_congr rfl
        intro γ _
        have h := congr_fun (ZMod.dft_dft w) (-γ)
        rw [neg_neg] at h
        simpa [smul_eq_mul] using h.symm
    _ = ∑ γ ∈ Z, ∑ n, stdAddChar (-(n * (-γ))) • 𝓕 w n := by
        simp only [ZMod.dft_apply]
    _ = ∑ γ ∈ Z, ∑ n, stdAddChar (γ * n) • 𝓕 w n := by
        apply Finset.sum_congr rfl
        intro γ _
        apply Finset.sum_congr rfl
        intro n _
        rw [mul_neg, neg_neg, mul_comm]
    _ = ∑ n, ∑ γ ∈ Z, stdAddChar (γ * n) • 𝓕 w n := Finset.sum_comm
    _ = ∑ n, 𝓕 w n * (∑ γ ∈ Z, stdAddChar (γ * n)) := by
        apply Finset.sum_congr rfl
        intro n _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro γ _
        rw [smul_eq_mul]
        ring
    _ = ∑ n, weilCoeff Z n * 𝓕 w n := by
        apply Finset.sum_congr rfl
        intro n _
        simp [weilCoeff, mul_comm]

/-- 有限离散 Weil 恒等式（归一形式）：Σ_{γ∈Z} w γ = (N:ℂ)⁻¹ · Σ_n a(n)·ŵ(n)。 -/
theorem weilIdentity (Z : Finset (ZMod N)) (w : ZMod N → ℂ) :
    ∑ γ ∈ Z, w γ = (N : ℂ)⁻¹ * ∑ n, weilCoeff Z n * 𝓕 w n := by
  calc
    ∑ γ ∈ Z, w γ = (N : ℂ)⁻¹ * ((N : ℂ) * (∑ γ ∈ Z, w γ)) := by
        rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N)), one_mul]
    _ = (N : ℂ)⁻¹ * ∑ n, weilCoeff Z n * 𝓕 w n := by rw [weilIdentity_no_div Z w]

/-- 显式余项（截断到支集 S 后的尾部；无除形式）。 -/
def weilTail (S : Finset (ZMod N)) (Z : Finset (ZMod N)) (w : ZMod N → ℂ) : ℂ :=
  ∑ n ∈ (Finset.univ \ S), weilCoeff Z n * 𝓕 w n

/-- 有限离散 Weil 恒等式（截断 + 显式余项，无除形式）：
(N:ℂ)·Σ_{γ∈Z} w γ = Σ_{n∈S} a(n)·ŵ(n) + 显式余项。余项 = Σ_{n∉S} a(n)·ŵ(n)（显式）。 -/
theorem weilIdentity_truncated (S : Finset (ZMod N)) (Z : Finset (ZMod N)) (w : ZMod N → ℂ) :
    (N : ℂ) * (∑ γ ∈ Z, w γ) = ∑ n ∈ S, weilCoeff Z n * 𝓕 w n + weilTail S Z w := by
  rw [weilIdentity_no_div Z w]
  rw [← Finset.sum_sdiff (Finset.subset_univ S)]
  simp [weilTail, add_comm]

end WeilIdentity

/-! ## 3. F2 方差恒等式（纯代数，无条件） -/

section Variance

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- 有限族的均值。 -/
noncomputable def mean (W : ι → ℝ) : ℝ := (Fintype.card ι : ℝ)⁻¹ * ∑ χ, W χ

/-- 辅助：∑ (W χ − μ)² 的展开（μ 为任意实数）。 -/
lemma sum_sub_sq_eq (W : ι → ℝ) (μ : ℝ) :
    ∑ χ, (W χ - μ) ^ 2
      = ∑ χ, W χ ^ 2 - 2 * μ * (∑ χ, W χ) + (Fintype.card ι : ℝ) * μ ^ 2 := by
  calc
    ∑ χ, (W χ - μ) ^ 2
        = ∑ χ, (W χ ^ 2 - 2 * μ * W χ + μ ^ 2) := by
            apply Finset.sum_congr rfl
            intro χ _
            ring
    _ = ∑ χ, W χ ^ 2 - ∑ χ, (2 * μ * W χ) + ∑ χ, μ ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = ∑ χ, W χ ^ 2 - 2 * μ * (∑ χ, W χ) + (Fintype.card ι : ℝ) * μ ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
            simp [Finset.card_univ]

/-- F2 核心（无除形式）：∑ (W χ − mean W)² = ∑ W χ² − n·(mean W)²。 -/
theorem sum_sq_dev_eq (W : ι → ℝ) :
    ∑ χ, (W χ - mean W) ^ 2 = ∑ χ, W χ ^ 2 - (Fintype.card ι : ℝ) * (mean W) ^ 2 := by
  rw [sum_sub_sq_eq W (mean W)]
  have hmean : ∑ χ, W χ = (Fintype.card ι : ℝ) * mean W := by
    unfold mean
    rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]
  rw [hmean]
  ring

/-- F2 恒等式（乘 K 形式）：K·Σ W² = (Σ W)² + K·Σ(W−W̄)²，K = |ι|，W̄ = mean W。
即「族平均双和的第二阶矩 = 1-level 族平均的平方 + χ-方差×K」（无条件纯代数）。 -/
theorem card_mul_sum_sq_eq_sum_sq_add (W : ι → ℝ) :
    (Fintype.card ι : ℝ) * ∑ χ, W χ ^ 2
      = (∑ χ, W χ) ^ 2 + (Fintype.card ι : ℝ) * ∑ χ, (W χ - mean W) ^ 2 := by
  rw [sum_sq_dev_eq W]
  have hmean : ∑ χ, W χ = (Fintype.card ι : ℝ) * mean W := by
    unfold mean
    rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]
  rw [hmean]
  ring



theorem mean_sq_add_mean_sq_dev (W : ι → ℝ) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ χ, W χ ^ 2
      = (mean W) ^ 2 + (Fintype.card ι : ℝ)⁻¹ * ∑ χ, (W χ - mean W) ^ 2 := by
  rw [sum_sq_dev_eq W]
  unfold mean
  field_simp [Nat.cast_ne_zero.mpr Fintype.card_ne_zero]
  ring

end Variance

/-! ## 4. 方差地板引理（L4 的更正式：真证存在性版本） -/

section Floor

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- 方差地板（真证）：若 (1/n)·Σ(x−x̄)² ≥ c²（c≥0），则存在 χ 使 |x χ − x̄| ≥ c。
即「方差大 ⇒ 必有大的偏差」。这是本卡 χ-方差 ≍ (logN)² 的结构性下界依据。
（brainstormer 的字面 L4「#{|x−x̄|≥c/2} ≥ K/2」不成立：反例 n−1 个点=0、1 个点=n，
方差≈n 而 |偏差|≥c/2 的点只有 1 个；本文件证其正确方向的存在性版本。） -/
theorem exists_dev_ge_of_variance_ge (x : ι → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : c ^ 2 ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i, (x i - mean x) ^ 2) :
    ∃ i, c ≤ |x i - mean x| := by
  classical
  by_contra hne
  have hlt : ∀ i, (x i - mean x) ^ 2 < c ^ 2 := by
    intro i
    have hi : |x i - mean x| < c := by
      exact lt_of_not_ge (by intro hge; exact hne ⟨i, hge⟩)
    exact sq_lt_sq.mpr (by simpa [abs_of_nonneg hc] using hi)
  have hsum : ∑ i, (x i - mean x) ^ 2 < (∑ _ : ι, (c ^ 2 : ℝ)) := by
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hlt i)
  have hcard : (∑ _ : ι, (c ^ 2 : ℝ)) = (Fintype.card ι : ℝ) * c ^ 2 := by simp
  rw [hcard] at hsum
  have hn_pos : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have h' : (Fintype.card ι : ℝ) * c ^ 2 ≤ ∑ i, (x i - mean x) ^ 2 := by
    calc
      (Fintype.card ι : ℝ) * c ^ 2
          ≤ (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ)⁻¹ * ∑ i, (x i - mean x) ^ 2) := by
              exact mul_le_mul_of_nonneg_left h (le_of_lt hn_pos)
      _ = ∑ i, (x i - mean x) ^ 2 := by
              rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]
  nlinarith

end Floor

/-! ## 5. L2(a) 有限 pair-square（T0c 代数核） -/

section PairSquare

/-- L2(a)（T0c 代数核）：(Σ m)² = Σ_{i,j} m i · m j（有序对，含自对）。 -/
theorem pairSum_eq_square {ι : Type*} [Fintype ι] (m : ι → ℂ) :
    (∑ i, m i) ^ 2 = ∑ i, ∑ j, m i * m j := by
  rw [pow_two]
  exact Fintype.sum_mul_sum m m

end PairSquare

/-! ## 5. L0 奇特征有限正交性（DirichletCharacter 正交性的奇特征投影版） -/

section OddOrthogonality





theorem odd_sum_char_inv_mul_char_eq {a : ZMod N} (ha : IsUnit a) (b : ZMod N) :
    (∑ χ : DirichletCharacter ℂ N, (1 - χ (-1)) * (χ a⁻¹ * χ b))
      = (if a = b then (N.totient : ℂ) else 0) - (if a = -b then (N.totient : ℂ) else 0) := by
  have h1 : ∑ χ : DirichletCharacter ℂ N, χ a⁻¹ * χ b = if a = b then (N.totient : ℂ) else 0 :=
    DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) ha b
  have h2 : ∑ χ : DirichletCharacter ℂ N, χ a⁻¹ * χ (-b) = if a = -b then (N.totient : ℂ) else 0 :=
    DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) ha (-b)
  have hneg : ∑ χ : DirichletCharacter ℂ N, χ (-1) * (χ a⁻¹ * χ b)
      = ∑ χ : DirichletCharacter ℂ N, χ a⁻¹ * χ (-b) := by
    apply Finset.sum_congr rfl
    intro χ _
    calc
      χ (-1) * (χ a⁻¹ * χ b) = χ a⁻¹ * (χ (-1) * χ b) := by ring
      _ = χ a⁻¹ * χ ((-1) * b) := by rw [← map_mul]
      _ = χ a⁻¹ * χ (-b) := by rw [neg_one_mul]
  calc
    ∑ χ : DirichletCharacter ℂ N, (1 - χ (-1)) * (χ a⁻¹ * χ b)
        = ∑ χ : DirichletCharacter ℂ N, (χ a⁻¹ * χ b - χ (-1) * (χ a⁻¹ * χ b)) := by
            apply Finset.sum_congr rfl
            intro χ _
            rw [sub_mul, one_mul]
    _ = ∑ χ : DirichletCharacter ℂ N, χ a⁻¹ * χ b - ∑ χ : DirichletCharacter ℂ N, χ (-1) * (χ a⁻¹ * χ b) := by
            rw [Finset.sum_sub_distrib]
    _ = ∑ χ : DirichletCharacter ℂ N, χ a⁻¹ * χ b - ∑ χ : DirichletCharacter ℂ N, χ a⁻¹ * χ (-b) := by
            rw [hneg]
    _ = (if a = b then (N.totient : ℂ) else 0) - (if a = -b then (N.totient : ℂ) else 0) := by
            rw [h1, h2]

end OddOrthogonality

/-! ## 6. L3 解析输入 bundle（条件性主定理） -/

section Bundle

open Classical

/-- 解析输入 bundle（FamilyWeilData）：零点高度、权重、archimedean 项、素数侧项、
以及 GW 显式公式 ansatz（解析输入，不在 Lean 内证明；本结构不 import GRH/grh-condensed）。 -/
structure FamilyWeilData (N : ℕ) where
  zeroHeights : DirichletCharacter ℂ N → Finset ℝ
  w : ℝ → ℝ
  arch : DirichletCharacter ℂ N → ℝ
  primeTerm : DirichletCharacter ℂ N → ℝ
  gwAnsatz : ∀ χ : DirichletCharacter ℂ N,
    (∑ γ ∈ zeroHeights χ, w γ) = arch χ + primeTerm χ

/-- L3 主定理（条件性）：在 gwAnsatz（GW 显式公式）假设下，
族平均 pair-sum 等于族平均 (arch + primeTerm)² —— 全程无 sorry，条件全在 data 内。 -/
theorem familyPairSum_of_gw {N : ℕ} (data : FamilyWeilData N) :
    (2 / (N.totient : ℝ)) * ∑ χ : {χ : DirichletCharacter ℂ N // χ.Odd},
        (∑ γ ∈ data.zeroHeights (χ : DirichletCharacter ℂ N), data.w γ) ^ 2
      = (2 / (N.totient : ℝ)) * ∑ χ : {χ : DirichletCharacter ℂ N // χ.Odd},
          (data.arch (χ : DirichletCharacter ℂ N) + data.primeTerm (χ : DirichletCharacter ℂ N)) ^ 2 := by
  apply congrArg (fun t => (2 / (N.totient : ℝ)) * t)
  apply Finset.sum_congr rfl
  intro χ _
  rw [data.gwAnsatz (χ : DirichletCharacter ℂ N)]

end Bundle

end GHProof.WeilIdentity

#print axioms GHProof.WeilIdentity.dft_sum_mul
#print axioms GHProof.WeilIdentity.weilIdentity_no_div
#print axioms GHProof.WeilIdentity.weilIdentity
#print axioms GHProof.WeilIdentity.weilIdentity_truncated
#print axioms GHProof.WeilIdentity.weilCoeff_eq_dft_indicator
#print axioms GHProof.WeilIdentity.card_mul_sum_sq_eq_sum_sq_add
#print axioms GHProof.WeilIdentity.mean_sq_add_mean_sq_dev
#print axioms GHProof.WeilIdentity.exists_dev_ge_of_variance_ge
#print axioms GHProof.WeilIdentity.pairSum_eq_square
#print axioms GHProof.WeilIdentity.familyPairSum_of_gw
#print axioms GHProof.WeilIdentity.odd_sum_char_inv_mul_char_eq
