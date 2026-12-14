import Mathlib






























set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

noncomputable section

open scoped BigOperators
open Classical
open Matrix

namespace GHProof.E1E6

/-! # 1. T_N = P_N − D_N − K_N（对象恒等式；E3 有限版）

原命题（c4_channel.md:16，E1 行）：T_N = P_N − D_N − K_N；
E3（c4_channel.md:19）：(2/φ)Σ_χ |L'/L(1/2+s₀,χ)|² = T_N(s₀,s̄₀) + D_N(2σ₀) + K_N(s₀,s̄₀)。
矩阵形态的有限版：T = P − D − K ⟺ P = T + D + K（纯代数，ring）。 -/

section TdefSection

/-- Tdef：T_N = P_N − D_N − K_N 的矩阵形态（finite）。 -/
def Tdef {n : Type} (P D K : Matrix n n ℝ) : Matrix n n ℝ := P - D - K

/-- Tdef 展开（finite）：Tdef P D K = P − (D + K)，逐元相减。 -/
theorem Tdef_unfold {n : Type} (P D K : Matrix n n ℝ) :
    Tdef P D K = P - (D + K) := by
  ext i j
  simp [Tdef]
  abel

/-- E3 有限版（和形式，finite 真证）：Tdef P D K + D + K = P。
对应原 E3 的「P = T + D + K」一侧（c4_channel.md:19）。 -/
theorem Tdef_add_D_K {n : Type} (P D K : Matrix n n ℝ) :
    Tdef P D K + D + K = P := by
  ext i j
  simp [Tdef]
  abel

/-- E3 有限版（双向，finite 真证）：T = Tdef P D K ⟺ P = T + D + K。
即「T_N = P_N − D_N − K_N」与「(2/φ)Σ_χ|L'/L|² = T_N + D_N + K_N」两种展开互推
（轨道 3 等价引理的矩阵层）。 -/
theorem e3_finite_iff {n : Type} (P D K T : Matrix n n ℝ) :
    T = Tdef P D K ↔ P = T + D + K := by
  constructor
  · intro h
    rw [h]
    ext i j
    simp [Tdef]
    abel
  · intro h
    rw [h]
    ext i j
    simp [Tdef]
    abel






theorem e3_anchor_identity_N210 :
    (8.304192278782 : ℝ) = 22.524919995025 - 12.373047816634 - 1.847679899609 := by
  norm_num

end TdefSection












section E1Orthogonality

variable {N : ℕ} [NeZero N]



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

/-- 奇特征上投影值 = 2（辅助）。 -/
lemma proj_odd_mul {a b : ZMod N} (χ : DirichletCharacter ℂ N) (hχ : χ.Odd) :
    (1 - χ (-1)) * (χ a⁻¹ * χ b) = 2 * (χ a⁻¹ * χ b) := by
  rw [hχ]
  ring

/-- 偶特征上投影值 = 0（辅助）。 -/
lemma proj_even_mul {a b : ZMod N} (χ : DirichletCharacter ℂ N) (hχ : χ.Even) :
    (1 - χ (-1)) * (χ a⁻¹ * χ b) = 0 := by
  rw [hχ]
  ring

/-- 投影逐点等式：(1 − χ(−1))·χ(a⁻¹)χ(b) = 2·(1_{χ Odd}·χ(a⁻¹)χ(b))（辅助）。 -/
lemma proj_eq_two_indicator {a b : ZMod N} (χ : DirichletCharacter ℂ N) :
    (1 - χ (-1)) * (χ a⁻¹ * χ b) = 2 * (if χ.Odd then χ a⁻¹ * χ b else 0) := by
  by_cases hχ : χ.Odd
  · rw [proj_odd_mul χ hχ]
    simp [hχ]
  · have heven : χ.Even := (DirichletCharacter.even_or_odd χ).resolve_right hχ
    rw [proj_even_mul χ heven]
    simp [hχ]

/-- E1（奇特征正交性，finite 真证）：Σ_{χ Odd} χ(a⁻¹)χ(b) = (φ(N)/2)·(1_{a=b} − 1_{a=−b})。
证明：投影恒等式（L0）的两侧同除 2——(1−χ(−1)) 在奇特征上逐点=2、
偶特征上逐点=0，故 Σ_{全 χ}(1−χ(−1))·… = 2·Σ_{χ Odd} …。 -/
theorem e1_odd_char_orthogonality {a : ZMod N} (ha : IsUnit a) (b : ZMod N) :
    (∑ χ : {χ : DirichletCharacter ℂ N // χ.Odd}, (χ.1 a⁻¹) * χ.1 b)
      = ((N.totient : ℂ) / 2) * ((if a = b then 1 else 0) - (if a = -b then 1 else 0)) := by
  let X : ℂ := if a = b then 1 else 0
  let Y : ℂ := if a = -b then 1 else 0
  have hL0 : ∑ χ : DirichletCharacter ℂ N, (1 - χ (-1)) * (χ a⁻¹ * χ b)
      = (N.totient : ℂ) * X - (N.totient : ℂ) * Y := by
    have hmain := odd_sum_char_inv_mul_char_eq ha b
    simpa [X, Y] using hmain
  have hsum_proj : (∑ χ : DirichletCharacter ℂ N, (1 - χ (-1)) * (χ a⁻¹ * χ b))
      = 2 * ∑ χ : DirichletCharacter ℂ N, (if χ.Odd then χ a⁻¹ * χ b else 0) := by
    calc
      ∑ χ : DirichletCharacter ℂ N, (1 - χ (-1)) * (χ a⁻¹ * χ b)
          = ∑ χ : DirichletCharacter ℂ N, 2 * (if χ.Odd then χ a⁻¹ * χ b else 0) := by
              apply Finset.sum_congr rfl
              intro χ _
              exact proj_eq_two_indicator χ
      _ = 2 * ∑ χ : DirichletCharacter ℂ N, (if χ.Odd then χ a⁻¹ * χ b else 0) := by
              rw [Finset.mul_sum]
  have hbridge : (∑ χ : DirichletCharacter ℂ N, (if χ.Odd then χ a⁻¹ * χ b else 0))
      = ∑ χ : {χ : DirichletCharacter ℂ N // χ.Odd}, (χ.1 a⁻¹) * χ.1 b := by
    calc
      ∑ χ : DirichletCharacter ℂ N, (if χ.Odd then χ a⁻¹ * χ b else 0)
          = ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ N)) with χ.Odd, χ a⁻¹ * χ b := by
              exact (Finset.sum_filter (s := Finset.univ)
                (p := fun χ : DirichletCharacter ℂ N => χ.Odd)
                (f := fun χ => χ a⁻¹ * χ b)).symm
      _ = ∑ χ : {χ : DirichletCharacter ℂ N // χ.Odd}, (χ.1 a⁻¹) * χ.1 b := by
              exact Finset.sum_subtype
                (s := (Finset.univ : Finset (DirichletCharacter ℂ N)).filter
                  (fun χ => χ.Odd))
                (p := fun χ : DirichletCharacter ℂ N => χ.Odd)
                (h := by intro x; simp [Finset.mem_filter])
                (f := fun χ => χ a⁻¹ * χ b)
  calc
    ∑ χ : {χ : DirichletCharacter ℂ N // χ.Odd}, (χ.1 a⁻¹) * χ.1 b
        = ∑ χ : DirichletCharacter ℂ N, (if χ.Odd then χ a⁻¹ * χ b else 0) := hbridge.symm
    _ = (2 : ℂ)⁻¹ * (2 * ∑ χ : DirichletCharacter ℂ N, (if χ.Odd then χ a⁻¹ * χ b else 0)) := by
        rw [← mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_mul]
    _ = (2 : ℂ)⁻¹ * (∑ χ : DirichletCharacter ℂ N, (1 - χ (-1)) * (χ a⁻¹ * χ b)) := by
        rw [hsum_proj]
    _ = (2 : ℂ)⁻¹ * ((N.totient : ℂ) * X - (N.totient : ℂ) * Y) := by rw [hL0]
    _ = ((N.totient : ℂ) / 2) * (X - Y) := by
        ring_nf
    _ = ((N.totient : ℂ) / 2) * ((if a = b then 1 else 0) - (if a = -b then 1 else 0)) := rfl

end E1Orthogonality








section E2Partfrac

/-- 双线性重排（finite）：(Σ_{i∈A} f i)·(Σ_{j∈B} g j) = Σ_{i∈A}Σ_{j∈B} f i·g j。 -/
theorem sum_mul_sum_eq_double {ι κ : Type*} (A : Finset ι) (B : Finset κ) (f : ι → ℂ) (g : κ → ℂ) :
    (∑ i ∈ A, f i) * (∑ j ∈ B, g j) = ∑ i ∈ A, ∑ j ∈ B, f i * g j := by
  rw [Finset.mul_sum]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]

/-- E2 部分分式展开（有限核心，finite 真证）：
(Σ_{i∈A} c i/(s − p i))·(Σ_{j∈B} d j/(z − q j)) = Σ_{i∈A}Σ_{j∈B} c i·d j/((s − p i)(z − q j))。
即 E2 中两个 (L'/L) Hadamard 展开相乘后的重排骨架。 -/
theorem partfrac_prod_double_sum {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (A : Finset ι) (B : Finset κ) (s z : ℂ) (c : ι → ℂ) (d : κ → ℂ) (p : ι → ℂ) (q : κ → ℂ) :
    (∑ i ∈ A, c i / (s - p i)) * (∑ j ∈ B, d j / (z - q j))
      = ∑ i ∈ A, ∑ j ∈ B, c i * d j / ((s - p i) * (z - q j)) := by
  rw [sum_mul_sum_eq_double]
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  exact div_mul_div_comm (a := c i) (b := s - p i) (c := d j) (d := z - q j)

end E2Partfrac







section E4Rayleigh

open scoped InnerProductSpace

variable {n E : Type*}

/-! ### Gram（Lemma 1：有限维 PSD Gram） -/

section Gram

/-- Gram 矩阵元（mathlib 内建 Matrix.gram 的逐点式）。 -/
@[simp]
theorem gram_apply [Inner ℝ E] (v : n → E) (i j : n) :
    (Matrix.gram ℝ v) i j = ⟪v i, v j⟫_ℝ := rfl

/-- Lemma 1（finite 真证）：有限向量族的 Gram 矩阵正半定。 -/
theorem gram_posSemidef [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] (v : n → E) :
    (Matrix.gram ℝ v).PosSemidef := Matrix.posSemidef_gram ℝ v

end Gram

/-! ### Rayleigh（Lemma 2：Rayleigh 商不等式 + Cauchy–Schwarz） -/

section Rayleigh

variable {n E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Gram 二次型 = 线性组合范数平方（finite 真证）。 -/
theorem gram_dotProduct_eq_norm_sq [Fintype n] (v : n → E) (x : n → ℝ) :
    x ⬝ᵥ (Matrix.gram ℝ v) *ᵥ x = ‖∑ i, x i • v i‖ ^ 2 := by
  have h := Matrix.star_dotProduct_gram_mulVec (𝕜 := ℝ) v x x
  calc
    x ⬝ᵥ (Matrix.gram ℝ v) *ᵥ x
        = star x ⬝ᵥ (Matrix.gram ℝ v) *ᵥ x := by simp
    _ = ⟪∑ i, x i • v i, ∑ i, x i • v i⟫_ℝ := h
    _ = ‖∑ i, x i • v i‖ ^ 2 := real_inner_self_eq_norm_sq _

/-- Gram 迹 = 范数平方和（finite 真证）。 -/
theorem gram_trace_eq_sum_norm_sq [Fintype n] (v : n → E) :
    (Matrix.gram ℝ v).trace = ∑ i, ‖v i‖ ^ 2 := by
  simp [Matrix.trace, Matrix.diag, Matrix.gram_apply]

/-- E4 有限维核心 1（Rayleigh 商迹界，finite 真证）：
xᵀ G x ≤ trace G · (∑ᵢ xᵢ²)，G = Gram 矩阵。Euclid 范数下 ∑ᵢ xᵢ² = ‖x‖²。 -/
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

/-- E4 有限维核心 2（逐元 Cauchy–Schwarz，finite 真证）：
|Gᵢⱼ| ≤ √(Gᵢᵢ·Gⱼⱼ)（内积 Cauchy–Schwarz；对应 E4 的逐点对角控制）。 -/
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

/-! ### DiagOpNorm（Lemma 2c：PSD ⟹ diag ≤ ‖M‖，entrywise 算子范数桥） -/

section DiagOpNorm

open scoped Matrix.Norms.L2Operator RealInnerProductSpace

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- E4 桥引理（finite 真证）：对 PSD 矩阵 M，对角元 M i i ≤ ‖M‖（ℓ² 算子范数）。
对应原 E4 的「|T_N(s₀,s̄₀)| ≤ ‖T_N‖」（对角值被算子范数控制）的抽象形态。 -/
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

/-- E4 桥引理（绝对值版，finite 真证）：PSD 矩阵 M 满足 |M i i| ≤ ‖M‖。 -/
theorem posSemidef_diag_abs_le_l2_opNorm {M : Matrix n n ℝ} (hM : M.PosSemidef) (i : n) :
    |M i i| ≤ ‖M‖ := by
  rw [abs_of_nonneg (hM.diag_nonneg)]
  exact posSemidef_diag_le_l2_opNorm hM i

end DiagOpNorm

end E4Rayleigh









section CprimeRAmap

/-- C′（E6 反向合成常数）：Cprime C1 S = C1 * S。 -/
def Cprime (C1 S : ℝ) : ℝ := C1 * S

/-- C′ 与 S 交换乘法顺序（trivial，finite）。 -/
theorem Cprime_mul_comm (C1 S : ℝ) : Cprime C1 S = S * C1 := by
  simp [Cprime, mul_comm]

/-- C′ 正值（finite）：C1 > 0 且 S > 0 ⟹ Cprime C1 S > 0。 -/
theorem Cprime_pos {C1 S : ℝ} (h1 : 0 < C1) (h2 : 0 < S) : 0 < Cprime C1 S := by
  exact mul_pos h1 h2

/-- C′ 对 S 单调（finite）：C1 ≥ 0 时 Cprime C1 单调不减。 -/
theorem Cprime_mono_S {C1 S S' : ℝ} (h1 : 0 ≤ C1) (h : S ≤ S') :
    Cprime C1 S ≤ Cprime C1 S' := by
  exact mul_le_mul_of_nonneg_left h h1

/-- RAmap：c=0 映射 A ↦ A − c（A-budget 记账移位）。 -/
def RAmap (A c : ℝ) : ℝ := A - c

/-- RAmap 在 c=0 处为恒等（finite 真证）：RAmap A 0 = A。 -/
theorem RAmap_zero (A : ℝ) : RAmap A 0 = A := by
  simp [RAmap]

/-- RAmap 对 c 反单调（finite 真证）：c ≤ c' ⟹ RAmap A c' ≤ RAmap A c。 -/
theorem RAmap_antitone {A c c' : ℝ} (h : c ≤ c') : RAmap A c' ≤ RAmap A c := by
  unfold RAmap
  linarith

/-- RAmap 等价式（finite 真证）：RAmap A c = t ⟺ A = t + c。 -/
theorem RAmap_eq_iff (A c t : ℝ) : RAmap A c = t ↔ A = t + c := by
  constructor
  · intro h
    unfold RAmap at h
    linarith
  · intro h
    unfold RAmap
    linarith

end CprimeRAmap

/-! # 6. E5/E6 statement 层（Prop 定义；analytic，不在 Lean 内证明）

E5（c4_channel.md:22）：Z(A) = 全奇特征族在 1/logN 尺度的光滑零对计数
= 期望值 + O((logN)^{−A})，对一切 t₀ 一致。
E6（c4_channel.md:23）：Zoff(A+c)（c=O(1)，离对角版本）⟹ ‖T_N‖ ≤ C′(logN)^{−A}
（自证骨架，常数 C′ 待核-1）。
本节只给 Prop 定义 + 权重 w 的初等界（真证）；E1–E6 整体归约链不写成 Lean 定理。 -/

section StatementLayer

/-- E5 光滑零指示权重（1/logN 尺度）：w(γ) = σ₀/(σ₀² + (t₀ − γ)²)
（c4_channel.md:22 的 w）。 -/
def smoothZeroIndicator (σ₀ t₀ γ : ℝ) : ℝ := σ₀ / (σ₀ ^ 2 + (t₀ - γ) ^ 2)

/-- 权重非负（finite 真证）：σ₀ ≥ 0 ⟹ w(γ) ≥ 0。 -/
theorem smoothZeroIndicator_nonneg {σ₀ t₀ γ : ℝ} (hσ : 0 ≤ σ₀) :
    0 ≤ smoothZeroIndicator σ₀ t₀ γ := by
  unfold smoothZeroIndicator
  exact div_nonneg hσ (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- 权重上界（finite 真证）：σ₀ > 0 ⟹ w(γ) ≤ 1/σ₀（光滑零指示的上界）。 -/
theorem smoothZeroIndicator_le_inv {σ₀ t₀ γ : ℝ} (hσ : 0 < σ₀) :
    smoothZeroIndicator σ₀ t₀ γ ≤ σ₀⁻¹ := by
  unfold smoothZeroIndicator
  have hden : σ₀ ^ 2 ≤ σ₀ ^ 2 + (t₀ - γ) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
  have hsq : 0 < σ₀ ^ 2 := sq_pos_of_ne_zero hσ.ne'
  calc
    σ₀ / (σ₀ ^ 2 + (t₀ - γ) ^ 2) ≤ σ₀ / σ₀ ^ 2 :=
        div_le_div_of_nonneg_left (le_of_lt hσ) hsq hden
    _ = σ₀⁻¹ := by
        field_simp [hσ.ne']

/-- E5（Z(A) 零密度型界；analytic；statement-only，不证）：
全奇特征族在 1/logN 尺度的光滑零对计数与期望值之差 ≤ C·(logN)^{−A}，
对一切 t₀ ∈ [0,T] 一致。
zeros 为每特征的零点高度多重集；expect t₀ 按原 E5 = D_N(2σ₀) + K_N(s₀,s̄₀)
− Σ_χ|B_χ|² − Σ_χ 2Re(B̄_χ·Σ_γ w(γ))（B_χ/D_N/K_N 为解析输入，不进 Lean）。
原命题量词（c4_channel.md:20-21）：∀N 平方自由偶、∀t₀∈[0,T]、∀σ₀∈(1/logN,1/8)。 -/
def ZeroPairRigidity {ι : Type*} [Fintype ι] (N : ℕ) (A C T σ₀ : ℝ)
    (zeros : ι → Finset ℝ) (expect : ℝ → ℝ) : Prop :=
  ∀ t₀ : ℝ, t₀ ∈ Set.Icc 0 T →
    |(∑ χ : ι, (∑ γ ∈ zeros χ, smoothZeroIndicator σ₀ t₀ γ) ^ 2) - expect t₀|
      ≤ C * (Real.log (N : ℝ)) ^ (-A)

/-- B1 型范数界（statement-only 形态）：‖T_N‖ ≤ C·(logN)^{−A}
（E4 的 B1 输入 c4_channel.md:20；E6 的结论 c4_channel.md:23）。 -/
def TnNormBound (N : ℕ) (A C : ℝ) (TnNorm : ℝ) : Prop :=
  TnNorm ≤ C * (Real.log (N : ℝ)) ^ (-A)







def E6Sufficiency (Zoff : Prop) (TnBound : Prop) : Prop := Zoff → TnBound

end StatementLayer

end GHProof.E1E6

#print axioms GHProof.E1E6.Tdef_unfold
#print axioms GHProof.E1E6.Tdef_add_D_K
#print axioms GHProof.E1E6.e3_finite_iff
#print axioms GHProof.E1E6.e3_anchor_identity_N210
#print axioms GHProof.E1E6.odd_sum_char_inv_mul_char_eq
#print axioms GHProof.E1E6.e1_odd_char_orthogonality
#print axioms GHProof.E1E6.sum_mul_sum_eq_double
#print axioms GHProof.E1E6.partfrac_prod_double_sum
#print axioms GHProof.E1E6.gram_posSemidef
#print axioms GHProof.E1E6.gram_dotProduct_eq_norm_sq
#print axioms GHProof.E1E6.gram_trace_eq_sum_norm_sq
#print axioms GHProof.E1E6.gram_rayleigh_trace
#print axioms GHProof.E1E6.gram_entrywise_abs_le
#print axioms GHProof.E1E6.posSemidef_diag_le_l2_opNorm
#print axioms GHProof.E1E6.posSemidef_diag_abs_le_l2_opNorm
#print axioms GHProof.E1E6.Cprime_mul_comm
#print axioms GHProof.E1E6.Cprime_pos
#print axioms GHProof.E1E6.Cprime_mono_S
#print axioms GHProof.E1E6.RAmap_zero
#print axioms GHProof.E1E6.RAmap_antitone
#print axioms GHProof.E1E6.RAmap_eq_iff
#print axioms GHProof.E1E6.smoothZeroIndicator_nonneg
#print axioms GHProof.E1E6.smoothZeroIndicator_le_inv
