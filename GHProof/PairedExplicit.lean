/- Provenance: adapted from the internal Step-10 formalization of the paired explicit formula card.
   Proof bodies preserved verbatim (internal source sha256 25eb19d5...). Namespace renamed. -/






























import Mathlib

noncomputable section

open scoped BigOperators

namespace GHProof.PairedExplicit



section CoreSeven

/-- Lemma 1（双线性重排）：两个 finsum 的乘积 = 双重和（P-KER/P-SQ 一般形态）。 -/
theorem sum_mul_sum_eq_double {ι κ : Type*} (A : Finset ι) (B : Finset κ) (f : ι → ℂ) (g : κ → ℂ) :
    (∑ i ∈ A, f i) * (∑ j ∈ B, g j) = ∑ i ∈ A, ∑ j ∈ B, f i * g j := by
  rw [Finset.mul_sum]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Lemma 2（P-SQ 秩-1 平方）：平方 = 双重和（对角专用）。 -/
theorem sum_sq_eq_double {ι : Type*} (A : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ A, f i) * (∑ i ∈ A, f i) = ∑ i ∈ A, ∑ j ∈ A, f i * f j := by
  exact sum_mul_sum_eq_double A A f f

/-- Lemma 3（缺口① 核心恒等式）：两因子 partfrac 乘积 = Σ_{ρ,ρ'} 重排。 -/
theorem partfrac_prod_double_sum {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (A : Finset ι) (B : Finset κ) (s z : ℂ) (c : ι → ℂ) (d : κ → ℂ) (p : ι → ℂ) (q : κ → ℂ) :
    (∑ i ∈ A, c i / (s - p i)) * (∑ j ∈ B, d j / (z - q j))
      = ∑ i ∈ A, ∑ j ∈ B, c i * d j / ((s - p i) * (z - q j)) := by
  rw [sum_mul_sum_eq_double]
  refine Finset.sum_congr rfl ?_
  intro i hi
  refine Finset.sum_congr rfl ?_
  intro j hj
  exact div_mul_div_comm (a := c i) (b := s - p i) (c := d j) (d := z - q j)

/-- Lemma 4（单窗口差分）：D ⊆ D₁ ⇒ 差 = 带和。 -/
theorem window_sum_diff {ι : Type*} [DecidableEq ι] (D D₁ : Finset ι) (h : D ⊆ D₁) (f : ι → ℂ) :
    (∑ i ∈ D₁, f i) - (∑ i ∈ D, f i) = ∑ i ∈ (D₁ \ D), f i := by
  rw [← Finset.sum_sdiff h]
  abel

/-- Lemma 5（配对窗口差分）：两带分解（zeros_band 的代数镜像）。 -/
theorem paired_window_sum_diff {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (D D₁ : Finset ι) (h : D ⊆ D₁) (D' D₁' : Finset κ) (h' : D' ⊆ D₁')
    (g : ι → κ → ℂ) :
    (∑ i ∈ D₁, ∑ j ∈ D₁', g i j) - (∑ i ∈ D, ∑ j ∈ D', g i j)
      = (∑ i ∈ D₁ \ D, ∑ j ∈ D₁', g i j) + (∑ i ∈ D, ∑ j ∈ D₁' \ D', g i j) := by
  calc
    (∑ i ∈ D₁, ∑ j ∈ D₁', g i j) - (∑ i ∈ D, ∑ j ∈ D', g i j)
        = ((∑ i ∈ D₁ \ D, ∑ j ∈ D₁', g i j) + (∑ i ∈ D, ∑ j ∈ D₁', g i j)) - (∑ i ∈ D, ∑ j ∈ D', g i j) := by
            rw [← Finset.sum_sdiff h]
    _ = (∑ i ∈ D₁ \ D, ∑ j ∈ D₁', g i j) + ((∑ i ∈ D, ∑ j ∈ D₁', g i j) - (∑ i ∈ D, ∑ j ∈ D', g i j)) := by
            abel
    _ = (∑ i ∈ D₁ \ D, ∑ j ∈ D₁', g i j) + (∑ i ∈ D, ∑ j ∈ D₁' \ D', g i j) := by
            have hinner : (∑ i ∈ D, ∑ j ∈ D₁', g i j) - (∑ i ∈ D, ∑ j ∈ D', g i j) = (∑ i ∈ D, ∑ j ∈ D₁' \ D', g i j) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl ?_
              intro i hi
              exact window_sum_diff D' D₁' h' (fun j => g i j)
            rw [hinner]

/-- Lemma 6（配对分解）：主项 + 三交叉项（精确恒等式）。 -/
theorem paired_decomp {ι : Type*} [DecidableEq ι] (X : Finset ι) (W E W' E' : ι → ℂ) :
    (∑ χ ∈ X, (W χ + E χ) * (W' χ + E' χ))
      = (∑ χ ∈ X, W χ * W' χ) + (∑ χ ∈ X, W χ * E' χ)
        + (∑ χ ∈ X, E χ * W' χ) + (∑ χ ∈ X, E χ * E' χ) := by
  simp only [add_mul, mul_add, Finset.sum_add_distrib]
  abel

/-- Lemma 7（有限模型一致误差界）：|E(s,z)| ≤ C_B²·(2logN+1)·L² 的镜像（总和版）。
M₁=M₂=C_B·L、M₃=M₄=C_B·L·logN 时右端 = |X|·C_B²·(2·logN+1)·L²（解析对应）。 -/
theorem paired_cross_bound {ι : Type*} [DecidableEq ι] (X : Finset ι) (W E W' E' : ι → ℂ)
    (M₁ M₂ M₃ M₄ : ℝ) (hX : X.Nonempty)
    (hE : ∀ χ ∈ X, ‖E χ‖ ≤ M₁) (hE' : ∀ χ ∈ X, ‖E' χ‖ ≤ M₂)
    (hW : ∀ χ ∈ X, ‖W χ‖ ≤ M₃) (hW' : ∀ χ ∈ X, ‖W' χ‖ ≤ M₄) :
    ‖(∑ χ ∈ X, W χ * E' χ) + (∑ χ ∈ X, E χ * W' χ) + (∑ χ ∈ X, E χ * E' χ)‖
      ≤ (X.card : ℝ) * (M₃ * M₂ + M₁ * M₄ + M₁ * M₂) := by
  have hM30 : 0 ≤ M₃ := by
    rcases hX with ⟨χ₀, hχ₀⟩
    exact (norm_nonneg (W χ₀)).trans (hW χ₀ hχ₀)
  have hM10 : 0 ≤ M₁ := by
    rcases hX with ⟨χ₀, hχ₀⟩
    exact (norm_nonneg (E χ₀)).trans (hE χ₀ hχ₀)
  have h1 : ‖∑ χ ∈ X, W χ * E' χ‖ ≤ ∑ χ ∈ X, M₃ * M₂ := by
    calc
      ‖∑ χ ∈ X, W χ * E' χ‖ ≤ ∑ χ ∈ X, ‖W χ * E' χ‖ := norm_sum_le X (fun χ => W χ * E' χ)
      _ ≤ ∑ χ ∈ X, M₃ * M₂ := by
        refine Finset.sum_le_sum ?_
        intro χ hχ
        calc
          ‖W χ * E' χ‖ = ‖W χ‖ * ‖E' χ‖ := norm_mul _ _
          _ ≤ M₃ * M₂ := mul_le_mul (hW χ hχ) (hE' χ hχ) (norm_nonneg (E' χ)) hM30
  have h2 : ‖∑ χ ∈ X, E χ * W' χ‖ ≤ ∑ χ ∈ X, M₁ * M₄ := by
    calc
      ‖∑ χ ∈ X, E χ * W' χ‖ ≤ ∑ χ ∈ X, ‖E χ * W' χ‖ := norm_sum_le X (fun χ => E χ * W' χ)
      _ ≤ ∑ χ ∈ X, M₁ * M₄ := by
        refine Finset.sum_le_sum ?_
        intro χ hχ
        calc
          ‖E χ * W' χ‖ = ‖E χ‖ * ‖W' χ‖ := norm_mul _ _
          _ ≤ M₁ * M₄ := mul_le_mul (hE χ hχ) (hW' χ hχ) (norm_nonneg (W' χ)) hM10
  have h3 : ‖∑ χ ∈ X, E χ * E' χ‖ ≤ ∑ χ ∈ X, M₁ * M₂ := by
    calc
      ‖∑ χ ∈ X, E χ * E' χ‖ ≤ ∑ χ ∈ X, ‖E χ * E' χ‖ := norm_sum_le X (fun χ => E χ * E' χ)
      _ ≤ ∑ χ ∈ X, M₁ * M₂ := by
        refine Finset.sum_le_sum ?_
        intro χ hχ
        calc
          ‖E χ * E' χ‖ = ‖E χ‖ * ‖E' χ‖ := norm_mul _ _
          _ ≤ M₁ * M₂ := mul_le_mul (hE χ hχ) (hE' χ hχ) (norm_nonneg (E' χ)) hM10
  calc
    ‖(∑ χ ∈ X, W χ * E' χ) + (∑ χ ∈ X, E χ * W' χ) + (∑ χ ∈ X, E χ * E' χ)‖
        ≤ ‖(∑ χ ∈ X, W χ * E' χ) + (∑ χ ∈ X, E χ * W' χ)‖ + ‖∑ χ ∈ X, E χ * E' χ‖ :=
            norm_add_le ((∑ χ ∈ X, W χ * E' χ) + (∑ χ ∈ X, E χ * W' χ)) (∑ χ ∈ X, E χ * E' χ)
    _ ≤ ‖∑ χ ∈ X, W χ * E' χ‖ + ‖∑ χ ∈ X, E χ * W' χ‖ + ‖∑ χ ∈ X, E χ * E' χ‖ := by
            exact add_le_add
              (norm_add_le (∑ χ ∈ X, W χ * E' χ) (∑ χ ∈ X, E χ * W' χ)) (le_refl (‖∑ χ ∈ X, E χ * E' χ‖))
    _ ≤ (∑ χ ∈ X, M₃ * M₂) + (∑ χ ∈ X, M₁ * M₄) + (∑ χ ∈ X, M₁ * M₂) :=
        add_le_add (add_le_add h1 h2) h3
    _ = ∑ χ ∈ X, (M₃ * M₂ + M₁ * M₄ + M₁ * M₂) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    _ = (X.card : ℝ) * (M₃ * M₂ + M₁ * M₄ + M₁ * M₂) := by
        rw [Finset.sum_const, nsmul_eq_mul]

end CoreSeven



section Normalization

/-- Lemma 8（归一化一致误差界）：(1/|X|)·‖交叉和‖ ≤ M₃M₂+M₁M₄+M₁M₂。 -/
theorem paired_cross_bound_norm {ι : Type*} [DecidableEq ι] (X : Finset ι)
    (W E W' E' : ι → ℂ) (M₁ M₂ M₃ M₄ : ℝ) (hX : X.Nonempty)
    (hE : ∀ χ ∈ X, ‖E χ‖ ≤ M₁) (hE' : ∀ χ ∈ X, ‖E' χ‖ ≤ M₂)
    (hW : ∀ χ ∈ X, ‖W χ‖ ≤ M₃) (hW' : ∀ χ ∈ X, ‖W' χ‖ ≤ M₄) :
    ‖(1 / (X.card : ℝ)) • ((∑ χ ∈ X, W χ * E' χ) + (∑ χ ∈ X, E χ * W' χ)
        + (∑ χ ∈ X, E χ * E' χ))‖ ≤ M₃ * M₂ + M₁ * M₄ + M₁ * M₂ := by
  have hcard_pos : 0 < X.card := Finset.card_pos.mpr hX
  have hc : 0 ≤ (1 / (X.card : ℝ)) := div_nonneg (by norm_num) (Nat.cast_nonneg _)
  have hb := paired_cross_bound X W E W' E' M₁ M₂ M₃ M₄ hX hE hE' hW hW'
  calc
    ‖(1 / (X.card : ℝ)) • ((∑ χ ∈ X, W χ * E' χ) + (∑ χ ∈ X, E χ * W' χ)
        + (∑ χ ∈ X, E χ * E' χ))‖
        = ‖(1 / (X.card : ℝ))‖ * ‖(∑ χ ∈ X, W χ * E' χ) + (∑ χ ∈ X, E χ * W' χ)
            + (∑ χ ∈ X, E χ * E' χ)‖ := norm_smul _ _
    _ = (1 / (X.card : ℝ)) * ‖(∑ χ ∈ X, W χ * E' χ) + (∑ χ ∈ X, E χ * W' χ)
            + (∑ χ ∈ X, E χ * E' χ)‖ := by rw [Real.norm_of_nonneg hc]
    _ ≤ (1 / (X.card : ℝ)) * ((X.card : ℝ) * (M₃ * M₂ + M₁ * M₄ + M₁ * M₂)) :=
        mul_le_mul_of_nonneg_left hb hc
    _ = M₃ * M₂ + M₁ * M₄ + M₁ * M₂ := by
        have hc0 : (X.card : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hcard_pos)
        rw [← mul_assoc, one_div_mul_cancel hc0, one_mul]

end Normalization



section Conditions

variable (Zeros : (N : ℕ) → DirichletCharacter ℂ N → Finset ℂ)



def hDist (N : ℕ) (T : ℝ) : Prop :=
  ∀ (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / Real.log (N : ℝ) ≤ s.re → s.re ≤ 1 / 8 → |s.im| ≤ T →
      ∀ ρ ∈ Zeros N χ, 1 / Real.log (N : ℝ) ≤ ‖((1 / 2 : ℂ) + s) - ρ‖



def hGRHWindow (N : ℕ) (T : ℝ) : Prop :=
  ∀ (χ : DirichletCharacter ℂ N) (ρ : ℂ), ρ ∈ Zeros N χ → |ρ.im| ≤ T + 7 / 2 → ρ.re ≤ 1 / 2

/-- allOnCriticalLine（GRH 全在线，比 hGRHWindow 强）：Re ρ = 1/2。 -/
def allOnCriticalLine (N : ℕ) : Prop :=
  ∀ (χ : DirichletCharacter ℂ N) (ρ : ℂ), ρ ∈ Zeros N χ → ρ.re = 1 / 2

end Conditions

/-! ## 4. 具体有限模型对象（部分分式核 + 窗口求和，叙述用特化） -/

section ConcreteModel

/-- 部分分式核 p(s;Z) = Σ_{ρ∈Z} 1/(s−ρ)（有限和恒等式；ℂ 上总除法）。 -/
def kernel (s : ℂ) (Z : Finset ℂ) : ℂ :=
  ∑ ρ ∈ Z, (1 : ℂ) / (s - ρ)

/-- 部分分式核乘积重排（partfrac_prod_double_sum 在 c=d=1、p=q=id 的特化）：
p(s;Z₁)·p(z;Z₂) = Σ_{ρ∈Z₁} Σ_{ρ'∈Z₂} 1/((s−ρ)(z−ρ'))。 -/
theorem kernel_mul_kernel (s z : ℂ) (Z₁ Z₂ : Finset ℂ) :
    kernel s Z₁ * kernel z Z₂
      = ∑ ρ ∈ Z₁, ∑ ρ' ∈ Z₂, (1 : ℂ) / ((s - ρ) * (z - ρ')) := by
  simpa [kernel] using
    partfrac_prod_double_sum (A := Z₁) (B := Z₂) (s := s) (z := z)
      (c := fun _ => (1 : ℂ)) (d := fun _ => (1 : ℂ)) (p := fun ρ => ρ) (q := fun ρ' => ρ')

/-- 窗口求和 W_Z(s; t₀, r) = Σ_{ρ∈Z, |Im ρ − t₀| ≤ r} 1/(s−ρ)。 -/
def windowSum (Z : Finset ℂ) (s : ℂ) (t₀ r : ℝ) : ℂ :=
  ∑ ρ ∈ Z.filter (fun ρ => |ρ.im - t₀| ≤ r), (1 : ℂ) / (s - ρ)

/-- 两个过滤和的差 = 「p∧¬q」子集和 − 「q∧¬p」子集和（窗口差分底层）。 -/
theorem filter_sum_sub_filter_sum {ι M : Type*} [AddCommGroup M] (s : Finset ι) (p q : ι → Prop)
    [DecidablePred p] [DecidablePred q] (f : ι → M) :
    (∑ i ∈ s.filter p, f i) - (∑ i ∈ s.filter q, f i)
      = (∑ i ∈ s.filter (fun i => p i ∧ ¬ q i), f i)
        - (∑ i ∈ s.filter (fun i => q i ∧ ¬ p i), f i) := by
  classical
  rw [Finset.sum_filter (s := s) (p := p) (f := f),
      Finset.sum_filter (s := s) (p := q) (f := f),
      Finset.sum_filter (s := s) (p := fun i => p i ∧ ¬ q i) (f := f),
      Finset.sum_filter (s := s) (p := fun i => q i ∧ ¬ p i) (f := f)]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hp : p i <;> by_cases hq : q i <;> simp [hp, hq]

/-- 窗口差分（具体）：两个窗口 (t₀,r) 与 (t₀',r') 的差 = 相应子集上的和差。 -/
theorem windowSum_sub (Z : Finset ℂ) (s : ℂ) (t₀ r t₀' r' : ℝ) :
    windowSum Z s t₀ r - windowSum Z s t₀' r'
      = (∑ ρ ∈ Z.filter (fun ρ => |ρ.im - t₀| ≤ r ∧ ¬ (|ρ.im - t₀'| ≤ r')),
            (1 : ℂ) / (s - ρ))
        - (∑ ρ ∈ Z.filter (fun ρ => |ρ.im - t₀'| ≤ r' ∧ ¬ (|ρ.im - t₀| ≤ r)),
            (1 : ℂ) / (s - ρ)) := by
  unfold windowSum
  classical
  exact filter_sum_sub_filter_sum Z (fun ρ => |ρ.im - t₀| ≤ r) (fun ρ => |ρ.im - t₀'| ≤ r')
    (fun ρ => (1 : ℂ) / (s - ρ))

end ConcreteModel

end GHProof.PairedExplicit

#print axioms GHProof.PairedExplicit.sum_mul_sum_eq_double
#print axioms GHProof.PairedExplicit.sum_sq_eq_double
#print axioms GHProof.PairedExplicit.partfrac_prod_double_sum
#print axioms GHProof.PairedExplicit.window_sum_diff
#print axioms GHProof.PairedExplicit.paired_window_sum_diff
#print axioms GHProof.PairedExplicit.paired_decomp
#print axioms GHProof.PairedExplicit.paired_cross_bound
#print axioms GHProof.PairedExplicit.paired_cross_bound_norm
#print axioms GHProof.PairedExplicit.kernel_mul_kernel
#print axioms GHProof.PairedExplicit.filter_sum_sub_filter_sum
#print axioms GHProof.PairedExplicit.windowSum_sub
