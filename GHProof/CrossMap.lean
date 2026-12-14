import Mathlib




























set_option maxHeartbeats 4000000

noncomputable section

open scoped BigOperators

set_option linter.style.haveILetI false

namespace GHProof.CrossMap

open Classical

variable (Zeros : (N : ℕ) → DirichletCharacter ℂ N → Finset ℂ)
variable (E : ℕ → ℝ → ℝ)
variable (Eχ : (N : ℕ) → DirichletCharacter ℂ N → ℝ → ℝ)
variable (T : ℕ → ℝ)
variable (B1Norm : ℕ → ℝ)






def RAmap (A c : ℝ) : ℝ := A - c


theorem RAmap_c0 (A : ℝ) : RAmap A 0 = A := by
  simp [RAmap]

/-- A 单调：A ≤ A′ ⟹ A − c ≤ A′ − c。 -/
theorem RAmap_mono_A {A A' c : ℝ} (h : A ≤ A') : RAmap A c ≤ RAmap A' c := by
  dsimp [RAmap]
  linarith

/-- c 反单调：c′ ≤ c ⟹ A − c ≤ A − c′（偏移越大目标指数越小，B1 目标越强）。 -/
theorem RAmap_antitone_c {A c c' : ℝ} (h : c' ≤ c) : RAmap A c ≤ RAmap A c' := by
  dsimp [RAmap]
  linarith

/-- 偏移可解性：A − c = A′ ⟺ c = A − A′（c 的账本口径 = 输入指数与目标指数之差）。 -/
theorem RAmap_eq_iff {A A' c : ℝ} : RAmap A c = A' ↔ c = A - A' := by
  constructor <;> intro h <;> dsimp [RAmap] at h ⊢ <;> linarith

/-- 残差恒等式：A − RAmap A c = c。 -/
theorem A_sub_RAmap (A c : ℝ) : A - RAmap A c = c := by
  dsimp [RAmap]
  ring




def sigma0 (N : ℝ) : ℝ := 1 / Real.log N


def w (N t₀ γ : ℝ) : ℝ := sigma0 N / (sigma0 N ^ 2 + (t₀ - γ) ^ 2)


def pairSum (N : ℕ) (t₀ : ℝ) (χ : DirichletCharacter ℂ N) : ℝ :=
  ∑ ρ ∈ Zeros N χ, ∑ ρ' ∈ Zeros N χ, w N t₀ ρ.im * w N t₀ ρ'.im


def diagSum (N : ℕ) (t₀ : ℝ) (χ : DirichletCharacter ℂ N) : ℝ :=
  ∑ ρ ∈ Zeros N χ, (w N t₀ ρ.im) ^ 2



def pairDev (N : ℕ) (t₀ : ℝ) : ℝ :=
  (2 / (Nat.totient N : ℝ)) * (∑ χ : DirichletCharacter ℂ N, pairSum Zeros N t₀ χ) - E N t₀




def RA (A : ℝ) : Prop :=
  0 ≤ A ∧ ∃ C : ℝ, 0 < C ∧
    ∀ N : ℕ, Squarefree N → Even N → 3 ≤ N →
      ∀ t₀ : ℝ, 0 ≤ t₀ → t₀ ≤ T N →
        |pairDev Zeros E N t₀| ≤ C * Real.rpow (Real.log (N : ℝ)) (-A)


def RAmax (A : ℝ) : Prop :=
  0 ≤ A ∧ ∃ C : ℝ, 0 < C ∧
    ∀ N : ℕ, Squarefree N → Even N → 3 ≤ N →
      ∀ t₀ : ℝ, 0 ≤ t₀ → t₀ ≤ T N →
        ∀ χ : DirichletCharacter ℂ N,
          |pairSum Zeros N t₀ χ - Eχ N χ t₀| ≤ C * Real.rpow (Real.log (N : ℝ)) (-A)




def B1 (A : ℝ) : Prop :=
  0 ≤ A ∧ ∃ C : ℝ, 0 < C ∧
    ∀ N : ℕ, Squarefree N → Even N → 3 ≤ N →
      B1Norm N ≤ C * Real.rpow (Real.log (N : ℝ)) (-A)

/-- 任务字面朴素 B1 口径：∃ N₀, ∀ N ≥ N₀, f N ≤ C·(log N)^{-A}。
（任务 prompt 写 T : ℝ → ℝ；本文件显式化为 f : ℕ → ℝ——N 是自然数、N₀ : ℕ，
这是等价改写（量词显式化）；ℝ 上 (Real.log N)^(-A) 即 Real.rpow（Pow ℝ ℝ 实例）。） -/
def B1Naive (f : ℕ → ℝ) (C A : ℝ) : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → f N ≤ C * (Real.log (N : ℝ)) ^ (-A)






def ra_implies_b1_statement (A A' : ℝ) : Prop :=
  RA Zeros E T A → B1 B1Norm A'



def ra_implies_b1_shifted_statement (A c : ℝ) : Prop :=
  RA Zeros E T A → B1 B1Norm (RAmap A c)

/-- c=0 时两个 statement 形态逐点相同（真证；Prop 外延相等，simp 归约）。 -/
theorem shifted_c0_eq (A : ℝ) :
    ra_implies_b1_shifted_statement Zeros E T B1Norm A 0 =
      ra_implies_b1_statement Zeros E T B1Norm A A := by
  simp [ra_implies_b1_shifted_statement, ra_implies_b1_statement, RAmap]

/-! ## 2. B1 两口径对齐（真证；任务 1 的量词校准） -/

/-- log N 正性（N ≥ 3）：1 < 3 ≤ N，log 单调。 -/
lemma log_pos_of_three_le {N : ℕ} (hN3 : 3 ≤ N) : 0 < Real.log (N : ℝ) := by
  have hN3r : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
  exact Real.log_pos (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3) hN3r)

/-- (log N)^{-A} > 0（N ≥ 3 时）。 -/
lemma rpow_log_pos {N : ℕ} (hN3 : 3 ≤ N) (A : ℝ) :
    0 < Real.rpow (Real.log (N : ℝ)) (-A) :=
  Real.rpow_pos_of_pos (log_pos_of_three_le hN3) (-A)






theorem B1Naive_imp_B1 {f : ℕ → ℝ} {C A : ℝ} (hA : 0 ≤ A) (h : B1Naive f C A) : B1 f A := by
  rcases h with ⟨N₀, hN₀⟩
  let r : ℕ → ℝ := fun N => Real.rpow (Real.log (N : ℝ)) (-A)
  let img : Finset ℝ := (Finset.range N₀).image (fun N => f N / r N)
  let M : ℝ := if h : Finset.Nonempty img then img.max' h else 0
  let C' : ℝ := max (max C 0) M + 1
  refine ⟨hA, ⟨C', ?_, ?_⟩⟩
  · have h0 : 0 ≤ max (max C 0) M :=
      le_trans (le_max_right C 0) (le_max_left (max C 0) M)
    dsimp [C']
    linarith
  · intro N _hSq _hEven hN3
    have hrpos : 0 < r N := by
      dsimp [r]
      exact rpow_log_pos hN3 A
    by_cases hNlt : N < N₀
    · have hmem : f N / r N ∈ img := by
        dsimp [img]
        exact Finset.mem_image.mpr ⟨N, Finset.mem_range.mpr hNlt, rfl⟩
      have hne : Finset.Nonempty img := ⟨f N / r N, hmem⟩
      have hle : f N / r N ≤ img.max' ⟨f N / r N, hmem⟩ :=
        Finset.le_max' img (f N / r N) hmem
      have hM : M = img.max' ⟨f N / r N, hmem⟩ := by
        dsimp [M]
        rw [dif_pos hne]
      have hleM : f N / r N ≤ M := by
        rw [hM]
        exact hle
      have hfM : f N ≤ M * r N := (div_le_iff₀ hrpos).mp hleM
      have hMC' : M ≤ C' := by
        dsimp [C']
        exact le_trans (le_max_right (max C 0) M) (le_add_of_nonneg_right (by norm_num))
      have hfC' : f N ≤ C' * r N := by
        calc
          f N ≤ M * r N := hfM
          _ ≤ C' * r N := mul_le_mul_of_nonneg_right hMC' (le_of_lt hrpos)
      simpa [r] using hfC'
    · have hN₀N : N₀ ≤ N := not_lt.mp hNlt
      have hf : f N ≤ C * r N := by
        change f N ≤ C * Real.rpow (Real.log (N : ℝ)) (-A)
        exact hN₀ N hN₀N
      have hCC' : C ≤ C' := by
        dsimp [C']
        exact le_trans (le_max_left C 0)
          (le_trans (le_max_left (max C 0) M) (le_add_of_nonneg_right (by norm_num)))
      have hfC' : f N ≤ C' * r N := by
        calc
          f N ≤ C * r N := hf
          _ ≤ C' * r N := mul_le_mul_of_nonneg_right hCC' (le_of_lt hrpos)
      simpa [r] using hfC'

/-! ## 3. RA ⇒ B1：statement 级 + 条件性桥（真证；任务 2） -/




theorem RA_imp_B1_of_bridge {A K : ℝ} (hK : 0 < K)
    (hwin : ∀ N : ℕ, Squarefree N → Even N → 3 ≤ N → 0 ≤ T N)
    (hbridge : ∀ N : ℕ, Squarefree N → Even N → 3 ≤ N → ∀ t₀ : ℝ, 0 ≤ t₀ → t₀ ≤ T N →
      B1Norm N ≤ K * |pairDev Zeros E N t₀|)
    (h : RA Zeros E T A) : B1 B1Norm A := by
  rcases h with ⟨hA, ⟨C, hCpos, hC⟩⟩
  refine ⟨hA, ⟨K * C, mul_pos hK hCpos, ?_⟩⟩
  intro N hSq hEven hN3
  exact le_trans (hbridge N hSq hEven hN3 0 (le_refl 0) (hwin N hSq hEven hN3))
    (by simpa [mul_assoc] using
      mul_le_mul_of_nonneg_left (hC N hSq hEven hN3 0 (le_refl 0) (hwin N hSq hEven hN3)) hK.le)



theorem RA_imp_B1_of_bridge_shift {A A' K : ℝ} (hAA' : A' ≤ A) (hA'0 : 0 ≤ A') (hK : 0 < K)
    (hwin : ∀ N : ℕ, Squarefree N → Even N → 3 ≤ N → 0 ≤ T N)
    (hbridge : ∀ N : ℕ, Squarefree N → Even N → 3 ≤ N → ∀ t₀ : ℝ, 0 ≤ t₀ → t₀ ≤ T N →
      B1Norm N ≤ K * |pairDev Zeros E N t₀|)
    (h : RA Zeros E T A) : B1 B1Norm A' := by
  rcases h with ⟨_hA, ⟨C, hCpos, hC⟩⟩
  refine ⟨hA'0, ⟨K * C, mul_pos hK hCpos, ?_⟩⟩
  intro N hSq hEven hN3
  have hbound : |pairDev Zeros E N 0| ≤ C * Real.rpow (Real.log (N : ℝ)) (-A) :=
    hC N hSq hEven hN3 0 (le_refl 0) (hwin N hSq hEven hN3)
  have hN3r : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
  have hlog3 : (1 : ℝ) < Real.log (3 : ℝ) := lt_trans (by norm_num) Real.log_three_gt_d9
  have hlog_le : Real.log (3 : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by norm_num : (0 : ℝ) < 3) hN3r
  have hlogN : (1 : ℝ) ≤ Real.log (N : ℝ) := hlog3.le.trans hlog_le
  have hrpow : C * Real.rpow (Real.log (N : ℝ)) (-A) ≤ C * Real.rpow (Real.log (N : ℝ)) (-A') :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hlogN (neg_le_neg hAA')) hCpos.le
  exact le_trans (hbridge N hSq hEven hN3 0 (le_refl 0) (hwin N hSq hEven hN3))
    (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left (hbound.trans hrpow) hK.le)



theorem RA_imp_B1_of_bridge_c0 {A K : ℝ} (hK : 0 < K)
    (hwin : ∀ N : ℕ, Squarefree N → Even N → 3 ≤ N → 0 ≤ T N)
    (hbridge : ∀ N : ℕ, Squarefree N → Even N → 3 ≤ N → ∀ t₀ : ℝ, 0 ≤ t₀ → t₀ ≤ T N →
      B1Norm N ≤ K * |pairDev Zeros E N t₀|)
    (h : RA Zeros E T A) : B1 B1Norm A :=
  RA_imp_B1_of_bridge (Zeros := Zeros) (E := E) (T := T) (B1Norm := B1Norm) hK hwin hbridge h



theorem RA_imp_B1_of_bridge_map {A c K : ℝ} (hc : 0 ≤ c) (hA'0 : 0 ≤ RAmap A c) (hK : 0 < K)
    (hwin : ∀ N : ℕ, Squarefree N → Even N → 3 ≤ N → 0 ≤ T N)
    (hbridge : ∀ N : ℕ, Squarefree N → Even N → 3 ≤ N → ∀ t₀ : ℝ, 0 ≤ t₀ → t₀ ≤ T N →
      B1Norm N ≤ K * |pairDev Zeros E N t₀|)
    (h : RA Zeros E T A) : B1 B1Norm (RAmap A c) := by
  have hAA' : RAmap A c ≤ A := by
    dsimp [RAmap]
    linarith
  exact RA_imp_B1_of_bridge_shift (Zeros := Zeros) (E := E) (T := T) (B1Norm := B1Norm)
    hAA' hA'0 hK hwin hbridge h





theorem RA_antitone {A A' : ℝ} (hA : 0 ≤ A) (hAA' : A ≤ A') (h : RA Zeros E T A') :
    RA Zeros E T A := by
  rcases h with ⟨_, ⟨C, hCpos, hCbound⟩⟩
  refine ⟨hA, ⟨C, hCpos, ?_⟩⟩
  intro N hSq hEven hN3 t₀ ht₀ hT
  have hbound : |pairDev Zeros E N t₀| ≤ C * Real.rpow (Real.log (N : ℝ)) (-A') :=
    hCbound N hSq hEven hN3 t₀ ht₀ hT
  have hN3r : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
  have hlog3 : (1 : ℝ) < Real.log (3 : ℝ) := lt_trans (by norm_num) Real.log_three_gt_d9
  have hlog_le : Real.log (3 : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by norm_num : (0 : ℝ) < 3) hN3r
  have hlogN : (1 : ℝ) ≤ Real.log (N : ℝ) := hlog3.le.trans hlog_le
  have hrpow : C * Real.rpow (Real.log (N : ℝ)) (-A') ≤ C * Real.rpow (Real.log (N : ℝ)) (-A) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hlogN (neg_le_neg hAA')) hCpos.le
  exact hbound.trans hrpow




theorem RAmax_imp_RA {A : ℝ}
    (hE : ∀ N t₀, (2 / (Nat.totient N : ℝ)) * (∑ χ : DirichletCharacter ℂ N, Eχ N χ t₀) = E N t₀)
    (h : RAmax Zeros Eχ T A) : RA Zeros E T A := by
  rcases h with ⟨hA, ⟨C0, hC0pos, hC0bound⟩⟩
  refine ⟨hA, ⟨2 * C0, mul_pos two_pos hC0pos, ?_⟩⟩
  intro N hSq hEven hN3 t₀ ht₀ hT
  have hχ : ∀ χ : DirichletCharacter ℂ N,
      |pairSum Zeros N t₀ χ - Eχ N χ t₀| ≤ C0 * Real.rpow (Real.log (N : ℝ)) (-A) :=
    fun χ => hC0bound N hSq hEven hN3 t₀ ht₀ hT χ
  have hcN : 0 ≤ (2 / (Nat.totient N : ℝ)) := div_nonneg (by norm_num) (Nat.cast_nonneg _)
  calc
    |pairDev Zeros E N t₀|
      = |(2 / (Nat.totient N : ℝ)) * ∑ χ : DirichletCharacter ℂ N,
            (pairSum Zeros N t₀ χ - Eχ N χ t₀)| := by
          rw [pairDev, ← hE N t₀, ← mul_sub, ← Finset.sum_sub_distrib]
    _ ≤ (2 / (Nat.totient N : ℝ)) * (∑ χ : DirichletCharacter ℂ N,
            |pairSum Zeros N t₀ χ - Eχ N χ t₀|) := by
          rw [abs_mul, abs_of_nonneg hcN]
          exact mul_le_mul_of_nonneg_left
            (Finset.abs_sum_le_sum_abs (fun χ : DirichletCharacter ℂ N =>
              pairSum Zeros N t₀ χ - Eχ N χ t₀) Finset.univ) hcN
    _ ≤ (2 / (Nat.totient N : ℝ)) * (∑ χ : DirichletCharacter ℂ N,
            C0 * Real.rpow (Real.log (N : ℝ)) (-A)) := by
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum (fun χ _ => hχ χ)) hcN
    _ = 2 * C0 * Real.rpow (Real.log (N : ℝ)) (-A) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
          have hNne : N ≠ 0 := by omega
          haveI : NeZero N := ⟨hNne⟩
          have ht_pos : 0 < Nat.totient N := Nat.totient_pos.mpr (by omega : 0 < N)
          have hφne : (Nat.totient N : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt ht_pos)
          have hcard : Fintype.card (DirichletCharacter ℂ N) = Nat.totient N := by
            have h1 : Nat.card (DirichletCharacter ℂ N) = Nat.totient N :=
              DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ N
            rwa [Nat.card_eq_fintype_card] at h1
          rw [hcard, ← mul_assoc]
          field_simp [hφne]



variable {ι : Type*} [Fintype ι]


noncomputable def meanGen (W : ι → ℝ) : ℝ := (Fintype.card ι : ℝ)⁻¹ * ∑ χ, W χ


lemma sum_sub_sq_eq_gen [Nonempty ι] (W : ι → ℝ) (μ : ℝ) :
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


lemma sum_sq_dev_eq_gen [Nonempty ι] (W : ι → ℝ) :
    ∑ χ, (W χ - meanGen W) ^ 2 = ∑ χ, W χ ^ 2 - (Fintype.card ι : ℝ) * (meanGen W) ^ 2 := by
  rw [sum_sub_sq_eq_gen W (meanGen W)]
  have hmean : ∑ χ, W χ = (Fintype.card ι : ℝ) * meanGen W := by
    unfold meanGen
    rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]
  rw [hmean]
  ring



theorem mean_sq_add_mean_sq_dev_gen [Nonempty ι] (W : ι → ℝ) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ χ, W χ ^ 2
      = (meanGen W) ^ 2 + (Fintype.card ι : ℝ)⁻¹ * ∑ χ, (W χ - meanGen W) ^ 2 := by
  rw [sum_sq_dev_eq_gen W]
  unfold meanGen
  field_simp [Nat.cast_ne_zero.mpr Fintype.card_ne_zero]
  ring



theorem main_identity_iff {X Etilde TN pairMean : ℝ} (hL1 : pairMean = X) :
    (pairMean - Etilde = TN) ↔ (Etilde = X - TN) := by
  constructor <;> intro h <;> linarith




theorem weil_main_identity_abstract {Etilde Wbar Var TN pairMean : ℝ}
    (hL1 : pairMean = Wbar ^ 2 + Var) :
    (pairMean - Etilde = TN) ↔ (Etilde = Wbar ^ 2 + Var - TN) :=
  main_identity_iff hL1


def Wchi (N : ℕ) (t₀ : ℝ) (χ : DirichletCharacter ℂ N) : ℝ :=
  ∑ ρ ∈ Zeros N χ, w N t₀ ρ.im



theorem pairSum_eq_Wchi_sq (N : ℕ) (t₀ : ℝ) (χ : DirichletCharacter ℂ N) :
    pairSum Zeros N t₀ χ = (Wchi Zeros N t₀ χ) ^ 2 := by
  unfold pairSum Wchi
  rw [pow_two, Finset.sum_mul_sum]

/-- 全特征均值（1/φ 口径）：W̄_full = (1/φ)·Σ_全χ W_χ。 -/
def meanWFull (N : ℕ) (t₀ : ℝ) : ℝ :=
  (Nat.totient N : ℝ)⁻¹ * ∑ χ : DirichletCharacter ℂ N, Wchi Zeros N t₀ χ


def pairMeanFull (N : ℕ) (t₀ : ℝ) : ℝ :=
  (2 / (Nat.totient N : ℝ)) * ∑ χ : DirichletCharacter ℂ N, pairSum Zeros N t₀ χ




theorem pairMeanFull_eq {N : ℕ} [NeZero N] (t₀ : ℝ) :
    pairMeanFull Zeros N t₀
      = 2 * (meanWFull Zeros N t₀) ^ 2
        + (2 / (Nat.totient N : ℝ)) * ∑ χ : DirichletCharacter ℂ N,
            (Wchi Zeros N t₀ χ - meanWFull Zeros N t₀) ^ 2 := by
  have hsum : ∑ χ : DirichletCharacter ℂ N, pairSum Zeros N t₀ χ
      = ∑ χ : DirichletCharacter ℂ N, (Wchi Zeros N t₀ χ) ^ 2 :=
    Finset.sum_congr rfl (fun χ _ => pairSum_eq_Wchi_sq Zeros N t₀ χ)
  letI : Nonempty (DirichletCharacter ℂ N) := ⟨1⟩
  have hL1 := mean_sq_add_mean_sq_dev_gen (ι := DirichletCharacter ℂ N)
    (W := fun χ => Wchi Zeros N t₀ χ)
  have hcard : Fintype.card (DirichletCharacter ℂ N) = Nat.totient N := by
    have h1 : Nat.card (DirichletCharacter ℂ N) = Nat.totient N :=
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ N
    rwa [Nat.card_eq_fintype_card] at h1
  have hmean : meanGen (fun χ : DirichletCharacter ℂ N => Wchi Zeros N t₀ χ)
      = meanWFull Zeros N t₀ := by
    unfold meanGen meanWFull
    rw [hcard]
  calc
    pairMeanFull Zeros N t₀
        = (2 / (Nat.totient N : ℝ)) * ∑ χ : DirichletCharacter ℂ N, (Wchi Zeros N t₀ χ) ^ 2 := by
            unfold pairMeanFull
            rw [hsum]
    _ = 2 * (((Nat.totient N : ℝ)⁻¹) * ∑ χ : DirichletCharacter ℂ N, (Wchi Zeros N t₀ χ) ^ 2) := by
            ring_nf
    _ = 2 * ((meanGen (fun χ : DirichletCharacter ℂ N => Wchi Zeros N t₀ χ)) ^ 2
          + (Nat.totient N : ℝ)⁻¹ * ∑ χ : DirichletCharacter ℂ N,
              (Wchi Zeros N t₀ χ - meanGen (fun χ : DirichletCharacter ℂ N => Wchi Zeros N t₀ χ)) ^ 2) := by
            rw [hcard] at hL1
            exact congrArg (fun x => 2 * x) hL1
    _ = 2 * (meanWFull Zeros N t₀) ^ 2
          + (2 / (Nat.totient N : ℝ)) * ∑ χ : DirichletCharacter ℂ N,
              (Wchi Zeros N t₀ χ - meanWFull Zeros N t₀) ^ 2 := by
            rw [hmean]
            ring_nf

/-- 奇特征 1-level 和：W_χ = Σ_ρ w(γ)，χ ∈ X_N⁻（{χ // χ.Odd} 口径）。 -/
def WchiOdd (N : ℕ) (t₀ : ℝ) (χ : {χ : DirichletCharacter ℂ N // χ.Odd}) : ℝ :=
  ∑ ρ ∈ Zeros N (χ : DirichletCharacter ℂ N), w N t₀ ρ.im


def pairMeanOdd (N : ℕ) (t₀ : ℝ) : ℝ :=
  (2 / (Nat.totient N : ℝ)) * ∑ χ : {χ : DirichletCharacter ℂ N // χ.Odd},
    pairSum Zeros N t₀ (χ : DirichletCharacter ℂ N)


def WbarOdd (N : ℕ) (t₀ : ℝ) : ℝ :=
  (2 / (Nat.totient N : ℝ)) * ∑ χ : {χ : DirichletCharacter ℂ N // χ.Odd}, WchiOdd Zeros N t₀ χ


def VarOdd (N : ℕ) (t₀ : ℝ) : ℝ :=
  (2 / (Nat.totient N : ℝ)) * ∑ χ : {χ : DirichletCharacter ℂ N // χ.Odd},
    (WchiOdd Zeros N t₀ χ - WbarOdd Zeros N t₀) ^ 2


def pairDevOdd (N : ℕ) (t₀ : ℝ) : ℝ := pairMeanOdd Zeros N t₀ - E N t₀





theorem pairMeanOdd_eq_Wbar_sq_add_Var {N : ℕ} [NeZero N] (t₀ : ℝ)
    (hodd : Nonempty {χ : DirichletCharacter ℂ N // χ.Odd})
    (hcard : (Fintype.card {χ : DirichletCharacter ℂ N // χ.Odd} : ℝ) = (Nat.totient N : ℝ) / 2) :
    pairMeanOdd Zeros N t₀ = (WbarOdd Zeros N t₀) ^ 2 + VarOdd Zeros N t₀ := by
  have hsum : ∑ χ : {χ : DirichletCharacter ℂ N // χ.Odd},
      pairSum Zeros N t₀ (χ : DirichletCharacter ℂ N)
      = ∑ χ : {χ : DirichletCharacter ℂ N // χ.Odd}, (WchiOdd Zeros N t₀ χ) ^ 2 := by
    apply Finset.sum_congr rfl
    intro χ _
    exact pairSum_eq_Wchi_sq Zeros N t₀ (χ : DirichletCharacter ℂ N)
  letI : Nonempty {χ : DirichletCharacter ℂ N // χ.Odd} := hodd
  have hL1 := mean_sq_add_mean_sq_dev_gen (ι := {χ : DirichletCharacter ℂ N // χ.Odd})
    (W := fun χ => WchiOdd Zeros N t₀ χ)
  have hinv : (Fintype.card {χ : DirichletCharacter ℂ N // χ.Odd} : ℝ)⁻¹
      = (2 : ℝ) / (Nat.totient N : ℝ) := by
    rw [hcard, inv_div]
  have hmean : meanGen (fun χ : {χ : DirichletCharacter ℂ N // χ.Odd} => WchiOdd Zeros N t₀ χ)
      = WbarOdd Zeros N t₀ := by
    unfold meanGen WbarOdd
    rw [hinv]
  calc
    pairMeanOdd Zeros N t₀
        = (2 / (Nat.totient N : ℝ)) * ∑ χ : {χ : DirichletCharacter ℂ N // χ.Odd},
            (WchiOdd Zeros N t₀ χ) ^ 2 := by
            unfold pairMeanOdd
            rw [hsum]
    _ = (WbarOdd Zeros N t₀) ^ 2 + VarOdd Zeros N t₀ := by
            have hL1' : (2 / (Nat.totient N : ℝ)) * ∑ χ : {χ : DirichletCharacter ℂ N // χ.Odd},
                (WchiOdd Zeros N t₀ χ) ^ 2
                = (WbarOdd Zeros N t₀) ^ 2 + (2 / (Nat.totient N : ℝ)) *
                  ∑ χ : {χ : DirichletCharacter ℂ N // χ.Odd},
                    (WchiOdd Zeros N t₀ χ - WbarOdd Zeros N t₀) ^ 2 := by
              rw [hinv] at hL1
              rw [hmean] at hL1
              exact hL1
            unfold VarOdd
            exact hL1'




theorem weil_main_identity_full {N : ℕ} [NeZero N] (t₀ : ℝ) (Tdev : ℕ → ℝ) :
    (pairDev Zeros E N t₀ = Tdev N) ↔
      (E N t₀ = 2 * (meanWFull Zeros N t₀) ^ 2
        + (2 / (Nat.totient N : ℝ)) * ∑ χ : DirichletCharacter ℂ N,
            (Wchi Zeros N t₀ χ - meanWFull Zeros N t₀) ^ 2 - Tdev N) := by
  have hL1 := pairMeanFull_eq (Zeros := Zeros) (N := N) t₀
  have hmain := main_identity_iff (X := 2 * (meanWFull Zeros N t₀) ^ 2
      + (2 / (Nat.totient N : ℝ)) * ∑ χ : DirichletCharacter ℂ N,
          (Wchi Zeros N t₀ χ - meanWFull Zeros N t₀) ^ 2)
    (Etilde := E N t₀) (TN := Tdev N) (pairMean := pairMeanFull Zeros N t₀) hL1
  exact hmain




theorem weil_main_identity_odd {N : ℕ} [NeZero N] (t₀ : ℝ) (Tdev : ℕ → ℝ)
    (hodd : Nonempty {χ : DirichletCharacter ℂ N // χ.Odd})
    (hcard : (Fintype.card {χ : DirichletCharacter ℂ N // χ.Odd} : ℝ) = (Nat.totient N : ℝ) / 2) :
    (pairDevOdd Zeros E N t₀ = Tdev N) ↔
      (E N t₀ = (WbarOdd Zeros N t₀) ^ 2 + VarOdd Zeros N t₀ - Tdev N) := by
  have hL1 := pairMeanOdd_eq_Wbar_sq_add_Var (Zeros := Zeros) t₀ hodd hcard
  have hmain := main_identity_iff (X := (WbarOdd Zeros N t₀) ^ 2 + VarOdd Zeros N t₀)
    (Etilde := E N t₀) (TN := Tdev N) (pairMean := pairMeanOdd Zeros N t₀) hL1
  exact hmain

/-! ## 6. T_N = P_N − D_N − K_N 两种展开相等（真证；任务 4）+ E3 锚点数值核 -/




theorem sub_sub_eq_sub_add (P D K : ℝ) : P - D - K = P - (D + K) := by
  ring



theorem tn_eq_sub_iff (P D K T_N : ℝ) : (T_N = P - D - K) ↔ (P = D + K + T_N) := by
  constructor <;> intro h <;> linarith





theorem tn_two_expansions_eq (P D K M T_N : ℝ) (hP : P = D - M) :
    (T_N = P - D - K) ↔ (T_N = -M - K) := by
  constructor <;> intro h <;> linarith




theorem anchor_E3_210 :
    ((22.524919995025 : ℝ) + (-12.373047816634 : ℝ) + (-1.847679899609 : ℝ))
      = 8.304192278782 := by
  norm_num

/-- E3 锚点数值核 N=2310（真证）：表中 12 位截断值与 40 位精确值的末位舍入差 1e-12，
显式记账：D+K+T − diag_P = 1e-12（舍入伪差，非恒等式失配；源同 §4 锚点表第 2 行）。 -/
theorem anchor_E3_2310_ulp :
    ((22.182038116993 : ℝ) + (-7.962808044516 : ℝ) + (-0.935758089153 : ℝ)) - 13.283471983323
      = (1 / 1000000000000 : ℝ) := by
  norm_num

/-- E3 锚点数值核 N=30030（真证）：末位舍入差 1e-12 显式记账（源同 §4 锚点表第 3 行）。 -/
theorem anchor_E3_30030_ulp :
    ((21.864422531328 : ℝ) + (-4.932299041115 : ℝ) + (0.123157735242 : ℝ)) - 17.055281225454
      = (1 / 1000000000000 : ℝ) := by
  norm_num

/-- E3 锚点数值核 N=510510（真证）：末位舍入差 1e-12 显式记账（源同 §4 锚点表第 4 行）。 -/
theorem anchor_E3_510510_ulp :
    ((21.587241689004 : ℝ) + (-2.876489229119 : ℝ) + (-0.029581184232 : ℝ)) - 18.681171275652
      = (1 / 1000000000000 : ℝ) := by
  norm_num

end GHProof.CrossMap

#print axioms GHProof.CrossMap.RAmap
#print axioms GHProof.CrossMap.RAmap_c0
#print axioms GHProof.CrossMap.RAmap_mono_A
#print axioms GHProof.CrossMap.RAmap_antitone_c
#print axioms GHProof.CrossMap.RAmap_eq_iff
#print axioms GHProof.CrossMap.A_sub_RAmap
#print axioms GHProof.CrossMap.RA
#print axioms GHProof.CrossMap.RAmax
#print axioms GHProof.CrossMap.B1
#print axioms GHProof.CrossMap.B1Naive
#print axioms GHProof.CrossMap.ra_implies_b1_statement
#print axioms GHProof.CrossMap.ra_implies_b1_shifted_statement
#print axioms GHProof.CrossMap.shifted_c0_eq
#print axioms GHProof.CrossMap.B1Naive_imp_B1
#print axioms GHProof.CrossMap.RA_imp_B1_of_bridge
#print axioms GHProof.CrossMap.RA_imp_B1_of_bridge_shift
#print axioms GHProof.CrossMap.RA_imp_B1_of_bridge_c0
#print axioms GHProof.CrossMap.RA_imp_B1_of_bridge_map
#print axioms GHProof.CrossMap.RA_antitone
#print axioms GHProof.CrossMap.RAmax_imp_RA
#print axioms GHProof.CrossMap.mean_sq_add_mean_sq_dev_gen
#print axioms GHProof.CrossMap.main_identity_iff
#print axioms GHProof.CrossMap.weil_main_identity_abstract
#print axioms GHProof.CrossMap.pairSum_eq_Wchi_sq
#print axioms GHProof.CrossMap.pairMeanFull_eq
#print axioms GHProof.CrossMap.pairMeanOdd_eq_Wbar_sq_add_Var
#print axioms GHProof.CrossMap.weil_main_identity_full
#print axioms GHProof.CrossMap.weil_main_identity_odd
#print axioms GHProof.CrossMap.sub_sub_eq_sub_add
#print axioms GHProof.CrossMap.tn_eq_sub_iff
#print axioms GHProof.CrossMap.tn_two_expansions_eq
#print axioms GHProof.CrossMap.anchor_E3_210
#print axioms GHProof.CrossMap.anchor_E3_2310_ulp
#print axioms GHProof.CrossMap.anchor_E3_30030_ulp
#print axioms GHProof.CrossMap.anchor_E3_510510_ulp
