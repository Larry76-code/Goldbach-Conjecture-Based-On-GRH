



--

--
-- **本文件只做可编译 statement 与两个平凡结构引理；不含任何对 R(A)/B1 的证明；不代表 R(A) 成立。**

--
-- 关键事实（编译实测，非 mathlib 缺口）：
--   Fintype (DirichletCharacter ℂ N) 存在（变量 N 即可）；HasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod N)ˣ)
--   可 inferInstance；Nat.totient / Squarefree / Even / Complex.im / Real.rpow / Real.log 均可用。
--
-- 抽象层约定（statement 层；不构造真 L 函数零点）：
-- - 零点 ρ = β + iγ 抽象为 Zeros N χ : Finset ℂ（真 L 函数零点不在 mathlib，参数化）。

-- - 权重 w = Poisson 核 w(N,t₀,γ) = σ₀/(σ₀²+(t₀−γ)²)，σ₀ = 1/log N（尺度 1/logN 显式）。

-- - per-χ 期望 Eχ（Q1 版用）；窗口上界 T；B1 侧算子范数 ‖T_N‖ 抽象为 B1Norm : ℕ → ℝ。
--

--   pairDev = (2/φ(N))·Σ_{χ : DirichletCharacter ℂ N} pairSum − E（Σ 遍历全部 φ(N) 个特征，不做奇性筛选）。

--   两者相差一个由 |DirichletCharacter ℂ N| / |X_N⁻| = 2 引起的常数因子：全特征版 = 2·(全特征均值)，
--   而 X_N⁻ 版 = (奇特征均值)。该常数因子被 C(A) 吸收（R(A) 的「偏离 ≤ (logN)^{-A}」形态在两口径下同构），



import Mathlib

noncomputable section

open scoped BigOperators
open Nat Complex

set_option linter.style.haveILetI false

namespace GHProof.Statement

variable (Zeros : (N : ℕ) → DirichletCharacter ℂ N → Finset ℂ)
variable (E : ℕ → ℝ → ℝ)
variable (Eχ : (N : ℕ) → DirichletCharacter ℂ N → ℝ → ℝ)
variable (T : ℕ → ℝ)
variable (B1Norm : ℕ → ℝ)

/-- 尺度 σ₀ = 1/log N（F1 的 1/logN 尺度）。 -/
def sigma0 (N : ℝ) : ℝ := 1 / Real.log N

/-- Poisson 核权重 w(N,t₀,γ) = σ₀/(σ₀²+(t₀−γ)²)（F1/F3：光滑、指数衰减）。 -/
def w (N t₀ γ : ℝ) : ℝ := sigma0 N / (sigma0 N ^ 2 + (t₀ - γ) ^ 2)

/-- 单特征零对双和 Σ_{ρ,ρ'} w(γ)w(γ')（有序对、含自对；F2 的双和/乘积层；γ = ρ.im）。 -/
def pairSum (N : ℕ) (t₀ : ℝ) (χ : DirichletCharacter ℂ N) : ℝ :=
  ∑ ρ ∈ Zeros N χ, ∑ ρ' ∈ Zeros N χ, w N t₀ ρ.im * w N t₀ ρ'.im

/-- 单特征对角和 Σ_ρ w(γ)²（Guinand–Weil 分解的对角项）。 -/
def diagSum (N : ℕ) (t₀ : ℝ) (χ : DirichletCharacter ℂ N) : ℝ :=
  ∑ ρ ∈ Zeros N χ, (w N t₀ ρ.im) ^ 2

/-- 族平均偏离（主定义对象；全特征和口径，见头部归一化口径注）：
(2/φ(N)) Σ_χ pairSum − E。E 抽象吸收对角 + 主项 D_N + K_N（m4 §2.3 缺口② 的记账）。 -/
def pairDev (N : ℕ) (t₀ : ℝ) : ℝ :=
  (2 / (Nat.totient N : ℝ)) * (∑ χ : DirichletCharacter ℂ N, pairSum Zeros N t₀ χ) - E N t₀

/-- F2 主定义（Q2 族平均版）：R(A) = 存在 C>0，对一切（平方自由偶、≥3 的）N 与窗口中心
t₀ ∈ [0, T N] 一致地 |pairDev| ≤ C·(log N)^{-A}；A ≥ 0 单调，C(A) 自由。 -/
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

/-- B1 陈述的抽象化（抽象算子范数版）：∃ A>0, ‖T_N‖ ≤ C·(log N)^{-A}。 -/
def B1 (A : ℝ) : Prop :=
  0 ≤ A ∧ ∃ C : ℝ, 0 < C ∧
    ∀ N : ℕ, Squarefree N → Even N → 3 ≤ N →
      B1Norm N ≤ C * Real.rpow (Real.log (N : ℝ)) (-A)



def ra_implies_b1_statement (A A' : ℝ) : Prop :=
  RA Zeros E T A → B1 B1Norm A'

/-- F4 单调性：0 ≤ A ≤ A' 时 R(A') ⇒ R(A)（(log N)^{-A'} ≤ (log N)^{-A}，常数不变）。 -/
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

/-- Q1 ⟹ Q2：在记账恒等式 (2/φ(N))·Σ_χ Eχ = E 下，per-χ 一致界 Rmax(A) 蕴含族平均界 R(A)
（三角不等式 + 族平均；常数 2·C 吸收全特征和 vs 奇特征和的因子，见头部归一化口径注）。 -/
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

end GHProof.Statement

#print axioms GHProof.Statement.RA
#print axioms GHProof.Statement.RAmax
#print axioms GHProof.Statement.B1
#print axioms GHProof.Statement.ra_implies_b1_statement
#print axioms GHProof.Statement.RA_antitone
#print axioms GHProof.Statement.RAmax_imp_RA
