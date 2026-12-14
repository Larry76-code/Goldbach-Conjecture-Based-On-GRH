import Mathlib





























noncomputable section

open scoped BigOperators
open Finset

namespace GHProof.Newton

set_option maxHeartbeats 4000000

/-- 幂和 p_k(l) = Σ_j l_j^k（newton_verdict.md:8）。-/
def pSum [Semiring R] {n : ℕ} (l : Fin n → R) (k : ℕ) : R :=
  ∑ i : Fin n, (l i) ^ k

/-- 初等对称函数 e_k(κ) = Σ_{|s|=k} ∏_{j∈s} κ_j。-/
def elemSym [CommSemiring R] {m : ℕ} (κ : Fin m → R) (k : ℕ) : R :=
  ∑ s ∈ (Finset.univ : Finset (Fin m)).powersetCard k, s.prod κ

/-! ## 1. 消失律（核心引理，newton_verdict.md:14 的「对 k>m', e_k(κ)≡0」）-/

lemma elemSym_eq_zero_of_card_lt [CommSemiring R] {m k : ℕ} (h : m < k) (κ : Fin m → R) :
    elemSym κ k = 0 := by
  unfold elemSym
  have hempty : (Finset.univ : Finset (Fin m)).powersetCard k = ∅ :=
    Finset.powersetCard_eq_empty.mpr (by simp [Finset.card_univ, Fintype.card_fin, h])
  rw [hempty]
  simp

/-! ## 2. e₁ = p₁ 与 m ≤ 3 的显式求值 -/

lemma elemSym_eq_pSum_one [CommSemiring R] {m : ℕ} (κ : Fin m → R) :
    elemSym κ 1 = pSum κ 1 := by
  unfold elemSym pSum
  rw [Finset.powersetCard_one, Finset.map_eq_image]
  rw [Finset.sum_image]
  · simp
  · exact Finset.singleton_injective.injOn

lemma univ_powersetCard_one_fin1 :
    (Finset.univ : Finset (Fin 1)).powersetCard 1 = {Finset.univ} := by
  ext t
  simp only [Finset.mem_powersetCard, Finset.mem_singleton, Finset.mem_univ, true_and]
  constructor
  · intro h
    exact Finset.eq_univ_of_card t (by rw [Fintype.card_fin]; exact h.2)
  · intro h
    rw [h]
    simp [Finset.card_univ, Fintype.card_fin]

lemma univ_powersetCard_two_fin2 :
    (Finset.univ : Finset (Fin 2)).powersetCard 2 = {Finset.univ} := by
  ext t
  simp only [Finset.mem_powersetCard, Finset.mem_singleton, Finset.mem_univ, true_and]
  constructor
  · intro h
    exact Finset.eq_univ_of_card t (by rw [Fintype.card_fin]; exact h.2)
  · intro h
    rw [h]
    simp [Finset.card_univ, Fintype.card_fin]

lemma univ_powersetCard_three_fin3 :
    (Finset.univ : Finset (Fin 3)).powersetCard 3 = {Finset.univ} := by
  ext t
  simp only [Finset.mem_powersetCard, Finset.mem_singleton, Finset.mem_univ, true_and]
  constructor
  · intro h
    exact Finset.eq_univ_of_card t (by rw [Fintype.card_fin]; exact h.2)
  · intro h
    rw [h]
    simp [Finset.card_univ, Fintype.card_fin]

-- 降级 statement-only（report.md §④）：Fin 3 枚举的 case 分支需经典 DecidableEq 化简 + 无序对归一，
-- 工程量超本族预算；主定理与 m=2 闭式不依赖它。
def univ_powersetCard_two_fin3Stmt : Prop :=
  (Finset.univ : Finset (Fin 3)).powersetCard 2 =
    {({0, 1} : Finset (Fin 3)), ({0, 2} : Finset (Fin 3)), ({1, 2} : Finset (Fin 3))}

lemma elemSym_two_of_fin2 [CommSemiring R] (κ : Fin 2 → R) :
    elemSym κ 2 = κ 0 * κ 1 := by
  unfold elemSym
  rw [univ_powersetCard_two_fin2]
  simp only [Finset.sum_singleton]
  rw [Fin.prod_univ_two]

-- 降级 statement-only（report.md §④）：依赖 univ_powersetCard_two_fin3Stmt 的显式展开。
def elemSym_two_of_fin3Stmt : Prop :=
  ∀ (R : Type) [CommSemiring R] (κ : Fin 3 → R),
    elemSym κ 2 = κ 0 * κ 1 + κ 0 * κ 2 + κ 1 * κ 2

lemma elemSym_three_of_fin3 [CommSemiring R] (κ : Fin 3 → R) :
    elemSym κ 3 = κ 0 * κ 1 * κ 2 := by
  unfold elemSym
  rw [univ_powersetCard_three_fin3]
  simp only [Finset.sum_singleton]
  rw [Fin.prod_univ_three]

/-! ## 3. Newton–Girard 小 m 闭式（newton_verdict.md:14 的 q_1/q_2/q_3 强制约束）-/

lemma newtonGirard_p2_two [CommRing R] (κ : Fin 2 → R) :
    pSum κ 2 = pSum κ 1 ^ 2 - 2 * elemSym κ 2 := by
  unfold pSum
  repeat rw [Fin.sum_univ_two]
  rw [elemSym_two_of_fin2]
  ring

-- 降级 statement-only（report.md §④）：依赖 elemSym_two_of_fin3Stmt。
def newtonGirard_p2_threeStmt : Prop :=
  ∀ (R : Type) [CommRing R] (κ : Fin 3 → R), pSum κ 2 = pSum κ 1 ^ 2 - 2 * elemSym κ 2

-- 降级 statement-only（report.md §④）：依赖 elemSym_two_of_fin3Stmt。
def newtonGirard_p3_threeStmt : Prop :=
  ∀ (R : Type) [CommRing R] (κ : Fin 3 → R),
    pSum κ 3 = pSum κ 1 ^ 3 - 3 * pSum κ 1 * elemSym κ 2 + 3 * elemSym κ 3

/-- 打包条件下的 Newton 反演强制约束（newton_verdict.md:14：q_2 = p_1² − 2p_2）。-/
lemma newtonInversion_forced_q2 {n : ℕ} (l : Fin n → ℝ) {κ : Fin 2 → ℂ}
    (h1 : elemSym κ 1 = Complex.ofReal (pSum l 1))
    (h2 : elemSym κ 2 = Complex.ofReal (pSum l 2)) :
    pSum κ 2 = Complex.ofReal (pSum l 1) ^ 2 - 2 * Complex.ofReal (pSum l 2) := by
  rw [newtonGirard_p2_two, ← elemSym_eq_pSum_one κ, h1, h2]

/-- 降级 statement-only（report.md §④）：打包条件下的 q_3 强制约束
（newton_verdict.md:14：q_3 = p_1³ − 3p_1p_2 + 3p_3）；依赖 newtonGirard_p3_threeStmt。m=2 版已真证（newtonInversion_forced_q2）。-/
def newtonInversion_forced_q3Stmt : Prop :=
  ∀ {n : ℕ} (l : Fin n → ℝ) {κ : Fin 3 → ℂ},
    elemSym κ 1 = Complex.ofReal (pSum l 1) → elemSym κ 2 = Complex.ofReal (pSum l 2) →
    elemSym κ 3 = Complex.ofReal (pSum l 3) →
    pSum κ 3 = Complex.ofReal (pSum l 1) ^ 3 - 3 * Complex.ofReal (pSum l 1) *
      Complex.ofReal (pSum l 2) + 3 * Complex.ofReal (pSum l 3)

/-! ## 4. 幂和正性（l ≥ 0 时 p_k ≥ l_max^k > 0）-/

lemma pSum_nonneg {n : ℕ} (l : Fin n → ℝ) (hl : ∀ i, 0 ≤ l i) (k : ℕ) :
    0 ≤ pSum l k := by
  unfold pSum
  exact Finset.sum_nonneg (fun i _ => pow_nonneg (hl i) k)

lemma pSum_pos {n : ℕ} (l : Fin n → ℝ) (hl : ∀ i, 0 ≤ l i) {i : Fin n} (hi : 0 < l i)
    (k : ℕ) : 0 < pSum l k := by
  unfold pSum
  exact Finset.sum_pos' (fun j _ => pow_nonneg (hl j) k) ⟨i, Finset.mem_univ i, pow_pos hi k⟩

/-! ## 5. 主定理：D2(a) 打包的充要条件（newton_verdict.md:13）-/

/-- ⟹ 方向：l 不全为 0（l_max > 0）时，任何有限 κ 列表都不能使 e_k(κ) = p_k(l) 对全 k ≥ 1 成立。-/
theorem d2_newton_forward {n m : ℕ} (l : Fin n → ℝ) (hl : ∀ i, 0 ≤ l i)
    (κ : Fin m → ℂ) (hpack : ∀ k : ℕ, 1 ≤ k → elemSym κ k = Complex.ofReal (pSum l k)) :
    ∀ i : Fin n, l i = 0 := by
  by_contra hnot
  push_neg at hnot
  rcases hnot with ⟨i, hi⟩
  have hpos : 0 < l i := (lt_or_eq_of_le (hl i)).resolve_right (Ne.symm hi)
  have hzeroElem : elemSym κ (m + 1) = 0 := elemSym_eq_zero_of_card_lt (Nat.lt_succ_self m) κ
  have hof : Complex.ofReal (pSum l (m + 1)) = 0 := by
    rw [← hpack (m + 1) (by omega), hzeroElem]
  have hsumZero : pSum l (m + 1) = 0 := Complex.ofReal_eq_zero.mp hof
  have hsumPos : 0 < pSum l (m + 1) := pSum_pos l hl hpos (m + 1)
  exact (ne_of_gt hsumPos) hsumZero

/-- ⟸ 方向：l ≡ 0 时取空表 κ≡∅（m = 0），e_k(∅) = 0 = p_k 对全 k ≥ 1 成立。-/
theorem d2_newton_backward {n : ℕ} (l : Fin n → ℝ) (hz : ∀ i, l i = 0) :
    ∃ m : ℕ, ∃ κ : Fin m → ℂ, ∀ k : ℕ, 1 ≤ k → elemSym κ k = Complex.ofReal (pSum l k) := by
  refine ⟨0, fun x => Fin.elim0 x, ?_⟩
  intro k hk
  have hsumZero : pSum l k = 0 := by
    unfold pSum
    have hpow : ∀ i : Fin n, (l i) ^ k = 0 := by
      intro i
      rw [hz i, zero_pow]
      omega
    simp [hpow]
  have hrz : Complex.ofReal (pSum l k) = 0 := Complex.ofReal_eq_zero.mpr hsumZero
  rw [elemSym_eq_zero_of_card_lt (Nat.succ_le_iff.mp hk) _]
  exact hrz.symm

/-- 主定理（m ≥ 0 口径）：打包存在 ⟺ l ≡ 0。-/
theorem d2_newton_iff {n : ℕ} (l : Fin n → ℝ) (hl : ∀ i, 0 ≤ l i) :
    (∃ m : ℕ, ∃ κ : Fin m → ℂ, ∀ k : ℕ, 1 ≤ k → elemSym κ k = Complex.ofReal (pSum l k))
      ↔ ∀ i : Fin n, l i = 0 := by
  constructor
  · rintro ⟨m, κ, hpack⟩
    exact d2_newton_forward l hl κ hpack
  · intro hz
    exact d2_newton_backward l hz

/-- P(a) 口径（m' ≥ 1，METHOD_CARDS.md:27）：打包存在 ⟺ l ≡ 0。-/
theorem d2_newton_iff_m_pos {n : ℕ} (l : Fin n → ℝ) (hl : ∀ i, 0 ≤ l i) :
    (∃ m : ℕ, 0 < m ∧ ∃ κ : Fin m → ℂ, ∀ k : ℕ, 1 ≤ k →
      elemSym κ k = Complex.ofReal (pSum l k))
      ↔ ∀ i : Fin n, l i = 0 := by
  constructor
  · rintro ⟨m, hm, κ, hpack⟩
    exact d2_newton_forward l hl κ hpack
  · intro hz
    refine ⟨1, by norm_num, fun _ => (0 : ℂ), ?_⟩
    intro k hk
    have hsumZero : pSum l k = 0 := by
      unfold pSum
      have hpow : ∀ i : Fin n, (l i) ^ k = 0 := by
        intro i
        rw [hz i, zero_pow]
        omega
      simp [hpow]
    have hrz : Complex.ofReal (pSum l k) = 0 := Complex.ofReal_eq_zero.mpr hsumZero
    by_cases hk1 : k = 1
    · subst k
      have hk1e : elemSym (fun _ : Fin 1 => (0 : ℂ)) 1 = (0 : ℂ) := by
        unfold elemSym
        rw [univ_powersetCard_one_fin1]
        simp only [Finset.sum_singleton]
        rw [Fin.prod_univ_one]
      rw [hk1e]
      exact hrz.symm
    · have hlt : 1 < k := (lt_or_eq_of_le hk).resolve_right (Ne.symm hk1)
      rw [elemSym_eq_zero_of_card_lt hlt _]
      exact hrz.symm


theorem d2_newton_noPackaging {n : ℕ} (l : Fin n → ℝ) (hl : ∀ i, 0 ≤ l i)
    (hpos : ∃ i : Fin n, 0 < l i) :
    ¬ ∃ m : ℕ, ∃ κ : Fin m → ℂ, ∀ k : ℕ, 1 ≤ k → elemSym κ k = Complex.ofReal (pSum l k) := by
  rintro ⟨m, κ, hpack⟩
  have hz : ∀ i : Fin n, l i = 0 := d2_newton_forward l hl κ hpack
  rcases hpos with ⟨i, hi⟩
  exact (ne_of_gt hi) (hz i)

/-! ## 6. λ = (1,2) 反例族数值锚点（newton_verdict.md:16：系数 [z^0..z^6]=[1,3,5,9,17,33,65]）-/

/-- 原文反例族 λ_j = j（newton_verdict.md:30）：λ = (1,2)。-/
def lambda12 : Fin 2 → ℝ := fun i => (i.1 : ℝ) + 1

example : pSum lambda12 1 = 3 := by
  rw [pSum, Fin.sum_univ_two]
  norm_num [lambda12]

example : pSum lambda12 2 = 5 := by
  rw [pSum, Fin.sum_univ_two]
  norm_num [lambda12]

example : pSum lambda12 3 = 9 := by
  rw [pSum, Fin.sum_univ_two]
  norm_num [lambda12]

example : pSum lambda12 4 = 17 := by
  rw [pSum, Fin.sum_univ_two]
  norm_num [lambda12]

example : pSum lambda12 5 = 33 := by
  rw [pSum, Fin.sum_univ_two]
  norm_num [lambda12]

example : pSum lambda12 6 = 65 := by
  rw [pSum, Fin.sum_univ_two]
  norm_num [lambda12]

/-- λ = (1,2) 无打包解（主定理实例化）。-/
example : ¬ ∃ m : ℕ, ∃ κ : Fin m → ℂ, ∀ k : ℕ, 1 ≤ k →
    elemSym κ k = Complex.ofReal (pSum lambda12 k) := by
  intro h
  have hz : ∀ i : Fin 2, lambda12 i = 0 :=
    (d2_newton_iff lambda12 (by intro i; fin_cases i <;> norm_num [lambda12])).mp h
  have hbad : lambda12 0 = 0 := hz 0
  norm_num [lambda12] at hbad

/-! ## 7. mathlib 通用 Newton 恒等式具体化（轨道 3：定义等价 + 一般恒等式）
mathlib: MvPolynomial.esymm = ∑ t ∈ powersetCard n univ, ∏ X i；
MvPolynomial.psum = ∑ X i ^ n（RingTheory/MvPolynomial/Symmetric/Defs.lean:201/350）；
MvPolynomial.mul_esymm_eq_sum / psum_eq_mul_esymm_sub_sum
（RingTheory/MvPolynomial/Symmetric/NewtonIdentities.lean:221/245）。-/

/-- mathlib esymm 在 κ 处求值 = 本文件 elemSym（轨道 3 定义等价）。-/
lemma aeval_esymm_eq_elemSym {m k : ℕ} (κ : Fin m → ℂ) :
    MvPolynomial.aeval κ (MvPolynomial.esymm (Fin m) ℂ k) = elemSym κ k := by
  rw [MvPolynomial.esymm, elemSym]
  rw [MvPolynomial.aeval_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [MvPolynomial.aeval_prod]
  apply Finset.prod_congr rfl
  intro i hi
  rw [MvPolynomial.aeval_X]

/-- mathlib psum 在 κ 处求值 = 本文件 pSum（轨道 3 定义等价）。-/
lemma aeval_psum_eq_pSum {m k : ℕ} (κ : Fin m → ℂ) :
    MvPolynomial.aeval κ (MvPolynomial.psum (Fin m) ℂ k) = pSum κ k := by
  rw [MvPolynomial.psum, pSum]
  rw [MvPolynomial.aeval_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_pow, MvPolynomial.aeval_X]

/-- 通用 Newton 恒等式（mathlib mul_esymm_eq_sum 具体化；任意 m、任意 k）。-/
theorem newtonIdentity_general {m k : ℕ} (κ : Fin m → ℂ) :
    (k : ℂ) * elemSym κ k =
      (-1 : ℂ) ^ (k + 1) *
        ∑ a ∈ (Finset.HasAntidiagonal.antidiagonal k).filter (fun a => a.1 < k),
          (-1 : ℂ) ^ a.1 * elemSym κ a.1 * pSum κ a.2 := by
  have h := MvPolynomial.mul_esymm_eq_sum (σ := Fin m) (R := ℂ) k
  have h' := congrArg (MvPolynomial.aeval κ) h
  simpa [aeval_esymm_eq_elemSym, aeval_psum_eq_pSum, map_mul, map_sum, map_pow,
    map_natCast, map_neg, map_add, map_one, MvPolynomial.aeval_X] using h'

/-- 通用 Newton 反演（mathlib psum_eq_mul_esymm_sub_sum 具体化；由低阶 e 决定 p_k）。-/
theorem newtonInversion_general {m k : ℕ} (κ : Fin m → ℂ) (hk : 0 < k) :
    pSum κ k = (-1 : ℂ) ^ (k + 1) * (k : ℂ) * elemSym κ k -
      ∑ a ∈ (Finset.HasAntidiagonal.antidiagonal k).filter (fun a => a.1 ∈ Set.Ioo 0 k),
        (-1 : ℂ) ^ a.1 * elemSym κ a.1 * pSum κ a.2 := by
  have h := MvPolynomial.psum_eq_mul_esymm_sub_sum (σ := Fin m) (R := ℂ) k hk
  have h' := congrArg (MvPolynomial.aeval κ) h
  simpa [aeval_esymm_eq_elemSym, aeval_psum_eq_pSum, map_mul, map_sum, map_pow,
    map_natCast, map_neg, map_add, map_sub, map_one, MvPolynomial.aeval_X] using h'

/-! ## 8. statement-only（未证，逐条见 report.md §4 降级声明）-/

/-- 经典 Newton 不等式族（statement-only，未证；newton_verdict.md:20 标「经典引用，项目内待核」）。
S_k = e_k/C(m,k)，实 κ 时 S_k² ≥ S_{k-1}·S_{k+1}（1 ≤ k ≤ m-1）。-/
def newtonInequalityStmt : Prop :=
  ∀ {m k : ℕ} (κ : Fin m → ℝ), 0 < k → k < m →
    (elemSym κ k / (Nat.choose m k : ℝ)) ^ 2 ≥
      (elemSym κ (k - 1) / (Nat.choose m (k - 1) : ℝ)) *
        (elemSym κ (k + 1) / (Nat.choose m (k + 1) : ℝ))

/-! ## 9. axioms 审计（只允许 propext / Classical.choice / Quot.sound）-/

#print axioms elemSym_eq_zero_of_card_lt
#print axioms elemSym_eq_pSum_one
#print axioms univ_powersetCard_one_fin1
#print axioms univ_powersetCard_two_fin2
#print axioms univ_powersetCard_three_fin3
#print axioms elemSym_two_of_fin2
#print axioms elemSym_three_of_fin3
#print axioms newtonGirard_p2_two
#print axioms newtonInversion_forced_q2
#print axioms pSum_nonneg
#print axioms pSum_pos
#print axioms d2_newton_forward
#print axioms d2_newton_backward
#print axioms d2_newton_iff
#print axioms d2_newton_iff_m_pos
#print axioms d2_newton_noPackaging
#print axioms aeval_esymm_eq_elemSym
#print axioms aeval_psum_eq_pSum
#print axioms newtonIdentity_general
#print axioms newtonInversion_general

end GHProof.Newton
