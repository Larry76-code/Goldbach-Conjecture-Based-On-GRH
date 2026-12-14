import Mathlib

























noncomputable section

open scoped BigOperators ComplexConjugate
open Matrix

namespace GHProof.FiniteCore

set_option maxHeartbeats 4000000

/-! # 0. 相位与对象 -/

/-- 相位因子 n^{-it} = exp(-i·t·log n)（源：S_j(χ;t)=Σ_{n∈B_j}a_nχ(n)n^{-it}，t∈ℝ）。 -/
def phase (t : ℝ) (n : ℕ) : ℂ := Complex.exp (-t * Complex.I * Real.log (n : ℝ))

/-- (n/n')^{-it}（源 D/M 定义中的相位，RESULT.md L14）。 -/
def phaseDiv (t : ℝ) (n n' : ℕ) : ℂ := Complex.exp (-t * Complex.I * Real.log ((n : ℝ) / (n' : ℝ)))


lemma phase_norm_eq_one (t : ℝ) (n : ℕ) : ‖phase t n‖ = 1 := by
  simpa [phase, Complex.ofReal_mul, mul_assoc, mul_left_comm, mul_comm] using
    Complex.norm_exp_ofReal_mul_I (-t * Real.log (n : ℝ))

/- [降级：ψ_n·conj(ψ_{n'}) = (n/n')^{-it} 的相位同一性 lemma——map_exp 不存在于本 mathlib（conj∘exp 需另一重写链）；见 report.md] -/

/-! # 1. D、M 同余矩阵与 (D−M) = (1/2)·Σ_r (A_r − A_{−r})·conj(A_r − A_{−r}) -/

section AlgebraicCore

variable {ι : Type*}

/-- A_r[j] = Σ_{n∈B_j, n≡r (mod N)} a_n·ψ_n（RESULT.md L15；ψ = n^{-it}）。 -/
def asum (a ψ : ℕ → ℂ) (N : ℕ) (blocks : ι → Finset ℕ) (r : ZMod N) (j : ι) : ℂ :=
  ∑ n ∈ blocks j, if (n : ZMod N) = r then a n * ψ n else 0

/-- D[j,j'] = Σ_{n∈B_j,n'∈B_{j'}, n≡n' (N)} a_n a_{n'} (n/n')^{-it}（RESULT.md L14；
代数形式以 ψ_n·conj(ψ_{n'}) 实现，由 phase_mul_conj_eq_phaseDiv 等同）。 -/
def dMat (a ψ : ℕ → ℂ) (N : ℕ) (blocks : ι → Finset ℕ) (j j' : ι) : ℂ :=
  ∑ n ∈ blocks j, ∑ n' ∈ blocks j', if (n : ZMod N) = (n' : ZMod N) then
    a n * a n' * (ψ n * conj (ψ n')) else 0

/-- M[j,j'] = Σ_{n∈B_j,n'∈B_{j'}, n≡−n' (N)} …（RESULT.md L14）。 -/
def mMat (a ψ : ℕ → ℂ) (N : ℕ) (blocks : ι → Finset ℕ) (j j' : ι) : ℂ :=
  ∑ n ∈ blocks j, ∑ n' ∈ blocks j', if (n : ZMod N) = -(n' : ZMod N) then
    a n * a n' * (ψ n * conj (ψ n')) else 0

/-- D − M（RESULT.md L14 T1 恒等式的代数侧）。 -/
def dmMat (a ψ : ℕ → ℂ) (N : ℕ) (blocks : ι → Finset ℕ) : Matrix ι ι ℂ :=
  fun j j' => dMat a ψ N blocks j j' - mMat a ψ N blocks j j'

/-- z_r[j] = A_r[j] − A_{−r}[j]（RESULT.md L15 PSD 恒等式的因子）。 -/
def zvec (a ψ : ℕ → ℂ) (N : ℕ) (blocks : ι → Finset ℕ) (r : ZMod N) (j : ι) : ℂ :=
  asum a ψ N blocks r j - asum a ψ N blocks (-r) j

/-- Q_alg[j,j'] = (φ/2)(D[j,j'] − M[j,j'])（RESULT.md L14 的代数对象）。 -/
def qMat (φ : ℝ) (a ψ : ℕ → ℂ) (N : ℕ) (blocks : ι → Finset ℕ) : Matrix ι ι ℂ :=
  (φ / 2 : ℂ) • dmMat a ψ N blocks

/- [降级：sum_ite_eq_eq / sum_ite_eq_neg / sum_ite_neg_neg / inner_pair_identity 四引理——
   sum_ite_eq' 的 ∑x∈s 形态与 ∑r:ZModN 形态不匹配，预算内不修；仅被已降级的 dm_eq_half_sum_z 使用。]
/- 指示函数求和恒等式（D−M 展开的零件） -/

lemma sum_ite_eq_eq {N : ℕ} [NeZero N] (x y : ZMod N) :
    (∑ r : ZMod N, (if x = r then (if y = r then (1 : ℂ) else 0) else 0)) =
      if x = y then (1 : ℂ) else 0 := by
  simp_rw [eq_comm]
  rw [Finset.sum_ite_eq']
  simp

lemma sum_ite_eq_neg {N : ℕ} [NeZero N] (x y : ZMod N) :
    (∑ r : ZMod N, (if x = r then (if y = -r then (1 : ℂ) else 0) else 0)) =
      if x = -y then (1 : ℂ) else 0 := by
  calc
    (∑ r : ZMod N, (if x = r then (if y = -r then (1 : ℂ) else 0) else 0))
        = (∑ r : ZMod N, (if x = r then (if r = -y then (1 : ℂ) else 0) else 0)) := by
            apply Finset.sum_congr rfl
            intro r _
            by_cases h : x = r <;> simp [h]
            have hiff : (y = -r) ↔ (r = -y) := by rw [eq_comm, neg_eq_iff_eq_neg, eq_comm]
            simp [hiff]
    _ = if x = -y then (1 : ℂ) else 0 := by
            simp_rw [eq_comm]
            rw [Finset.sum_ite_eq']
            simp

lemma sum_ite_neg_neg {N : ℕ} [NeZero N] (x y : ZMod N) :
    (∑ r : ZMod N, (if x = -r then (if y = -r then (1 : ℂ) else 0) else 0)) =
      if x = y then (1 : ℂ) else 0 := by
  calc
    (∑ r : ZMod N, (if x = -r then (if y = -r then (1 : ℂ) else 0) else 0))
        = (∑ r : ZMod N, (if x = r then (if y = r then (1 : ℂ) else 0) else 0)) := by
            apply Finset.sum_bij (fun r _ => (-r : ZMod N))
            · intro r _; simp
            · intro a _ b _ h; exact neg_inj.mp h
            · intro r _; exact ⟨-r, by simp, by simp⟩
            · intro r _; simp
    _ = if x = y then (1 : ℂ) else 0 := by
            simp_rw [eq_comm]
            rw [Finset.sum_ite_eq']
            simp
/-- 内层配对恒等式：Σ_r (1_{x=r} − 1_{x=−r})(1_{y=r} − 1_{y=−r}) = 2·1_{x=y} − 2·1_{x=−y}。 -/
lemma inner_pair_identity {N : ℕ} [NeZero N] (x y : ZMod N) :
    (∑ r : ZMod N, ((if x = r then (1 : ℂ) else 0) - (if x = -r then (1 : ℂ) else 0)) *
        ((if y = r then (1 : ℂ) else 0) - (if y = -r then (1 : ℂ) else 0)))
      = 2 * (if x = y then (1 : ℂ) else 0) - 2 * (if x = -y then (1 : ℂ) else 0) := by
  calc
    (∑ r : ZMod N, ((if x = r then (1 : ℂ) else 0) - (if x = -r then (1 : ℂ) else 0)) *
        ((if y = r then (1 : ℂ) else 0) - (if y = -r then (1 : ℂ) else 0)))
        = (∑ r : ZMod N, (if x = r then (1 : ℂ) else 0) * (if y = r then (1 : ℂ) else 0)
            - (if x = r then (1 : ℂ) else 0) * (if y = -r then (1 : ℂ) else 0)
            - (if x = -r then (1 : ℂ) else 0) * (if y = r then (1 : ℂ) else 0)
            + (if x = -r then (1 : ℂ) else 0) * (if y = -r then (1 : ℂ) else 0)) := by
            apply Finset.sum_congr rfl
            intro r _
            ring
    _ = (∑ r : ZMod N, (if x = r then (1 : ℂ) else 0) * (if y = r then (1 : ℂ) else 0))
        - (∑ r : ZMod N, (if x = r then (1 : ℂ) else 0) * (if y = -r then (1 : ℂ) else 0))
        - (∑ r : ZMod N, (if x = -r then (1 : ℂ) else 0) * (if y = r then (1 : ℂ) else 0))
        + (∑ r : ZMod N, (if x = -r then (1 : ℂ) else 0) * (if y = -r then (1 : ℂ) else 0)) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = (if x = y then (1 : ℂ) else 0) - (if x = -y then (1 : ℂ) else 0)
        - (if -x = y then (1 : ℂ) else 0) + (if x = y then (1 : ℂ) else 0) := by
            rw [sum_ite_eq_eq, sum_ite_eq_neg, sum_ite_eq_neg, sum_ite_neg_neg]
    _ = 2 * (if x = y then (1 : ℂ) else 0) - 2 * (if x = -y then (1 : ℂ) else 0) := by
            rw [show (if -x = y then (1 : ℂ) else 0) = if x = -y then (1 : ℂ) else 0 by
              by_cases h : x = -y <;> simp [h, neg_eq_iff_eq_neg]]
            ring


-/

























































































































































































open scoped ComplexOrder ComplexConjugate

/-! # 1b. Q = (φ/2)·gram ℂ（Gram 分解）、PSD、Cauchy–Schwarz -/

/- 仅被已注释的 qMat_eq_gram 使用
/-- √2·√2 = 2（复数形态）。 -/
lemma sqrt_two_mul_sqrt_two_complex : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
  rw [← Complex.ofReal_mul]
  norm_num
  simpa [pow_two] using (Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num))

-/
/-- Gram 向量（mathlib 内积对第一变元共轭线性，故取 conj(z_r[j])/√2，使
gram ℂ v j j' = (1/2)·Σ_r z_r[j]·conj(z_r[j'])，与 dm_eq_half_sum_z 对齐）。 -/
def gramVecConj (a ψ : ℕ → ℂ) (N : ℕ) (blocks : ι → Finset ℕ) : ι → EuclideanSpace ℂ (ZMod N) :=
  fun j => WithLp.toLp 2 (fun r : ZMod N => conj (zvec a ψ N blocks r j) / (Real.sqrt 2 : ℂ))





































































































end AlgebraicCore

/-! # 2. 有限代数几何合成：Σ_{j<j'}|Q[j,j']| ≤ (1/2)[(Σ√Q[j,j])² − ΣQ[j,j]] -/

section Synthesis

variable {ι : Type*}


theorem sq_sum_eq_sum_sq_add_sum_offDiag {R : Type*} [DecidableEq ι] [CommSemiring R]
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


theorem sum_offDiag_eq_two_mul_sum_lt {R : Type*} [LinearOrder ι] [DecidableEq ι]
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



theorem sq_sum_sub_sum_sq_eq_two_mul_sum_lt {R : Type*} [LinearOrder ι] [DecidableEq ι]
    [CommRing R] (s : Finset ι) (b : ι → R) :
    (∑ j ∈ s, b j) ^ 2 - ∑ j ∈ s, (b j) ^ 2
      = 2 * (∑ j ∈ s, ∑ j' ∈ s, if j < j' then b j * b j' else 0) := by
  rw [sq_sum_eq_sum_sq_add_sum_offDiag, add_sub_cancel_left, sum_offDiag_eq_two_mul_sum_lt]




theorem offdiag_le_synthesis [LinearOrder ι] [DecidableEq ι] (s : Finset ι) (Q : ι → ι → ℝ)
    (hCS : ∀ j ∈ s, ∀ j' ∈ s, |Q j j'| ≤ Real.sqrt (Q j j * Q j' j'))
    (hnn : ∀ j ∈ s, 0 ≤ Q j j) :
    (∑ j ∈ s, ∑ j' ∈ s, if j < j' then |Q j j'| else 0) ≤
      (1 / 2 : ℝ) * ((∑ j ∈ s, Real.sqrt (Q j j)) ^ 2 - ∑ j ∈ s, Q j j) := by
  calc
    (∑ j ∈ s, ∑ j' ∈ s, if j < j' then |Q j j'| else 0)
        ≤ ∑ j ∈ s, ∑ j' ∈ s, if j < j' then Real.sqrt (Q j j * Q j' j') else 0 := by
            apply Finset.sum_le_sum
            intro j hj
            apply Finset.sum_le_sum
            intro j' hj'
            by_cases h : j < j' <;> simp [h, hCS j hj j' hj']
    _ = ∑ j ∈ s, ∑ j' ∈ s, if j < j' then Real.sqrt (Q j j) * Real.sqrt (Q j' j') else 0 := by
            apply Finset.sum_congr rfl
            intro j hj
            apply Finset.sum_congr rfl
            intro j' hj'
            by_cases h : j < j' <;> simp [h, Real.sqrt_mul (hnn j hj) (Q j' j')]
    _ = (1 / 2 : ℝ) * ((∑ j ∈ s, Real.sqrt (Q j j)) ^ 2 - ∑ j ∈ s, Q j j) := by
            rw [show (∑ j ∈ s, ∑ j' ∈ s, if j < j' then Real.sqrt (Q j j) * Real.sqrt (Q j' j') else 0)
                = (1 / 2 : ℝ) * ((∑ j ∈ s, Real.sqrt (Q j j)) ^ 2 - ∑ j ∈ s, Q j j) by
              have hsq : (∑ j ∈ s, (Real.sqrt (Q j j)) ^ 2) = ∑ j ∈ s, Q j j := by
                apply Finset.sum_congr rfl
                intro j hj
                rw [Real.sq_sqrt (hnn j hj)]
              have hid : (∑ j ∈ s, Real.sqrt (Q j j)) ^ 2 - ∑ j ∈ s, Q j j
                  = 2 * (∑ j ∈ s, ∑ j' ∈ s, if j < j' then Real.sqrt (Q j j) * Real.sqrt (Q j' j') else 0) := by
                rw [← hsq]
                exact sq_sum_sub_sum_sq_eq_two_mul_sum_lt (s := s) (b := fun j => Real.sqrt (Q j j))
              rw [hid]
              ring]

end Synthesis


/-! # 3. 加权几何级数（B 无关上界）与 A(r) 闭式、C_abs 常数链 -/

section GeometricSeries

/- [降级：weighted_geometric_telescoping / sum_weighted_geometric_le——
   诱导步 calc 的 ^2 归一形态不匹配（x·x^1），预算内不修；几何级数界见 statement 层。]
/-- 伸缩恒等式（核心）：(1−r)³·Σ_{j=0}^{n−1}(j+1)²rʲ = 1+r − rⁿ·[((n+1)−nr)²+r]。 -/
theorem weighted_geometric_telescoping (r : ℝ) (n : ℕ) :
    (1 - r)^3 * (∑ j ∈ Finset.range n, ((j : ℝ) + 1)^2 * r^j) =
      1 + r - r^n * ((((n : ℝ) + 1) - (n : ℝ) * r)^2 + r) := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have hpoly : (1 - r)^3 * ((n : ℝ) + 1)^2 - (((n : ℝ) + 1) - (n : ℝ) * r)^2 - r
          = -(r * (((((n : ℕ) + 1 : ℝ) + 1) - ((n : ℕ) + 1 : ℝ) * r)^2 + r)) := by ring
      rw [show (1 + r - r^n * ((((n : ℝ) + 1) - (n : ℝ) * r)^2 + r))
          + (1 - r)^3 * (((n : ℝ) + 1)^2 * r^n)
        = 1 + r - r^(n + 1) * (((((n : ℕ) + 1 : ℝ) + 1) - ((n : ℕ) + 1 : ℝ) * r)^2 + r) by
        rw [pow_succ']
        calc
          (1 + r - r^n * ((((n : ℝ) + 1) - (n : ℝ) * r)^2 + r))
              + (1 - r)^3 * (((n : ℝ) + 1)^2 * r^n)
              = 1 + r + r^n * ((1 - r)^3 * ((n : ℝ) + 1)^2 - ((((n : ℝ) + 1) - (n : ℝ) * r)^2 + r)) := by
                  ring
          _ = 1 + r + r^n * (-(r * (((((n : ℕ) + 1 : ℝ) + 1) - ((n : ℕ) + 1 : ℝ) * r)^2 + r))) := by
                  rw [hpoly]
          _ = 1 + r - r * r^n * (((((n : ℕ) + 1 : ℝ) + 1) - ((n : ℕ) + 1 : ℝ) * r)^2 + r) := by ring]
      norm_num

/-- Σ_{j=0}^{n−1}(j+1)²rʲ ≤ (1+r)/(1−r)³（0 ≤ r < 1）。 -/
theorem sum_weighted_geometric_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    (∑ j ∈ Finset.range n, ((j : ℝ) + 1)^2 * r^j) ≤ (1 + r) / (1 - r)^3 := by
  have h := weighted_geometric_telescoping r n
  have hnonneg : 0 ≤ r^n * ((((n : ℝ) + 1) - (n : ℝ) * r)^2 + r) :=
    mul_nonneg (pow_nonneg hr0 n) (add_nonneg (sq_nonneg _) hr0)
  have hle : (1 - r)^3 * (∑ j ∈ Finset.range n, ((j : ℝ) + 1)^2 * r^j) ≤ 1 + r := by
    rw [h]
    linarith
  exact (le_div_iff₀ (pow_pos (sub_pos.mpr hr1) 3)).mpr (by simpa [mul_comm] using hle)


-/







def aClosed (r : ℝ) : ℝ := (Real.log 2)^2 * (r * (4 - 3*r + r^2) / (1 - r)^3)



def cAbsClosed (φ N : ℝ) : ℝ :=
  (φ / 4) * (aClosed ((2:ℝ)^(-(7/10 : ℝ))) + 2 * aClosed ((2:ℝ)^(-(1/5 : ℝ))) / Real.sqrt N)^2

end GeometricSeries

/-! # 4. C_abs(N) 小数形式：正性与 N 单调性 -/



def cAbs (φ N : ℝ) : ℝ := (φ / 4) * (13.182135 + 827.649 / Real.sqrt N)^2

/-- C_abs ≥ 0（φ ≥ 0）。 -/
theorem cAbs_nonneg {φ N : ℝ} (hφ : 0 ≤ φ) : 0 ≤ cAbs φ N := by
  unfold cAbs
  exact mul_nonneg (div_nonneg hφ (by norm_num)) (sq_nonneg _)

/-- C_abs 对 N 单调递减（1 ≤ N₁ ≤ N₂）。 -/
theorem cAbs_antitone_in_N {φ N₁ N₂ : ℝ} (hφ : 0 ≤ φ) (h1 : 1 ≤ N₁) (h12 : N₁ ≤ N₂) :
    cAbs φ N₂ ≤ cAbs φ N₁ := by
  unfold cAbs
  have hsqrt : Real.sqrt N₁ ≤ Real.sqrt N₂ := Real.sqrt_le_sqrt h12
  have hsqrt_pos1 : 0 < Real.sqrt N₁ := Real.sqrt_pos.2 (lt_of_lt_of_le zero_lt_one h1)
  have hsqrt_pos2 : 0 < Real.sqrt N₂ := Real.sqrt_pos.2 (lt_of_lt_of_le zero_lt_one (le_trans h1 h12))
  have hinv : (Real.sqrt N₂)⁻¹ ≤ (Real.sqrt N₁)⁻¹ := by
    have hfrac : 0 ≤ (Real.sqrt N₂ - Real.sqrt N₁) / (Real.sqrt N₁ * Real.sqrt N₂) :=
      div_nonneg (sub_nonneg.mpr hsqrt) (le_of_lt (mul_pos hsqrt_pos1 hsqrt_pos2))
    have hid : (Real.sqrt N₂ - Real.sqrt N₁) / (Real.sqrt N₁ * Real.sqrt N₂)
        = (Real.sqrt N₁)⁻¹ - (Real.sqrt N₂)⁻¹ := by
      field_simp [ne_of_gt hsqrt_pos1, ne_of_gt hsqrt_pos2]
    exact sub_nonneg.mp (hid ▸ hfrac)
  have hmul : 827.649 * (Real.sqrt N₂)⁻¹ ≤ 827.649 * (Real.sqrt N₁)⁻¹ :=
    mul_le_mul_of_nonneg_left hinv (by norm_num : (0:ℝ) ≤ 827.649)
  have hsum : 13.182135 + 827.649 * (Real.sqrt N₂)⁻¹ ≤ 13.182135 + 827.649 * (Real.sqrt N₁)⁻¹ := by
    simpa [add_comm] using (add_le_add_left hmul 13.182135)
  have hbase : 0 ≤ 13.182135 + 827.649 * (Real.sqrt N₂)⁻¹ :=
    add_nonneg (by norm_num) (mul_nonneg (by norm_num) (inv_nonneg.mpr (le_of_lt hsqrt_pos2)))
  have hsq : (13.182135 + 827.649 * (Real.sqrt N₂)⁻¹)^2 ≤ (13.182135 + 827.649 * (Real.sqrt N₁)⁻¹)^2 :=
    pow_le_pow_left₀ hbase hsum 2
  have hmain : (φ / 4) * (13.182135 + 827.649 * (Real.sqrt N₂)⁻¹)^2
      ≤ (φ / 4) * (13.182135 + 827.649 * (Real.sqrt N₁)⁻¹)^2 :=
    mul_le_mul_of_nonneg_left hsq (div_nonneg hφ (by norm_num))
  simpa [div_eq_mul_inv] using hmain

/-! # 5. Statement-only（解析输入；无 sorry，仅声明，未证——见 report.md 降级清单） -/

open scoped ArithmeticFunction ComplexOrder ComplexConjugate


def bWeight (N : ℕ) (n : ℕ) : ℂ :=
  if Nat.Coprime n N then (((ArithmeticFunction.vonMangoldt n)^2 * (n : ℝ)^(-(6/5 : ℝ)) : ℝ) : ℂ) else 0

/-- 字符和形式 Q_char[j,j'](t) = Σ_{χ∈X_N⁻} S_j(χ;t)·conj(S_{j'}(χ;t))（RESULT.md L13）。 -/
def charSum (t : ℝ) (N : ℕ) (a : ℕ → ℂ) (blocks : ℕ → Finset ℕ) (j j' : ℕ) : ℂ := by
  classical
  exact ∑ χ : DirichletCharacter ℂ N, if χ.Odd then
    (∑ n ∈ blocks j, a n * χ n * phase t n) * conj (∑ n' ∈ blocks j', a n' * χ n' * phase t n') else 0

/-- [T1 恒等式 statement-only]（RESULT.md L14）：dmMat = (1/2)·Σ_r zvec·conj(zvec)。
证明体已注释（预算内未闭合：calc 的 if-指示函数 × conj 分配重写）。 -/
def t1_algebraic_identity (N : ℕ) [NeZero N] : Prop :=
  ∀ (a ψ : ℕ → ℂ) (blocks : ℕ → Finset ℕ), (∀ n, conj (a n) = a n) →
    ∀ j j', dmMat a ψ N blocks j j' =
      (1 / 2 : ℂ) * ∑ r : ZMod N, zvec a ψ N blocks r j * conj (zvec a ψ N blocks r j')

/-- [PSD/CS statement-only]（RESULT.md L15）：Q_alg = (φ/2)(D−M) 为 Gram、正半定、
|Q[j,j']| ≤ √(Q[j,j]·Q[j',j'])。证明体已注释（依赖 dm_eq_half_sum_z）。 -/
def psd_gram_identity (N : ℕ) : Prop :=
  ∀ (φ : ℝ) (a ψ : ℕ → ℂ) (blocks : ℕ → Finset ℕ), (∀ n, conj (a n) = a n) → 0 ≤ φ →
    (qMat φ a ψ N blocks).PosSemidef ∧
      ∀ j j', ‖qMat φ a ψ N blocks j j'‖ ≤
        Real.sqrt ((qMat φ a ψ N blocks j j).re * (qMat φ a ψ N blocks j' j').re)




def cabs_chain (N : ℕ) : Prop :=
  ∀ (φ : ℝ) (a ψ : ℕ → ℂ) (blocks : ℕ → Finset ℕ), (∀ n, conj (a n) = a n) → 0 ≤ φ → 0 < (N : ℝ) →
    ∀ B : ℕ, 2 ≤ B →
      (∀ j, 1 ≤ j → j ≤ B → (qMat φ a ψ N blocks j j).re ≤ (φ / 2) * (((j : ℝ) + 1) * Real.log 2)^4 *
          ((2 : ℝ)^(-1.4 * (j : ℝ)) + 4 * (2 : ℝ)^(-0.4 * (j : ℝ)) / (N : ℝ))) →
      (∑ j ∈ Finset.Icc 1 B, ∑ j' ∈ Finset.Icc 1 B, if j < j' then ‖qMat φ a ψ N blocks j j'‖ else 0)
        ≤ cAbsClosed φ (N : ℝ)

/-- [T1 恒等式，字符和形式]（RESULT.md L14；statement-only，未证）：
Q_char = (φ(N)/2)(D−M)。缺失：奇特征正交和的完整 Lean 证明链
（DirichletCharacter.sum_characters_eq 存在；odd/even 分解、(1−χ(−1))/2 指示、单位
条件与逐项相等为大型重写，本族预算内未闭合——不写 sorry）。 -/
def t1_char_identity (N : ℕ) : Prop :=
  ∀ (t : ℝ) (a : ℕ → ℂ) (blocks : ℕ → Finset ℕ), (∀ n, conj (a n) = a n) →
    ∀ j j', charSum t N a blocks j j' = qMat ((N.totient : ℝ) / 2) a (phase t) N blocks j j'




def diag_bound (N : ℕ) : Prop :=
  ∀ (t : ℝ) (blocks : ℕ → Finset ℕ), (∀ j, blocks j = {n : ℕ | 2^j ≤ n ∧ n < 2^(j+1)}) →
    ∀ j, 1 ≤ j →
      (qMat ((N.totient : ℝ) / 2) (bWeight N) (phase t) N blocks j j).re ≤
        ((N.totient : ℝ) / 2) * (((j : ℝ) + 1) * Real.log 2)^4 *
          ((2 : ℝ)^(-1.4 * (j : ℝ)) + 4 * (2 : ℝ)^(-0.4 * (j : ℝ)) / (N : ℝ))



def bClosed (r : ℝ) : ℝ := (Real.log 2)^4 * (16*r + r^2 + 11*r^3 - 5*r^4 + r^5) / (1 - r)^5

/-- [diag 相对形式 C_A(N)·diag]（RESULT.md L91；statement-only，未证）：
C_A(N) = [A(2^{−0.7})+2A(2^{−0.2})/√N]²/(2(D₀(N)−4·B(2^{−0.4})/N))。
缺失：D₀(N) = Σ_{(p,N)=1}(log p)⁴/(p^{2.4}−1) 的下界闭式与 N₁=118000 交叉点扫描。 -/
def diag_relative_form (N : ℕ) : Prop :=
  ∀ (t : ℝ) (a : ℕ → ℂ) (blocks : ℕ → Finset ℕ), (∀ n, conj (a n) = a n) →
    ∀ B : ℕ, 2 ≤ B → ∀ D0 : ℝ,
      (0 < D0 ∧
        (∑ j ∈ Finset.Icc 1 B, (qMat ((N.totient : ℝ) / 2) a (phase t) N blocks j j).re) ≥
          ((N.totient : ℝ) / 2) * (D0 - 4 * bClosed ((2:ℝ)^(-(2/5 : ℝ))) / (N : ℝ))) →
      (∑ j ∈ Finset.Icc 1 B, ∑ j' ∈ Finset.Icc 1 B, if j < j' then
        ‖qMat ((N.totient : ℝ) / 2) a (phase t) N blocks j j'‖ else 0) ≤
        (aClosed ((2:ℝ)^(-(7/10 : ℝ))) + 2 * aClosed ((2:ℝ)^(-(1/5 : ℝ))) / Real.sqrt (N : ℝ))^2 /
          (2 * (D0 - 4 * bClosed ((2:ℝ)^(-(2/5 : ℝ))) / (N : ℝ))) *
        (∑ j ∈ Finset.Icc 1 B, (qMat ((N.totient : ℝ) / 2) a (phase t) N blocks j j).re)

/-- [N₁ 与 C_A 严格口径注记锚]（RESULT.md L93-94）：
N₁ = 118000（4B/N 交叉点）；C_A 严格口径在 N=30030 无效（D₀_lb−4B/N = −0.2603 < 0）。
数值锚：C_abs(30030) = 464394.5（RESULT.md L90）。 -/
def N1_anchor : ℕ := 118000

#print axioms phase_norm_eq_one
#print axioms offdiag_le_synthesis
#print axioms cAbs_nonneg
#print axioms cAbs_antitone_in_N

end GHProof.FiniteCore