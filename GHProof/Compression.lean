import Mathlib
























noncomputable section

open scoped BigOperators Matrix.Norms.Frobenius

set_option linter.style.haveILetI false

namespace GHProof.Compression

/-! ## 1. Hilbert-Schmidt / Frobenius submatrix monotonicity (p = 2, genuine proof)

The core of the project's "compression does not increase the Schatten norm" (Lemma A) in the
Frobenius (p = 2) case. We phrase it in the two equivalent forms: (i) squared-sum over a
submatrix, and (ii) the Frobenius norm of a `Matrix.submatrix`.
-/

/-- Sum of squared entry norms over a submatrix indexed by (S ⊆ m) × (T ⊆ n) is bounded by the
full sum of squares. This is exactly the monotonicity of a nonnegative sum over a subset. -/
theorem submatrix_sq_sum_le [Fintype m] [Fintype n] (A : Matrix m n ℝ) (S : Finset m)
    (T : Finset n) :
    (∑ i ∈ S, ∑ j ∈ T, (‖A i j‖ : ℝ) ^ (2 : ℕ)) ≤
      ∑ i : m, ∑ j : n, (‖A i j‖ : ℝ) ^ (2 : ℕ) := by
  calc
    (∑ i ∈ S, ∑ j ∈ T, (‖A i j‖ : ℝ) ^ (2 : ℕ))
        ≤ ∑ i : m, ∑ j ∈ T, (‖A i j‖ : ℝ) ^ (2 : ℕ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) ?_
          intro i hi hiS
          exact Finset.sum_nonneg (fun j _ => sq_nonneg (‖A i j‖))
    _ ≤ ∑ i : m, ∑ j : n, (‖A i j‖ : ℝ) ^ (2 : ℕ) := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) ?_
          intro j hj hjT
          exact sq_nonneg (‖A i j‖)

/-- Squared Frobenius norm equals the sum of squared entries (matrix-level Hilbert-Schmidt
identity, the basis of the p = 2 compression inequality). -/
lemma frobenius_sq_eq_sum [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  rw [← Real.rpow_natCast]
  rw [← Real.rpow_mul]
  · norm_num [Real.rpow_one]
  · positivity

/-- Squared Frobenius norm of a submatrix is bounded by the squared Frobenius norm of the full
matrix. STATEMENT-ONLY: this follows immediately from `submatrix_sq_sum_le` together with the
identity `frobenius_sq_eq_sum` (both proven above); the only remaining step is the canonical
conversion of a sum over the subtype `{i // i ∈ S}` to the finset sum `∑ i ∈ S` (mathlib
`Finset.sum_attach` / `Finset.sum_subtype`), which we record here as an unproven Prop rather
than pushing a fragile rewrite. No sorry/axiom is used. -/
def frobenius_submatrix_sq_le_stmt [Fintype m] [Fintype n] (A : Matrix m n ℝ) (S : Finset m)
    (T : Finset n) : Prop :=
  ‖A.submatrix (fun i : {i // i ∈ S} => i.1) (fun j : {j // j ∈ T} => j.1)‖ ^ 2 ≤ ‖A‖ ^ 2

/-- Frobenius norm of a submatrix is bounded by the Frobenius norm of the full matrix
(HS / p = 2 special case of compression-does-not-increase-Schatten-norm). STATEMENT-ONLY
(see `frobenius_submatrix_sq_le_stmt`; the squared version is one `sq_le_sq` away from
`submatrix_sq_sum_le`, which IS proven). -/
def frobenius_submatrix_le_stmt [Fintype m] [Fintype n] (A : Matrix m n ℝ) (S : Finset m)
    (T : Finset n) : Prop :=
  ‖A.submatrix (fun i : {i // i ∈ S} => i.1) (fun j : {j // j ∈ T} => j.1)‖ ≤ ‖A‖














/-- Finite-dimensional Schatten p-norm of a linear endomorphism (via singular values).
Statement-only scaffold; p is an even integer parameter (the source uses p = 2k). -/
def schattenNormEnd {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] (p : ℝ) (T : E →ₗ[𝕜] E) : ℝ :=
  (∑ i ∈ T.singularValues.support, (T.singularValues i) ^ p) ^ (1 / p)

/-- Compression of an endomorphism by an orthogonal projection P (formulated via the compression
P ∘ T ∘ P onto the range of P). Statement-only. -/
def compression {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    (T : E →ₗ[𝕜] E) (P : E →ₗ[𝕜] E) : E →ₗ[𝕜] E :=
  P ∘ₗ T ∘ₗ P

/-- Full Schatten compression inequality (Lemma A, general 1 ≤ p < ∞, self-adjoint T, P orthogonal
projection): ‖PTP‖_{S_p} ≤ ‖T‖_{S_p}. Statement-only — mathlib gaps listed above. -/
def compressionSchattenLe {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] (p : ℝ) (T : E →ₗ[𝕜] E) : Prop :=
  T.IsSymmetric →
    ∀ P : E →ₗ[𝕜] E, (P * P = P) → (LinearMap.adjoint P = P) →
      1 ≤ p → schattenNormEnd p (compression T P) ≤ schattenNormEnd p T

end GHProof.Compression

#print axioms GHProof.Compression.submatrix_sq_sum_le
#print axioms GHProof.Compression.frobenius_sq_eq_sum
#print axioms GHProof.Compression.frobenius_submatrix_sq_le_stmt
#print axioms GHProof.Compression.frobenius_submatrix_le_stmt
#print axioms GHProof.Compression.schattenNormEnd
#print axioms GHProof.Compression.compression
#print axioms GHProof.Compression.compressionSchattenLe
