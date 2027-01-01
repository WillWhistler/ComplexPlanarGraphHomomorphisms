module

public import SymPlGH.Problem.WeightedFieldCurrent

/-!
# Norms and covariances of a field current

Both mixed powers are Hadamard. The mass in each current is the
squared norm of its one marked field, including zeros.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped BigOperators Matrix Classical

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

/-- Each row of the original mixed kernel has the same squared
norm, fixed by the field mass and the Hadamard order. -/
theorem fieldCurrentMiddle_gram_diagonal
    (A B : Matrix I I ℂ) (f : I → ℂ) (hA : A.IsHadamard)
    (hB : B.IsHadamard) (x : I) :
    (fieldCurrentMiddle A B f * (fieldCurrentMiddle A B f)ᴴ) x x =
      (Fintype.card I : ℂ)⁻¹ * ∑ k, f k * star (f k) := by
  let q : ℂ := Fintype.card I
  have nonzero : q ≠ 0 := by
    change (Fintype.card I : ℂ) ≠ 0
    exact_mod_cast Fintype.card_ne_zero
  let D := Matrix.diagonal f
  have gram :
      fieldCurrentMiddle A B f * (fieldCurrentMiddle A B f)ᴴ =
        q⁻¹ • (A * (D * Dᴴ) * Aᴴ) := by
    change (q⁻¹ • (A * D * Bᴴ)) * (q⁻¹ • (A * D * Bᴴ))ᴴ = _
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have unscaled : (A * D * Bᴴ) * (B * (Dᴴ * Aᴴ)) =
        q • (A * (D * Dᴴ) * Aᴴ) := by
      calc
        _ = (A * D) * (Bᴴ * B) * (Dᴴ * Aᴴ) := by simp only [Matrix.mul_assoc]
        _ = _ := by
          rw [hB.conjTranspose_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
          simp only [Matrix.mul_assoc, q]
    rw [unscaled, smul_smul, show star q⁻¹ = q⁻¹ by simp [q],
      mul_assoc, inv_mul_cancel₀ nonzero, mul_one]
  rw [gram, Matrix.smul_apply, Matrix.mul_apply]
  simp only [smul_eq_mul, D, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  change A x k * (f k * star (f k)) * star (A x k) = _
  calc
    _ = (A x k * star (A x k)) * (f k * star (f k)) := by ring
    _ = _ := by rw [Unitary.mul_star_self_of_mem (hA.apply_mem x k), one_mul]

omit [Nonempty I] in
private theorem fieldCurrent_rowGram_apply
    (A B : Matrix I I ℂ) (f : I → ℂ) (hB : B.IsHadamard) (y x x' : I) :
    (fieldCurrent (starRingEnd ℂ) A B f y * (fieldCurrent (starRingEnd ℂ) A B f y)ᴴ) x x' =
      (star (A x y) * A x' y) *
        (fieldCurrentMiddle A B f * (fieldCurrentMiddle A B f)ᴴ) x x' := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, fieldCurrent_apply, star_mul, star_star]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  calc
    _ = (star (A x y) * A x' y *
        (fieldCurrentMiddle A B f x z * star (fieldCurrentMiddle A B f x' z))) *
        (B z y * star (B z y)) := by ring
    _ = _ := by rw [Unitary.mul_star_self_of_mem (hB.apply_mem z y), mul_one]

/-- One mixed reader has the field mass as its Hilbert–Schmidt
squared norm, independently of the physical control label. -/
theorem fieldCurrent_squaredNorm
    (A B : Matrix I I ℂ) (f : I → ℂ) (hA : A.IsHadamard)
    (hB : B.IsHadamard) (y : I) :
    (∑ x, ∑ z, ‖fieldCurrent (starRingEnd ℂ) A B f y x z‖ ^ 2) =
      ∑ k, ‖f k‖ ^ 2 := by
  have order : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have row (x : I) :
      (∑ z, fieldCurrent (starRingEnd ℂ) A B f y x z *
        star (fieldCurrent (starRingEnd ℂ) A B f y x z)) =
        (Fintype.card I : ℂ)⁻¹ * ∑ k, f k * star (f k) := by
    change (fieldCurrent (starRingEnd ℂ) A B f y *
      (fieldCurrent (starRingEnd ℂ) A B f y)ᴴ) x x = _
    rw [fieldCurrent_rowGram_apply A B f hB, fieldCurrentMiddle_gram_diagonal A B f hA hB,
      Unitary.star_mul_self_of_mem (hA.apply_mem x y), one_mul]
  have read := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => row x)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ order, one_mul] at read
  simp_rw [Complex.star_def, Complex.mul_conj'] at read
  exact_mod_cast read

/-- The sum of the left covariances is a scalar identity. -/
theorem fieldCurrent_sum_rowGram
    (A B : Matrix I I ℂ) (f : I → ℂ) (hA : A.IsHadamard) (hB : B.IsHadamard) :
    (∑ y, fieldCurrent (starRingEnd ℂ) A B f y * (fieldCurrent (starRingEnd ℂ) A B f y)ᴴ) =
      (∑ k, f k * star (f k)) • (1 : Matrix I I ℂ) := by
  ext x x'
  have order : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have orthogonal :
      (∑ y, star (A x y) * A x' y) = (Fintype.card I : ℂ) * (1 : Matrix I I ℂ) x' x := by
    have read := congrArg (fun M : Matrix I I ℂ => M x' x) hA.mul_conjTranspose
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
      mul_comm] using read
  simp only [Matrix.sum_apply, fieldCurrent_rowGram_apply A B f hB, ← Finset.sum_mul,
    orthogonal, Matrix.smul_apply, smul_eq_mul]
  by_cases eq : x = x'
  · subst x'
    rw [Matrix.one_apply_eq, mul_one, fieldCurrentMiddle_gram_diagonal A B f hA hB,
      ← mul_assoc, mul_inv_cancel₀ order, one_mul, mul_one]
  · simp [eq, Ne.symm eq]

/-- The sum of the right covariances has the same scalar. -/
theorem fieldCurrent_sum_columnGram
    (A B : Matrix I I ℂ) (f : I → ℂ) (hA : A.IsHadamard) (hB : B.IsHadamard) :
    (∑ y, (fieldCurrent (starRingEnd ℂ) A B f y)ᴴ * fieldCurrent (starRingEnd ℂ) A B f y) =
      (∑ k, f k * star (f k)) • (1 : Matrix I I ℂ) := by
  have read := fieldCurrent_sum_rowGram B A (fun k => star (f k)) hB hA
  simp_rw [← fieldCurrent_conjTranspose A B f, Matrix.conjTranspose_conjTranspose,
    star_star, mul_comm (star (f _))] at read
  exact read

end SymPlGH.TwoSorted
