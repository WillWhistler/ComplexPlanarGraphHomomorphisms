module

public import SymPlGH.Problem.WeightedKernelFieldAction

/-!
# Weighted four-cycle field currents

The two Hadamard powers on the opposite sides of the marked cycle
need only have the same order. The edge factors, the field insertion,
and the normalization all have exact coefficients.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Matrix BigOperators Classical

variable {I : Type*} [Fintype I]

/-- The read of a marked four-cycle with two left outputs and one
right control. The field is at the private right vertex. -/
def fieldCycleTable {K : Type*} [CommSemiring K] (A B Ainv Binv : Matrix I I K)
    (f : I → K) (y x z : I) : K :=
  (∑ k, f k * (A x k * Binv z k)) * Ainv x y * B z y

/-- The current normalized by the Hadamard order. A fixed coefficient
field can supply its exact conjugation as a ring homomorphism. -/
def fieldCurrent {K : Type*} [Field K] (conj : K →+* K)
    (A B : Matrix I I K) (f : I → K) (y : I) : Matrix I I K :=
  fun x z => (Fintype.card I : K)⁻¹ * fieldCycleTable A B (A.map conj) (B.map conj) f y x z

/-- This embedding preserves the mixed powers as well as the field. -/
theorem fieldCurrent_embed {K : Type*} [Field K] (e : K →+* ℂ)
    (conj : K →+* K) (conjugates : ∀ x, e (conj x) = star (e x))
    (A B : Matrix I I K) (f : I → K) (y x z : I) :
    e (fieldCurrent conj A B f y x z) =
      fieldCurrent (starRingEnd ℂ) (A.map e) (B.map e) (e ∘ f) y x z := by
  simp only [fieldCurrent, fieldCycleTable, map_mul, map_sum, map_inv₀,
    map_natCast, Matrix.map_apply, Function.comp_apply, conjugates, starRingEnd_apply]

variable [DecidableEq I]

/-- The normalized mixed kernel inside the four-cycle. -/
def fieldCurrentMiddle (A B : Matrix I I ℂ) (f : I → ℂ) : Matrix I I ℂ :=
  (Fintype.card I : ℂ)⁻¹ • (A * Matrix.diagonal f * Bᴴ)

/-- The weighted field current at `(y, x, z)` is `star (A x y) * fieldCurrentMiddle A B f x z * B z
    y`. -/
theorem fieldCurrent_apply (A B : Matrix I I ℂ) (f : I → ℂ) (y x z : I) :
    fieldCurrent (starRingEnd ℂ) A B f y x z =
      star (A x y) * fieldCurrentMiddle A B f x z * B z y := by
  rw [fieldCurrentMiddle, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  simp only [fieldCurrent, fieldCycleTable, Matrix.mul_diagonal, Matrix.conjTranspose_apply,
    Matrix.map_apply, starRingEnd_apply]
  simp_rw [show ∀ k, f k * (A x k * star (B z k)) = A x k * f k * star (B z k) from
    fun k => by ring]
  ring

omit [DecidableEq I] in
/-- Reflection interchanges the two mixed powers and conjugates the mark. -/
theorem fieldCurrent_conjTranspose (A B : Matrix I I ℂ) (f : I → ℂ) (y : I) :
    (fieldCurrent (starRingEnd ℂ) A B f y)ᴴ =
      fieldCurrent (starRingEnd ℂ) B A (fun k => star (f k)) y := by
  ext x z
  simp only [Matrix.conjTranspose_apply, fieldCurrent, fieldCycleTable, Matrix.map_apply,
    starRingEnd_apply, star_mul, star_inv₀, star_natCast, star_sum, star_star]
  simp_rw [show ∀ k, B x k * star (A z k) * star (f k) =
    star (f k) * (B x k * star (A z k)) from fun k => by ring]
  ring

variable [Nonempty I]

/-- Summing the left output of a reader gives its marked control entry. -/
theorem fieldCurrent_rowSum (A B : Matrix I I ℂ) (f : I → ℂ)
    (hB : B.IsHadamard) (hA : A.IsHadamard) (y x : I) :
    (∑ z, fieldCurrent (starRingEnd ℂ) A B f y x z) = f y := by
  have order : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have orthogonal (k : I) :
      (∑ z, star (B z k) * B z y) =
        (Fintype.card I : ℂ) * (if k = y then 1 else 0) := by
    have read := congrArg (fun M : Matrix I I ℂ => M k y) hB.conjTranspose_mul
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply] using read
  simp only [fieldCurrent, fieldCycleTable, Matrix.map_apply, starRingEnd_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ k, ((Fintype.card I : ℂ)⁻¹ * f k * A x k * star (A x y)) *
        (∑ z, star (B z k) * B z y) := by
          apply Finset.sum_congr rfl
          intro k _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro z _
          ring
    _ = f y := by
      simp_rw [orthogonal, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true]
      have unit := Unitary.mul_star_self_of_mem (hA.apply_mem x y)
      calc
        _ = ((Fintype.card I : ℂ)⁻¹ * (Fintype.card I : ℂ)) * f y *
            (A x y * star (A x y)) := by ring
        _ = f y := by rw [inv_mul_cancel₀ order, unit, one_mul, mul_one]

/-- For Hadamard matrices, each row of the adjoint field current sums to the conjugate of the field
    value. -/
theorem fieldCurrent_adjoint_rowSum (A B : Matrix I I ℂ) (f : I → ℂ)
    (hA : A.IsHadamard) (hB : B.IsHadamard) (y x : I) :
    (∑ z, (fieldCurrent (starRingEnd ℂ) A B f y)ᴴ x z) = star (f y) := by
  rw [fieldCurrent_conjTranspose]
  exact fieldCurrent_rowSum B A (fun k => star (f k)) hA hB y x

end SymPlGH.TwoSorted
