module

public import SymPlGH.Paper.Section15CentreStandardForm

/-!
# The adjoint matrix in standard form

The snake identity pairs the cup with its transpose to give the dimension.
When the squared norm of the unit is the dimension as well, specialness
makes the difference of the two cups have squared norm zero.
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Paper.Section15
open scoped Matrix ComplexOrder

set_option autoImplicit false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-- The matrix of the adjoint of a standard special dagger Frobenius algebra
is an isometry, with arbitrary finite indexing type. -/
theorem chart_star_standard {H : Type} [Fintype H] [DecidableEq H]
    {m : Matrix H (H × H) ℂ} {η : Matrix H Unit ℂ}
    (laws : SpecialDaggerFrobeniusMatrix m η 1) (hn : (ηᴴ * η) () () = (Fintype.card H : ℂ)) :
    let A : Matrix H H ℂ := Matrix.of fun j h => (mᴴ * η) (h,j) ()
    Aᴴ * A = 1 := by
  let C := cupMat m η
  have h₁ : (Cᵀ)ᴴ * C = 1 := by
    rw [Section15.transpose_conjTranspose']
    exact cupMat_snake laws
  have h₂ : Cᴴ * Cᵀ = 1 := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one]
      using congrArg Matrix.conjTranspose h₁
  have hnorm : ((mᴴ * η)ᴴ * (mᴴ * η)) () () = (Fintype.card H : ℂ) := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc m, laws.special, Matrix.one_mul, hn]
  have ht : Matrix.trace ((Cᵀ)ᴴ * Cᵀ) = (Fintype.card H : ℂ) := by
    rw [← hnorm]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, Matrix.transpose_apply, C, cupMat, Matrix.of_apply, algCup]
  have hc : Matrix.trace (Cᴴ * C) = (Fintype.card H : ℂ) := by
    rw [← ht]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
  have hs : Cᵀ = C := by
    rw [← sub_eq_zero, ← Matrix.trace_conjTranspose_mul_self_eq_zero_iff,
      Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      h₁, h₂, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, ht, hc, Matrix.trace_one,
      sub_self]
  change (Cᵀ)ᴴ * Cᵀ = 1
  rw [hs] at h₁ ⊢
  exact h₁

end SymPlGH.Paper.Section15Steps
