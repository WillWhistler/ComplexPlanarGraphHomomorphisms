module

public import SymPlGH.Paper.Section15PiecesBalancedCore

/-!
# The trace of a right-linear operator on a numbered wire

After the passage each diagonal block is left multiplication by its value on the
unit. The regular trace formula on those blocks therefore computes the trace by
contracting the original operator against the unit columns.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.Evaluation.Odd.Record
open scoped Matrix

variable {Λ Y : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y]

private theorem chart_trace_extendBlocks (A : RegAlgebra Λ ℂ)
    (htr : ∀ z : Λ → ℂ, (leftMulR A z).trace = ∑ i, star (A.unit i) * z i)
    (T : Matrix (Y × Λ) (Y × Λ) ℂ) :
    (extendBlocks A T).trace = ((unitColsRight A)ᴴ * T * unitColsRight A).trace := by
  rw [Matrix.mul_assoc]
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  change (leftMulR A ((Matrix.of fun i j => T (y,i) (y,j)) *ᵥ A.unit)).trace = _
  rw [htr]
  simp [Matrix.mul_apply, unitColsRight, Fintype.sum_prod_type, Matrix.mulVec, dotProduct,
    apply_ite star, ite_mul, mul_ite]

/-- The trace after balanced extension is the contraction on the input unit columns. -/
theorem chart_trace_balancedCore (A : RegAlgebra Λ ℂ)
    (htr : ∀ z : Λ → ℂ, (leftMulR A z).trace = ∑ i, star (A.unit i) * z i)
    (P : RefPassage Λ Y ℂ) (hu : P.cinv = P.cᴴ) (hp : P.PassUnit A)
    (T : Matrix (Λ × Y) (Λ × Y) ℂ) :
    (balancedCore A P T).trace = ((unitCols A)ᴴ * T * unitCols A).trace := by
  have hleft : (unitColsRight A)ᴴ * P.c = (unitCols A)ᴴ := by
    rw [← c_mul_unitCols A P hp, Matrix.conjTranspose_mul, ← hu, Matrix.mul_assoc, P.cinv_c,
      Matrix.mul_one]
  rw [← passMatrix_trace P, balancedCore_apply, LinearEquiv.apply_symm_apply,
    chart_trace_extendBlocks A htr, passMatrix_apply, Matrix.mul_assoc _ _ (unitColsRight A),
    Matrix.mul_assoc _ P.cinv, cinv_mul_unitColsRight A P hp, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, hleft]

/-- The trace of a right-linear operator equals its trace against the unit columns. -/
theorem chart_trace_of_rightLin (A : RegAlgebra Λ ℂ) (hA : A.Assoc)
    (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a,b) = if i = a then 1 else 0)
    (htr : ∀ z : Λ → ℂ, (leftMulR A z).trace = ∑ i, star (A.unit i) * z i)
    (P : RefPassage Λ Y ℂ) (hu : P.cinv = P.cᴴ) (hp : P.PassUnit A)
    (T : Matrix (Λ × Y) (Λ × Y) ℂ) (hT : RightLin A P P T) :
    T.trace = ((unitCols A)ᴴ * T * unitCols A).trace := by
  have h := chart_trace_balancedCore A htr P hu hp T
  rwa [balancedCore_fixed A hA hmu P T hT] at h

end SymPlGH.Paper.Section15Steps
