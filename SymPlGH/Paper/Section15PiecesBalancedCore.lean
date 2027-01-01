module

public import SymPlGH.Paper.Section15PiecesPassEquiv
public import SymPlGH.Paper.Section15PiecesHomRange
public import SymPlGH.Paper.Section13CompletionActions

/-!
# Balanced evaluation on a numbered wire

Transport a matrix through the passage, extend each block from its value on
the unit by right linearity, and return to the original coordinates. When the
passage preserves the unit this gives the unique right-linear map agreeing
with the original matrix on the columns indexed by the unit.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.Evaluation.Odd.Record
open scoped Matrix

variable {Λ Y : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y]

/-- With identity cuts the projection onto module maps is block extension. -/
theorem extendBlocks_range (A : RegAlgebra Λ ℂ) (hA : A.Assoc)
    (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a, b) = if i = a then 1 else 0) :
    IsIdempotentElem (extendBlocks (Y := Y) A) ∧
      ∀ T, T ∈ LinearMap.range (extendBlocks (Y := Y) A) ↔ RightLinearBlocks A T := by
  have hid : RightLinearBlocks A (1 : Matrix (Y × Λ) (Y × Λ) ℂ) := by
    intro z
    rw [Matrix.one_mul, Matrix.mul_one]
  have he : rightHomProj (Y := Y) A 1 1 = extendBlocks A := by
    apply LinearMap.ext
    intro T
    rw [rightHomProj_apply, Matrix.one_mul, Matrix.mul_one]
  simpa only [he, Matrix.one_mul, Matrix.mul_one, and_true] using
    rightHomProj_range A hA hmu 1 1 (Matrix.one_mul _) (Matrix.one_mul _) hid hid

/-- Extend in the passed coordinates before imposing any cuts. -/
def balancedCore (A : RegAlgebra Λ ℂ) (P : RefPassage Λ Y ℂ) :
    Module.End ℂ (Matrix (Λ × Y) (Λ × Y) ℂ) :=
  (passMatrix P).symm.toLinearMap.comp ((extendBlocks A).comp (passMatrix P).toLinearMap)

theorem balancedCore_apply (A : RegAlgebra Λ ℂ) (P : RefPassage Λ Y ℂ)
    (T : Matrix (Λ × Y) (Λ × Y) ℂ) :
    balancedCore A P T = (passMatrix P).symm (extendBlocks A (passMatrix P T)) := rfl

/-- Balanced evaluation commutes with the right action transported by the passage. -/
theorem balancedCore_rightLinear (A : RegAlgebra Λ ℂ) (hA : A.Assoc)
    (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a, b) = if i = a then 1 else 0)
    (P : RefPassage Λ Y ℂ) (T : Matrix (Λ × Y) (Λ × Y) ℂ) :
    RightLin A P P (balancedCore A P T) := by
  apply (passMatrix_rightLinear A P _).mp
  rw [balancedCore_apply, LinearEquiv.apply_symm_apply]
  exact ((extendBlocks_range A hA hmu).2 _).mp ⟨passMatrix P T, rfl⟩

/-- A matrix already commuting with the right action is unchanged. -/
theorem balancedCore_fixed (A : RegAlgebra Λ ℂ) (hA : A.Assoc)
    (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a, b) = if i = a then 1 else 0)
    (P : RefPassage Λ Y ℂ) (T : Matrix (Λ × Y) (Λ × Y) ℂ) (hT : RightLin A P P T) :
    balancedCore A P T = T := by
  obtain ⟨hi, hr⟩ := extendBlocks_range (Y := Y) A hA hmu
  obtain ⟨S, hS⟩ := (hr _).mpr ((passMatrix_rightLinear A P T).mpr hT)
  apply (passMatrix P).injective
  rw [balancedCore_apply, LinearEquiv.apply_symm_apply, ← hS]
  exact congrArg (fun f : Module.End ℂ (Matrix (Y × Λ) (Y × Λ) ℂ) => f S) hi

private theorem extendBlocks_mul_unitColsRight (A : RegAlgebra Λ ℂ)
    (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a, b) = if i = a then 1 else 0)
    (T : Matrix (Y × Λ) (Y × Λ) ℂ) :
    extendBlocks A T * unitColsRight A = T * unitColsRight A := by
  ext ⟨i, a⟩ j
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, unitColsRight, Matrix.of_apply,
    mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  exact congrFun (StepsBimoduleMaps.leftMulR_mulVec_unit A hmu
    ((Matrix.of fun x y => T (i, x) (j, y)) *ᵥ A.unit)) a

/-- On input `η ⊗ y` balanced evaluation has the original value. -/
theorem balancedCore_mul_unitCols (A : RegAlgebra Λ ℂ)
    (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a, b) = if i = a then 1 else 0)
    (P : RefPassage Λ Y ℂ) (hP : P.PassUnit A) (T : Matrix (Λ × Y) (Λ × Y) ℂ) :
    balancedCore A P T * unitCols A = T * unitCols A := by
  change P.cinv * extendBlocks A (passMatrix P T) * P.c * unitCols A = _
  rw [Matrix.mul_assoc _ P.c, c_mul_unitCols A P hP, Matrix.mul_assoc,
    extendBlocks_mul_unitColsRight A hmu, passMatrix_apply, Matrix.mul_assoc _ P.cinv,
    cinv_mul_unitColsRight A P hP, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    P.cinv_c, Matrix.one_mul]

private theorem mul_unitCols_apply (A : RegAlgebra Λ ℂ) (T : Matrix (Λ × Y) (Λ × Y) ℂ)
    (row : Λ × Y) (y : Y) :
    (T * unitCols (Y := Y) A) row y = ∑ i, T row (i, y) * A.unit i := by
  simp [Matrix.mul_apply, unitCols, Fintype.sum_prod_type]

/-- Agreement on unit columns in the original coordinates. -/
theorem balancedCore_unitCols (A : RegAlgebra Λ ℂ)
    (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a, b) = if i = a then 1 else 0)
    (P : RefPassage Λ Y ℂ) (hP : P.PassUnit A) (T : Matrix (Λ × Y) (Λ × Y) ℂ)
    (row : Λ × Y) (y : Y) :
    ∑ i, balancedCore A P T row (i, y) * A.unit i = ∑ i, T row (i, y) * A.unit i := by
  rw [← mul_unitCols_apply, ← mul_unitCols_apply, balancedCore_mul_unitCols A hmu P hP]

/-- The prescribed unit columns determine the right-linear map uniquely. -/
theorem balancedCore_eq_of_unitCols (A : RegAlgebra Λ ℂ) (hA : A.Assoc)
    (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a, b) = if i = a then 1 else 0)
    (P : RefPassage Λ Y ℂ) (hP : P.PassUnit A) (T U : Matrix (Λ × Y) (Λ × Y) ℂ)
    (hU : RightLin A P P U)
    (hcols : ∀ row y, ∑ i, T row (i, y) * A.unit i = ∑ i, U row (i, y) * A.unit i) :
    balancedCore A P T = U := by
  apply rightLin_eq_of_unitCols A A.unit_mul P P hP (balancedCore_rightLinear A hA hmu P T) hU
  rw [balancedCore_mul_unitCols A hmu P hP]
  ext row y
  rw [mul_unitCols_apply, mul_unitCols_apply, hcols]

end SymPlGH.Paper.Section15Steps
