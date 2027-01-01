module

public import SymPlGH.Paper.Section15PiecesChartStepDefs

/-!
# Naturality for a passage preceded by the numbering

Reindex the output of the successive passage to make the two factors
explicit. Cancelling the unitary numbering passage gives the equation
for an operator placed behind the first wire.
-/

@[expose] public section
noncomputable section

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false

variable {U Y W : Type} [Fintype U] [DecidableEq U] [Fintype Y] [Fintype W] [DecidableEq W]

/-- Split the successive passage just after the tail has passed the first wire. -/
theorem chart_fixed_pass (c : Matrix (Y × U) (U × Y) ℂ) (P : Matrix (Y × W) (W × Y) ℂ) :
    (c ⊗ₖ (1 : Matrix W W ℂ)) * chartStepPass U P =
      (successiveCablePassage c P).submatrix (Equiv.prodAssoc _ _ _) id := by
  ext ⟨⟨y,i⟩,u⟩ ⟨⟨j,v⟩,z⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, chartStepPass, successiveCablePassage, passageBlock,
    Matrix.one_apply, ite_mul, mul_ite, Finset.sum_ite_irrel]

variable [DecidableEq Y]

/-- Naturality for the successive passage is the fixed point equation in the first splitting. -/
theorem chart_fixed_iff (c : Matrix (Y × U) (U × Y) ℂ) (hc : cᴴ * c = 1) (hc' : c * cᴴ = 1)
    (P : Matrix (Y × W) (W × Y) ℂ) (A : Matrix (U × W) (U × W) ℂ) :
    MatrixPassNatural (successiveCablePassage c P) (successiveCablePassage c P) A ↔
      chartStepPass U P * (A ⊗ₖ (1 : Matrix Y Y ℂ)) = chartStepAfter c A * chartStepPass U P := by
  let e := Equiv.prodAssoc Y U W
  let C := c ⊗ₖ (1 : Matrix W W ℂ)
  let D := cᴴ ⊗ₖ (1 : Matrix W W ℂ)
  have hDC : D * C = 1 := by
    unfold D C
    rw [← Matrix.mul_kronecker_mul, hc, Matrix.one_mul, Matrix.one_kronecker_one]
  have hCD : C * D = 1 := by
    unfold C D
    rw [← Matrix.mul_kronecker_mul, hc', Matrix.one_mul, Matrix.one_kronecker_one]
  have he : Function.Injective (fun M : Matrix (Y × (U × W)) ((U × W) × Y) ℂ => M.submatrix e id) :=
    Matrix.submatrix_injective e.surjective Function.surjective_id
  rw [MatrixPassNatural, ← he.eq_iff]
  rw [Matrix.submatrix_mul _ _ e id id Function.bijective_id, Matrix.submatrix_id_id,
    ← Matrix.submatrix_mul_equiv ((1 : Matrix Y Y ℂ) ⊗ₖ A) _ e e id, ← chart_fixed_pass]
  let E := ((1 : Matrix Y Y ℂ) ⊗ₖ A).submatrix e e
  let B := A ⊗ₖ (1 : Matrix Y Y ℂ)
  let L := chartStepPass U P
  change C * L * B = E * (C * L) ↔ L * B = D * E * C * L
  constructor
  · intro h
    simpa only [← Matrix.mul_assoc, hDC, Matrix.one_mul] using congrArg (D * ·) h
  · intro h
    simpa only [← Matrix.mul_assoc, hCD, Matrix.one_mul] using congrArg (C * ·) h

end SymPlGH.Paper.Section15Steps
