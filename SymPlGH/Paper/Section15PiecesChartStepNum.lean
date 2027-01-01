module

public import SymPlGH.Paper.Section15PiecesChartStepDefs

/-!
# Passing a left numbering action before the first letter
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Classical
open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

open SymPlGH.Evaluation.Odd.Codes
open scoped ComplexOrder

open SymPlGH.Even.Record (PassReaderNatural)

set_option linter.unusedSectionVars false

variable {U H Y W X : Type} [Fintype U] [DecidableEq U] [Fintype H] [DecidableEq H]
  [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]

/-- The lifted passage leaves the left numbering action untouched. -/
theorem chart_step_num (P : Matrix (Y × W) (W × Y) ℂ) (L : Matrix U U ℂ) :
    chartStepPass U P * ((L ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((L ⊗ₖ (1 : Matrix Y Y ℂ)) ⊗ₖ (1 : Matrix W W ℂ)) * chartStepPass U P := by
  rw [← kron_assoc_submatrix, ← kron_assoc_submatrix, Matrix.one_kronecker_one, Matrix.one_kronecker_one,
    chartStepPass, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]

theorem chart_step_pass_unitary (U : Type) [Fintype U] [DecidableEq U]
    (P : Matrix (Y × W) (W × Y) ℂ) (h : P * Pᴴ = 1) :
    chartStepPass U P * (chartStepPass U P)ᴴ = 1 := by
  rw [chartStepPass, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul, h, Matrix.one_kronecker_one,
    Matrix.submatrix_one_equiv]

theorem chart_step_num_left (P : Matrix (Y × W) (W × Y) ℂ) (h : P * Pᴴ = 1) (L : Matrix U U ℂ)
    (G : Matrix (U × Y) (U × Y) ℂ) (hG : G * (L ⊗ₖ (1 : Matrix Y Y ℂ)) = G)
    (F : Matrix (U × W) (U × W) ℂ) (A : Matrix ((U × Y) × W) ((U × Y) × W) ℂ)
    (hF : chartStepPass U P * (F ⊗ₖ (1 : Matrix Y Y ℂ)) = A * chartStepPass U P) :
    (G ⊗ₖ (1 : Matrix W W ℂ)) * chartStepPass U P *
      (((L ⊗ₖ (1 : Matrix W W ℂ)) * F) ⊗ₖ (1 : Matrix Y Y ℂ)) * (chartStepPass U P)ᴴ =
       (G ⊗ₖ (1 : Matrix W W ℂ)) * A := by
  have hx : ((L ⊗ₖ (1 : Matrix W W ℂ)) * F) ⊗ₖ (1 : Matrix Y Y ℂ) =
      ((L ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) * (F ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [hx, ← Matrix.mul_assoc, Matrix.mul_assoc (G ⊗ₖ _), chart_step_num,
    ← Matrix.mul_assoc (G ⊗ₖ _), ← Matrix.mul_kronecker_mul, hG, Matrix.one_mul,
    Matrix.mul_assoc (G ⊗ₖ _), hF, ← Matrix.mul_assoc (G ⊗ₖ _), Matrix.mul_assoc,
    chart_step_pass_unitary _ P h, Matrix.mul_one]

end SymPlGH.Paper.Section15Steps

