module

public import SymPlGH.Paper.Section15PiecesChartStepDefs

/-!
# Scalars through the passage and closure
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

theorem chart_step_close_smul (B : H → Matrix Y Y ℂ) (P : Matrix (Y × W) (W × Y) ℂ)
    (G : Matrix ((U × Y) × W) ((U × Y) × W) ℂ) (c : ℂ) :
    chartStepClose B P (c • G) = c • chartStepClose B P G := by
  rw [chartStepClose, chartStepClose, Matrix.mul_smul, Matrix.smul_mul]
  ext i j
  simp only [ptrR, Matrix.of_apply, Matrix.smul_apply, Finset.smul_sum]

theorem chart_step_after_smul (c : Matrix (Y × U) (U × Y) ℂ)
    (K : Matrix (U × W) (U × W) ℂ) (a : ℂ) :
    chartStepAfter c (a • K) = a • chartStepAfter c K := by
  rw [chartStepAfter, chartStepAfter, Matrix.kronecker_smul, Matrix.submatrix_smul, Pi.smul_apply, Pi.smul_apply,
    Matrix.mul_smul, Matrix.smul_mul]

end SymPlGH.Paper.Section15Steps

