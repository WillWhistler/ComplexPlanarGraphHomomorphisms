module

public import SymPlGH.Paper.Section15PiecesChartStepDefs

/-!
# The Gram as a trace of individual blocks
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

variable {U H Y W X : Type} [Fintype U] [DecidableEq U] [Fintype H] [DecidableEq H]
  [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]

/-- A block of a matrix with its first indices fixed. -/
def chartStepBlock (T : Matrix (U × X) (U × X) ℂ) (i j : U) : Matrix X X ℂ :=
  T.submatrix (Prod.mk i) (Prod.mk j)

omit [Fintype W] [DecidableEq W] [DecidableEq X] in
/-- One entry of the closed Gram as a trace over the final wire. -/
theorem chart_step_gram_entry (C : W → Matrix X X ℂ) (T : Matrix (U × X) (U × X) ℂ)
    (i j : U) (a b : W) :
    chartClosedGram (chartSliceArray C) T (i,a) (j,b) =
    Matrix.trace ((C a)ᴴ * chartStepBlock T i j * C b) := by
  rw [chartClosedGram_apply]
  have he : (chartActionColumn (chartSliceArray C) (i, a))ᴴ * T *
      chartActionColumn (chartSliceArray C) (j,b) = (C a)ᴴ * chartStepBlock T i j * C b := by
    ext x y
    simp [Matrix.mul_apply, Fintype.sum_prod_type, chartActionColumn, Matrix.conjTranspose_apply,
      chartActBeside_apply, chartSliceArray, chartStepBlock, apply_ite (starRingEnd ℂ), ite_mul, mul_ite]
  rw [he]

end SymPlGH.Paper.Section15Steps

