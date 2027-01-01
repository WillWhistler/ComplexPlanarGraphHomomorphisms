module

public import SymPlGH.Paper.Section15PiecesChartStepCloseEntry
public import SymPlGH.Paper.Section15PiecesChartStepTraceTensor
public import SymPlGH.Paper.Section15PiecesChartStepReduce

/-!
# Close the tail and then the first wire of a string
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

/-- Closing a wire followed by a tail is the closure of the first wire
with the Gram of the tail in the remaining slots. -/
theorem chart_step_nested (B : H → Matrix Y Y ℂ) (P : Matrix (Y × W) (W × Y) ℂ)
    (C : W → Matrix X X ℂ) (T : Matrix ((U × Y) × X) ((U × Y) × X) ℂ) :
    chartClosedGram (chartSliceArray (chartStepSlices B P C))
      (T.submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) =
       (chartStepClose B P (chartClosedGram (chartSliceArray C) T)).submatrix
         (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm := by
  ext ⟨i,r⟩ ⟨j,s⟩
  rw [chart_step_gram_entry, Matrix.submatrix_apply]
  change _ = chartStepClose B P (chartClosedGram (chartSliceArray C) T) ((i,r.1),r.2) ((j,s.1),s.2)
  rw [chart_step_close_entry]
  unfold chartStepSlices
  rw [chart_step_trace_tensor (fun a => B r.1 * passageBlock P a r.2)
    (fun b => B s.1 * passageBlock P b s.2) C]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  congr 3
  ext y z
  simp only [Matrix.submatrix_apply, chart_step_gram_entry]
  rfl

end SymPlGH.Paper.Section15Steps

