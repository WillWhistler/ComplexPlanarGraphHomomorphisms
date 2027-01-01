module

public import SymPlGH.Paper.Section15PiecesChartStepGramEntry

/-!
# Reindexing the closed wire of a Gram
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

/-- A change of coordinates on the closed wire preserves the Gram. -/
theorem chart_step_reindex {Z : Type} [Fintype Z] (e : Z ≃ Y) (B : H → Matrix Y Y ℂ)
    (G : Matrix (U × Y) (U × Y) ℂ) :
    chartClosedGram (chartSliceArray fun i => (B i).submatrix e e)
      (G.submatrix (Equiv.prodCongr (Equiv.refl U) e) (Equiv.prodCongr (Equiv.refl U) e)) =
      chartClosedGram (chartSliceArray B) G := by
  ext ⟨i,r⟩ ⟨j,s⟩
  rw [chart_step_gram_entry, chart_step_gram_entry]
  have he : chartStepBlock
        (G.submatrix (Equiv.prodCongr (Equiv.refl U) e) (Equiv.prodCongr (Equiv.refl U) e)) i j =
      (chartStepBlock G i j).submatrix e e := rfl
  rw [he, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  exact Equiv.sum_comp e (fun x => ((B r)ᴴ * chartStepBlock G i j * B s) x x)

end SymPlGH.Paper.Section15Steps

