module

public import SymPlGH.Paper.Section15PiecesChartStepBare
public import SymPlGH.Paper.Section15PiecesChartStepGramEntry

/-!
# Passage through the right closure of the letter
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

/-- The right closure of the conjugated first cut is unchanged by the
word passage. This uses the transpose form of unitarity. -/
theorem chart_fixed_trace (P : Matrix (Y × W) (W × Y) ℂ)
    (hp : ∀ u v, (∑ a, passageBlock P a u * (passageBlock P a v)ᴴ) = if u = v then 1 else 0)
    (G : Matrix (U × Y) (U × Y) ℂ) :
    ptrR ((chartStepPass U P)ᴴ * (G ⊗ₖ (1 : Matrix W W ℂ)) * chartStepPass U P) =
       ptrR G ⊗ₖ (1 : Matrix W W ℂ) := by
  let B : Unit → Matrix Y Y ℂ := fun _ => 1
  have h (i : U) (w : W) (y : Y) (a : (U × Y) × W) :
      chartStepAct U B P a (((i,()),w),y) = chartStepPass U P a ((i,w),y) := by
    simp [chartStepAct, chartStepPass, Matrix.kroneckerMap_apply, Matrix.one_apply, B,
      passageBlock, ite_mul]
  have f (i j : U) : chartClosedGram (chartSliceArray B) G (i,()) (j,()) = ptrR G i j := by
    rw [chart_step_gram_entry]
    simp only [B, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    rfl
  ext ⟨i,u⟩ ⟨j,v⟩
  have ha := congrFun (congrFun (chart_step_bare B P hp G) ((i,()),u)) ((j,()),v)
  rw [Matrix.kroneckerMap_apply, f] at ha
  rw [Matrix.kroneckerMap_apply]
  unfold chartStepClose at ha
  simpa only [ptrR, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, h] using ha

end SymPlGH.Paper.Section15Steps

