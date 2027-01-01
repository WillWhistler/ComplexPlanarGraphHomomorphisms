module

public import SymPlGH.Paper.Section15PiecesChartStepBare
public import SymPlGH.Paper.Section15PiecesChartStepIntertwine

/-!
# Extract the transported Gram factor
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

/-- The Gram after closing the first wire in the presence of the transported tail projection. -/
theorem chart_step_factored (B : H → Matrix Y Y ℂ) (P : Matrix (Y × W) (W × Y) ℂ)
    (C : Matrix (H × W) (W × H) ℂ) (c : Matrix (Y × U) (U × Y) ℂ)
    (hn : PassReaderNatural P C B) (hP : Pᴴ * P = 1) (hC : C * Cᴴ = 1)
    (hp : ∀ u v, (∑ a, passageBlock P a u * (passageBlock P a v)ᴴ) = if u = v then 1 else 0)
    (G : Matrix (U × Y) (U × Y) ℂ) (A A' : Matrix (U × W) (U × W) ℂ)
    (J : Matrix ((U × H) × W) ((U × H) × W) ℂ)
    (hJ : J * chartStepPass U C = chartStepPass U C * (A ⊗ₖ (1 : Matrix H H ℂ)))
    (htp : (G ⊗ₖ (1 : Matrix W W ℂ)) * chartStepAfter c A' =
       (G ⊗ₖ (1 : Matrix W W ℂ)) * chartStepPass U P * (A ⊗ₖ (1 : Matrix Y Y ℂ)) * (chartStepPass U P)ᴴ) :
    chartStepClose B P ((G ⊗ₖ (1 : Matrix W W ℂ)) * chartStepAfter c A') =
      (chartClosedGram (chartSliceArray B) G ⊗ₖ (1 : Matrix W W ℂ)) * J := by
  rw [← chart_step_bare B P hp]
  apply chart_step_absorb
  rw [htp, Matrix.mul_assoc (G ⊗ₖ _) _ _, Matrix.mul_assoc (G ⊗ₖ _) _ _,
    Matrix.mul_assoc (G ⊗ₖ _) _ _, chart_step_intertwine B P C hn hP hC A J hJ, Matrix.mul_assoc]

end SymPlGH.Paper.Section15Steps

