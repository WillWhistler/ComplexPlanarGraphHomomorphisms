module

public import SymPlGH.Paper.Section15PiecesChartStepGramEntry

/-!
# The doubled wire closure in blocks of the remaining coordinates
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

/-- The blocks of the first action determine the closure in the remaining coordinates. -/
theorem chart_step_close_entry (B : H → Matrix Y Y ℂ) (P : Matrix (Y × W) (W × Y) ℂ)
    (M : Matrix ((U × Y) × W) ((U × Y) × W) ℂ)
    (i j : U) (r s : H × W) :
    chartStepClose B P M ((i,r.1),r.2) ((j,s.1),s.2) =
      ∑ a, ∑ b, Matrix.trace ((B r.1 * passageBlock P a r.2)ᴴ *
        M.submatrix (fun y => ((i,y),a)) (fun y => ((j,y),b)) * (B s.1 * passageBlock P b s.2)) := by
  let A := fun t : H × W => fun a => B t.1 * passageBlock P a t.2
  let D := fun a b => M.submatrix (fun y => ((i,y),a)) (fun y => ((j,y),b))
  have hcol (v w : Y) : ((chartStepAct U B P)ᴴ * M * chartStepAct U B P)
        (((i,r.1),r.2),v) (((j,s.1),s.2),w) = ∑ a, ∑ b, ((A r a)ᴴ * D a b * A s b) v w := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, chartStepAct, Matrix.of_apply, Fintype.sum_prod_type,
      apply_ite (star : ℂ → ℂ), star_zero, ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [Finset.sum_mul, A, D, Matrix.submatrix_apply]
    simp only [Finset.sum_comm (s := (Finset.univ : Finset Y)) (t := (Finset.univ : Finset W))]
    rw [Finset.sum_comm]
    rfl
  unfold chartStepClose ptrR
  simp only [Matrix.of_apply, hcol, Matrix.trace, Matrix.diag_apply, A, D]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end SymPlGH.Paper.Section15Steps

