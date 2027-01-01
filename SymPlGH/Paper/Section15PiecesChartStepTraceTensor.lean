module

public import SymPlGH.Paper.Section15PiecesChartStepGramEntry

/-!
# Trace of a sum of tensor products, evaluated one wire at a time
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

/-- The closure over the final two wires can be evaluated one wire at a time. -/
theorem chart_step_trace_tensor (A B : W → Matrix Y Y ℂ)
    (C : W → Matrix X X ℂ) (T : Matrix (Y × X) (Y × X) ℂ) :
    Matrix.trace ((∑ a, A a ⊗ₖ C a)ᴴ * T * (∑ b, B b ⊗ₖ C b)) =
      ∑ a, ∑ b, Matrix.trace ((A a)ᴴ *
        (chartClosedGram (chartSliceArray C) T).submatrix (fun y => (y,a)) (fun y => (y,b)) * B b) := by
  rw [Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  let V := (chartClosedGram (chartSliceArray C) T).submatrix (fun y => (y,a)) (fun y => (y,b))
  let U := fun i j => (C a)ᴴ * chartStepBlock T i j * C b
  have hV (i j : Y) : V i j = Matrix.trace (U i j) := chart_step_gram_entry C T i j a b
  change _ = Matrix.trace ((A a)ᴴ * V * B b)
  rw [Matrix.trace, Fintype.sum_prod_type, Matrix.trace]
  refine Finset.sum_congr rfl fun y _ => ?_
  let R := ((A a ⊗ₖ C a)ᴴ * T * (B b ⊗ₖ C b))
  have hf : chartStepBlock R y y =
      ∑ j : Y, ∑ i : Y, ((A a)ᴴ y i * B b j y) • U i j := by
    ext p q
    simp only [chartStepBlock, R, U, Matrix.submatrix_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, star_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun z _ => by ring
  change Matrix.trace (chartStepBlock R y y) = ((A a)ᴴ * V * B b) y y
  rw [hf, Matrix.trace_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.trace_sum, Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [Matrix.trace_smul, hV]; simp only [smul_eq_mul]; ring

end SymPlGH.Paper.Section15Steps

