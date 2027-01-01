module

public import SymPlGH.Paper.Section15StepsHostCommBase

/-! # The right action at one place on a carrier and its mate -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace SymPlGH.Paper.Section15Steps.Corner
open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker ComplexOrder
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {F : CodeFamily Bool} {k : ℕ} (sort : Fin k → Bool) {Y : Type} [Fintype Y] [DecidableEq Y]
  (P : F.Carrier Y)

private theorem adjRight_point_expansion {Z : Type} [Fintype Z] [DecidableEq Z]
    (A : F.Carrier Z) (r : Fin k) (a : F.X (sort r)) :
    adjRight F sort A (placeOne F sort r a) =
      ∑ i, rightMulM (F.frameMul sort) (slotPoint F sort r i) ⊗ₖ passageBlock (A.pass (sort r)) a i := by
  rw [adjRight, FrameChain.rightActM_slotPoint F sort A r a]
  exact Finset.sum_congr rfl fun i _ => by rw [((A.magic _).hermitian a i).eq]

variable (Pv : F.Carrier Y) (r : Fin k) (a : F.X (sort r))
  (hmate : ∀ b, passageBlock (Pv.pass (sort r)) a b = (passageBlock (P.pass (sort r)) b a)ᵀ)
include hmate

/-- Entries of the right action on a carrier and its mate at a single place. -/
theorem adjRight_tensor_mate_entry (n i : F.Tup sort) (x y u z : Y) :
    adjRight F sort (P.tensor Pv) (placeOne F sort r a) (n,x,y) (i,u,z) =
      ∑ b, passageBlock (P.pass (sort r)) b a z y *
        adjRight F sort P (placeOne F sort r b) (n,x) (i,u) := by
  simp only [adjRight_point_expansion, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    Carrier.tensor_pass, passageBlock_successiveCarrierPassage, hmate, Matrix.transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Right multiplication at one place on the two carriers, applied to the columns of a map. -/
theorem adjRight_tensor_mate (t : F.Tup sort × (Y × Y) → ℂ) (n : F.Tup sort) (x y : Y) :
    (adjRight F sort (P.tensor Pv) (placeOne F sort r a) *ᵥ t) (n,x,y) =
      ∑ b, ∑ z, passageBlock (P.pass (sort r)) b a z y *
        (adjRight F sort P (placeOne F sort r b) *ᵥ (fun s => t (s.1,s.2,z))) (n,x) := by
  let A := adjRight F sort (P.tensor Pv) (placeOne F sort r a)
  calc
    _ = ∑ s : F.Tup sort × Y, ∑ z, A (n,x,y) (s.1,s.2,z) * t (s.1,s.2,z) := by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, A]
    _ = _ := by
      simp only [A, adjRight_tensor_mate_entry sort P Pv r a hmate, Finset.sum_mul]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_comm]
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

end SymPlGH.Paper.Section15Steps.Corner
