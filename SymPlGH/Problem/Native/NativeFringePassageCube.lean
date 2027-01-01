module

public import SymPlGH.Problem.Native.NativeMarkedSourcePacket
public import SymPlGH.Core.CarrierPassageTensorBlocks

/-!
# Read the source cube across the replayed stem

The two base inputs and the old word retain their original
order. The cube gives the opposite passage square for moving
the first base through that word.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceCube

open SymPlGH.CopyPartition
open scoped Matrix Kronecker

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

local notation "Id" => (1 : Matrix I I ℂ)

/-- Expose the original cube as naturality of the left passage
with the right carrier as the spectator. -/
theorem leftPassage_natural {S T : Matrix (I × I) (I × I) ℂ}
    {L W : Matrix (X × I) (I × X) ℂ} (cube : NativeSourceCube S T L W) :
    successiveCarrierPassage W T * (Id ⊗ₖ L) = (L ⊗ₖ Id) * successiveCarrierPassage S W := by
  rw [matrixCarrierNaturality_iff_block]
  intro a b
  ext ⟨w,z⟩ ⟨x,y⟩
  unfold NativeSourceCube at cube
  have read :
      (∑ i : I, ∑ j : I, (∑ k : X, L (w,z) (i,k) * W (k,a) (j,y)) * S (i,j) (b,x)) =
        ∑ i : I, ∑ j : I, T (z,a) (i,j) * (∑ k : X, W (w,i) (b,k) * L (k,j) (x,y)) := by
    have entry := congrFun (congrFun cube (w,(z,a))) ((b,x),y)
    simpa only [Matrix.mul_apply,Fintype.sum_prod_type,successiveCablePassage,passageBlock,
      Matrix.kronecker_apply,Matrix.one_apply,mul_ite,mul_zero,mul_one,ite_mul,zero_mul,one_mul,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
          ite_true] using entry
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,passageBlock,successiveCarrierPassage_apply]
  calc
    _ = ∑ k : X, ∑ i : I, ∑ j : I, T (z,a) (i,j) * (W (w,i) (b,k) * L (k,j) (x,y)) := by
      apply Finset.sum_congr rfl
      intro k _
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i : I, ∑ j : I, T (z,a) (i,j) * (∑ k : X, W (w,i) (b,k) * L (k,j) (x,y)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by
      rw [← read]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

end SymPlGH.TwoSorted.NativeSourceCube
