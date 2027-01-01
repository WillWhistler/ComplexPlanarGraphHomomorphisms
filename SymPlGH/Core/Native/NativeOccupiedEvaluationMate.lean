module

public import SymPlGH.Core.Native.NativeOccupiedPairingMatrix
public import SymPlGH.Core.Matrix.MatrixCablePassage

/-!
# The evaluation square from two actual mate passages
-/

@[expose] public section

noncomputable section

namespace SymPlGH.NativeOwner

open Matrix OrderedCoordinateMatrix CopyPartition
open scoped Matrix Kronecker

variable {A M H : Type} [Fintype A] [Fintype M] [Fintype H] [DecidableEq A] [DecidableEq H]

/-- A block of the inverse passage reads the host coordinates in
the original order of an outgoing and an incoming host index. -/
def returningBlock (back : Matrix (A × H) (H × A) ℂ) (output input : A) : Matrix H H ℂ :=
  fun y z => back (output,y) (z,input)

omit [Fintype M] in
private theorem blocks_cancel (pass : Matrix (H × A) (A × H) ℂ) (back : Matrix (A × H) (H × A) ℂ)
    (cancels : back * pass = 1) (a b : A) :
    (∑ k : A, returningBlock back a k * passageBlock pass k b) =
      if a = b then (1 : Matrix H H ℂ) else 0 := by
  ext y z
  have read := congrArg (fun mat : Matrix (A × H) (A × H) ℂ => mat (a,y) (b,z)) cancels
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_comm] at read
  change (∑ k : A, ∑ h : H, back (a,y) (h,k) * pass (h,k) (b,z)) = _ at read
  rw [Matrix.sum_apply]
  change (∑ k : A, (returningBlock back a k * passageBlock pass k b) y z) = _
  simp only [Matrix.mul_apply]
  refine read.trans ?_
  by_cases same : a = b
  · simp [same,Matrix.one_apply]
  · simp [same]

omit [Fintype H] in
private theorem unitBlock :
    passageBlock (ofEquiv (Equiv.prodComm Unit H)) () () = (1 : Matrix H H ℂ) := by
  ext y z
  simp [passageBlock,ofEquiv_apply,Matrix.one_apply]

/-- If the original two placed passages are mates for the occupied
trace pairing, sewing the trace interchanges either host passage
with the same trace on the other side. -/
theorem pairingRow_natural_of_mates
    (S : Matrix M A ℂ) (passA : Matrix (H × A) (A × H) ℂ)
    (backA : Matrix (A × H) (H × A) ℂ) (passM : Matrix (H × M) (M × H) ℂ)
    (cancels : backA * passA = 1)
    (mate : ∀ m a, (∑ n : M, S n a • passageBlock passM n m) =
      ∑ b : A, S m b • returningBlock backA b a) :
    MatrixPassNatural (successiveCablePassage passM passA) (ofEquiv (Equiv.prodComm Unit H))
      (pairingRow S) := by
  rw [matrixPassNatural_iff_block]
  rintro ⟨⟩ ⟨m,a⟩
  rw [Fintype.sum_unique]
  change S m a • passageBlock (ofEquiv (Equiv.prodComm Unit H)) () () =
    ∑ u : M × A, S u.1 u.2 • (passageBlock passM u.1 m * passageBlock passA u.2 a)
  rw [unitBlock]
  symm
  calc
    _ = ∑ k : A, (∑ n : M, S n k • passageBlock passM n m) * passageBlock passA k a := by
      simp only [Fintype.sum_prod_type,Matrix.sum_mul,Matrix.smul_mul]
      exact Finset.sum_comm
    _ = ∑ b : A, S m b • (∑ k : A, returningBlock backA b k * passageBlock passA k a) := by
      simp only [mate,Matrix.sum_mul,Matrix.smul_mul,Finset.smul_sum]
      exact Finset.sum_comm
    _ = _ := by
      simp only [blocks_cancel passA backA cancels,smul_ite,smul_zero,Finset.sum_ite_eq',
        Finset.mem_univ,ite_true]

end SymPlGH.NativeOwner
