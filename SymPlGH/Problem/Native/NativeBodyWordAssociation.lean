module

public import SymPlGH.Problem.Native.NativeBodyWord
public import SymPlGH.Problem.NativePacket.NativePacketInputAssociation

/-!
# Reassociate the original signed contour

The original ports and marked payments are kept when the
brackets are changed to expose an internal graft or cap.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeBodyPort

open SymPlGH.CopyPartition SymPlGH.NativeOwner
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I : Type} [Fintype I] [DecidableEq I]

local notation "Port" => NativeBodyPort R embed I

omit [DecidableEq I] in
/-- The carrier squares on consecutive blocks rebracket in
exactly the same original order as their occupied coordinates. -/
theorem inverse_associateRight (A B C : Port) (side : Bool) :
    reindexMatrixPassage (Equiv.prodAssoc A.Index B.Index C.Index).symm (((A.tensor B).tensor C).inverse side) =
      (A.tensor (B.tensor C)).inverse side := by
  ext ⟨i,a,b,c⟩ ⟨⟨x,y,z⟩,j⟩
  change ((passageBlock (A.inverse side) a x * passageBlock (B.inverse side) b y) *
    passageBlock (C.inverse side) c z) i j =
    (passageBlock (A.inverse side) a x * (passageBlock (B.inverse side) b y * passageBlock (C.inverse side) c z)) i j
  rw [Matrix.mul_assoc]

namespace Paid

end Paid
end SymPlGH.TwoSorted.NativeBodyPort
