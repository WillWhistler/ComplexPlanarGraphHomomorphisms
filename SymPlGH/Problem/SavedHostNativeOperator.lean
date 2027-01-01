module

public import SymPlGH.Problem.SavedHostNativeCoordinates

/-!
# The placed passage on the saved host carrier

The original coordinate charts identify the actual join and mate
operators with their ordinary matrix forms.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneSegment

open SymPlGH.CopyPartition

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)

/-- A marked shore reads the actual passage in the stored source packet. -/
def shoreOperator (A : NativeSourceOneSegment sources one) (side : Bool) :
    Matrix (A.val.Index × I) (I × A.val.Index) ℂ :=
  if side then A.val.packet.right.operator else A.val.packet.left.operator

end SymPlGH.TwoSorted.NativeSourceOneSegment
