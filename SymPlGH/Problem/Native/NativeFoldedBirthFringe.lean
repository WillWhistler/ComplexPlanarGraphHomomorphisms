module

public import SymPlGH.Problem.Native.NativeFoldedBankDecoder
public import SymPlGH.Problem.NativePacket.NativePacketTracePair

/-!
# Register the decoder on the genuine inverse-current cut

The input is the selected inverse from the bank of the original
shore. The actual cup puts the old occupied current first and
the new diagonal decoder second.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeBankShoreData

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {side opposite : Bool}
  {colour oppositeColour : I ↪ Fin l ⊕ Fin r}
  {C : NativeUniformCodeModel R side colour embed} (D : NativeBankShoreData C)
  {probe : CheckerboardEncoderControl R opposite oppositeColour embed}
  {source : PlacedCheckerboardSource R side opposite colour oppositeColour embed}
  {x : D.Label}

local notation "Atom" => Fin C.split.blockCount

end SymPlGH.TwoSorted.NativeBankShoreData

namespace SymPlGH.TwoSorted.NativeFringeEntry

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {L : NativeUniformCodeModel R false lc embed} {V : NativeUniformCodeModel R true rc embed}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  (left : NativeBankShoreData L) (right : NativeBankShoreData V)

local notation "Left" => NativeFringeEntry sources one left.control
local notation "Right" => NativeFringeEntry sources one right.control

/-- The new left decoder on the very selected occupied bank word. -/
def leftFoldedCurrent {x : left.Label} (A : left.SelectedBankPacket x (sources one)) : Left :=
  ofPlacement (packet := A.onLeft)
    ⟨by simp,left.foldedDecoder x,left.paidFoldedDecoder x,left.selectedBank_foldedDecoder_opposite x A⟩

/-- The new right decoder uses the same global source via its
mirror, leaving the original selected current cut unchanged. -/
def rightFoldedCurrent {x : right.Label}
    (A : right.SelectedBankPacket x ((sources one).mirrorSource left.control)) : Right :=
  ofPlacement (packet := A.onRight)
    ⟨by simp,right.foldedDecoder x,right.paidFoldedDecoder x,by
      have law := right.selectedBank_foldedDecoder_opposite x A
      dsimp only at law
      have mirror : checkerboardSourceCrossing ((sources one).mirrorSource left.control).matrix =
          (checkerboardSourceCrossing (sources one).matrix)ᴴ :=
        checkerboardSourceCrossing_conjTranspose (sources one).matrix
      rw [mirror] at law
      exact law⟩

/-- Use the inverse from the actual current bank of the left hub. -/
def leftFoldedBirth {x : left.Label} (T : left.InverseBankVacuum right.control x (sources one)) : Left :=
  leftFoldedCurrent left (left.selectedBankPacket right.control T.inverse (sources one))

/-- Use the inverse from the actual current bank of the right hub. -/
def rightFoldedBirth {x : right.Label}
    (T : right.InverseBankVacuum left.control x ((sources one).mirrorSource left.control)) : Right :=
  rightFoldedCurrent left right (right.selectedBankPacket left.control T.inverse ((sources one).mirrorSource left.control))

end SymPlGH.TwoSorted.NativeFringeEntry
