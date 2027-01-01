module

public import SymPlGH.Problem.BlackBigon.BlackBigonOneStripFanValue
public import SymPlGH.Problem.NativePacket.NativePacketMate

/-!
# Read both paid fan operations in the original occupied chart

Decoder bends use the paid adjoint. Live marks use the signed
mate, with both physical addresses reversed and transposed back
to the original strip order. These read the same reverse block
with the scale of the operation actually placed on that arm.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativePacketPassage

open Matrix SymPlGH.CopyPartition

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {word : Fin n → Bool} {currents : Fin n → R.PortCurrent}
  {side : Bool} {colour : I ↪ Fin l ⊕ Fin r} {A : NativePacketCut R embed word currents X}
  (W : NativePacketPassage A side colour)

local notation "Pins" => (Fin n → Fin l ⊕ Fin r)

end SymPlGH.TwoSorted.NativePacketPassage
