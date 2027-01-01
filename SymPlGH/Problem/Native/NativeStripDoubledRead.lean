module

public import SymPlGH.Problem.NativeSource.NativeSourceOneFieldPassage
public import SymPlGH.Problem.Placed.PlacedReaderRecordFamily

@[expose] public section

attribute [local simp] Function.swap

/-!
# A doubled original strip on its occupied chart

The reverse passage and its genuine reflection give a single
marked tensor. Linear coordinate reading on the original cut
recovers the outer product of the normalized host block.
-/

noncomputable section

namespace SymPlGH.TwoSorted.NativePacketPassage

open Matrix SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Record
open scoped Matrix BigOperators

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {side : Bool} {colour : I ↪ Fin l ⊕ Fin r} {word : Fin n → Bool} {charge : Fin n → R.PortCurrent}
  {A : NativePacketCut R embed word charge X} (W : NativePacketPassage A side colour)
  (control : CheckerboardEncoderControl R side colour embed)

local notation "K" => P.field.K
local notation "C" => (Fin l ⊕ Fin r)
local notation "Pins" => (Fin n → C)
local notation "In" => (n+1)
local notation "Out" => (1+n)

end SymPlGH.TwoSorted.NativePacketPassage
