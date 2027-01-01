module

public import SymPlGH.Problem.BlackLeaf.BlackLeafNormOperand
public import SymPlGH.Problem.Degree.DegreeTwoPhysicalVisits
public import SymPlGH.Complexity.Structured.FramedListAllBool

/-!
# Check the original numbered norm owner and seam

The guard tests the same directory lookup, word address and owner
bound as the operand writer. It also checks that every exposed
name occurs on the owner side of the physical seam.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured

variable {Kind : Type} {a w cols : ℕ} (kindBits : BitEncoding Kind)

private abbrev N := natBitEncoding
private abbrev Names := listBitEncoding N
private abbrev Scope := prodBitEncoding Names Names
private abbrev Slot := blackLeafRecordSlotBits
private abbrev Directory := listBitEncoding Slot

/-- An owner query: an addressed record state and a numbered tip. -/
abbrev BlackLeafOwnerQuery (Kind : Type) (a w cols : ℕ) :=
  BlackLeafAddressedRecordState Kind a w cols × BlackLeafNumberedTip

/-- The bit encoding of `BlackLeafOwnerQuery Kind a w cols`. -/
abbrev blackLeafOwnerQueryBits : BitEncoding (BlackLeafOwnerQuery Kind a w cols) :=
  prodBitEncoding (blackLeafAddressedRecordStateBits kindBits) blackLeafNumberedTipBits

local notation "RowBits" => finitePiBitEncoding
  (fun _ : Fin cols => ownerColumnInstructionBits kindBits a w cols)
local notation "Rows" => listBitEncoding RowBits
local notation "State" => blackLeafAddressedRecordStateBits (a := a) (w := w) (cols := cols) kindBits
local notation "InputBits" => blackLeafOwnerQueryBits (a := a) (w := w) (cols := cols) kindBits

end SymPlGH.Record
