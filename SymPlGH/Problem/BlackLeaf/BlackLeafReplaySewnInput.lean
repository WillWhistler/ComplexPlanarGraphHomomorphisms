module

public import SymPlGH.Problem.BlackLeaf.BlackLeafFrozenSewnOwner
public import SymPlGH.Problem.Folded.FoldedLiveWindowPrepare

/-!
# Read the sewn operand on the entering owner tape
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured

variable {Kind : Type} {a w cols : ℕ} (kindBits : BitEncoding Kind)

/-- The owner tape of the replay. -/
abbrev BlackLeafReplayOwnerTape (Kind : Type) (a w cols : ℕ) :=
  NumberedFoldedReplayOwners × List (Fin cols → OwnerCornerInstruction Kind a w cols)

/-- The bit encoding of `List (Fin cols → OwnerCornerInstruction Kind a w cols)`. -/
abbrev blackLeafReplayRawTapeBits : BitEncoding (List (Fin cols → OwnerCornerInstruction Kind a w cols)) :=
  listBitEncoding (finitePiBitEncoding (fun _ : Fin cols => ownerCornerInstructionBits kindBits a w cols))

/-- The bit encoding of `BlackLeafReplayOwnerTape Kind a w cols`. -/
abbrev blackLeafReplayOwnerTapeBits : BitEncoding (BlackLeafReplayOwnerTape Kind a w cols) :=
  prodBitEncoding numberedFoldedReplayOwnersBits (blackLeafReplayRawTapeBits kindBits)

/-- The sewn context of the replay. -/
abbrev BlackLeafReplaySewnContext (Kind : Type) (a w cols : ℕ) :=
  BlackLeafCommonOwnerScopeInput Kind a w cols ×
    (BlackLeafFringeOwnerDirectory × (BlackLeafRecordSlot × BlackLeafRecordSlot))

abbrev N_blackLeafReplaySewnInput := natBitEncoding
abbrev BlackLeafReplaySewnInput.Names := listBitEncoding N_blackLeafReplaySewnInput
open BlackLeafReplaySewnInput
/-- Helper `Labels` of this file. -/
abbrev blackLeafReplaySewnInputLabels := listBitEncoding labelOccurrenceBits
/-- Helper `AtSeam` of this file. -/
abbrev blackLeafReplaySewnInputAtSeam := prodBitEncoding (prodBitEncoding blackLeafReplaySewnInputLabels blackLeafReplaySewnInputLabels) Names
abbrev BlackLeafReplaySewnInput.Slot := blackLeafRecordSlotBits
/-- Helper `Slots` of this file. -/
abbrev blackLeafReplaySewnInputSlots := listBitEncoding Slot
abbrev BlackLeafReplaySewnInput.Placed := prodBitEncoding (listBitEncoding (optionBitEncoding Slot)) (prodBitEncoding Slot Slot)
abbrev BlackLeafReplaySewnInput.Frozen := blackLeafFrozenStackInputBits
local notation "Raw" => blackLeafReplayRawTapeBits (a := a) (w := w) (cols := cols) kindBits
local notation "Columns" => prodBitEncoding Raw (ownerColumnBits cols)
local notation "Remaining" => prodBitEncoding Columns blackLeafReplaySewnInputSlots
local notation "Scope" => prodBitEncoding blackLeafReplaySewnInputAtSeam Remaining

/-- The bit encoding of `BlackLeafReplaySewnContext Kind a w cols`, as pairs of `Scope` and
    `Placed`. -/
abbrev blackLeafReplaySewnContextBits : BitEncoding (BlackLeafReplaySewnContext Kind a w cols) :=
  prodBitEncoding Scope Placed

/-- The bit encoding of `BlackLeafFrozenSewnOwnerInput Kind a w cols`. -/
abbrev blackLeafReplaySewnInputBits : BitEncoding (BlackLeafFrozenSewnOwnerInput Kind a w cols) :=
  prodBitEncoding Frozen (blackLeafReplaySewnContextBits kindBits)

/-- The cut data of the replay. -/
abbrev BlackLeafReplayCutData (Kind : Type) (a w cols : ℕ) := BlackLeafReplaySewnContext Kind a w cols × List ℕ

/-- The bit encoding of `BlackLeafReplayCutData Kind a w cols`. -/
abbrev blackLeafReplayCutDataBits : BitEncoding (BlackLeafReplayCutData Kind a w cols) :=
  prodBitEncoding (blackLeafReplaySewnContextBits kindBits) Names

end SymPlGH.Record
