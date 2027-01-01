module

public import SymPlGH.Problem.Chronological.ChronologicalHostArchive
public import SymPlGH.Problem.LayeredHostProduct
public import SymPlGH.Problem.Record.RecordPostorderSemantics
public import SymPlGH.Complexity.Structured.FramedListFlatten

/-!
# Compile the physical slots saved at a host move

Each ordered slot of the selected arc is used once. The centre
uses its separately saved root. A prior host keeps its whole
paid reference, with the same owner and input handle.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

/-- Original occurrence and the exact payload at that occurrence. -/
abbrev SelectedHostSlotRead := BoundHostSlot × Option BoundHostOccurrence

/-- The bit encoding of `SelectedHostSlotRead`. -/
abbrev selectedHostSlotReadBits : BitEncoding SelectedHostSlotRead :=
  prodBitEncoding boundHostSlotBits (optionBitEncoding boundHostOccurrenceBits)

/-- A record instruction of the selected host factor tape. -/
abbrev SelectedHostFactorInstruction :=
  FixedRecordInstruction Unit (Option SelectedHostSlotRead) ℕ Unit

/-- The bit encoding of `SelectedHostFactorInstruction`. -/
abbrev selectedHostFactorInstructionBits : BitEncoding SelectedHostFactorInstruction :=
  fixedRecordInstructionBits unitBitEncoding (optionBitEncoding selectedHostSlotReadBits)
    natBitEncoding unitBitEncoding

private abbrev Atom := selectedHostSlotReadBits
private abbrev Inst := selectedHostFactorInstructionBits
private abbrev Tape := listBitEncoding Inst
private abbrev Rows := listBitEncoding Atom
private abbrev Root := listBitEncoding physicalRootPortBits

end SymPlGH.Record
