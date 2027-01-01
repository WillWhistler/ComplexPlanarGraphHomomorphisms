module

public import SymPlGH.Problem.ArchivedLinearPostorderBound
public import SymPlGH.Problem.White.WhiteBigonArchivedSlotInstructions

/-!
# Resolve references at the original white-bigon slots

A stored layer's owner references come from its three physical
slot intervals. The literal multiplication and unary passage
instructions contribute no owner reference.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Record.BoundHostSlot

abbrev WhiteBigonArchivedLayerReferences.Tape := listBitEncoding archivedHostLocalInstructionBits
open WhiteBigonArchivedLayerReferences
private abbrev N := natBitEncoding

variable {Context Strip : Type} (ctx : BitEncoding Context) (stripBits : BitEncoding Strip)
  (readSlot : Program (Context × BoundHostSlot) (List ArchivedHostLocalInstruction)
    (prodBitEncoding ctx boundHostSlotBits) Tape)

variable (readOld : Program (Context × BoundHostSlot) (List ArchivedHostLocalInstruction)
  (prodBitEncoding ctx boundHostSlotBits) Tape)

end SymPlGH.Record
