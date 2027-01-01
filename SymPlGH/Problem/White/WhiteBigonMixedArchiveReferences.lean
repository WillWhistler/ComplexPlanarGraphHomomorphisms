module

public import SymPlGH.Problem.White.WhiteBigonArchivedLayerReferences

/-!
# Preserve the physical owner references in a white-bigon append

The new tape keeps earlier rows. Each reference belongs to one
physical passage occurrence in the original or newly saved slots.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Record.BoundHostSlot

abbrev N_whiteBigonMixedArchiveReferences := natBitEncoding
abbrev WhiteBigonMixedArchiveReferences.Tape := listBitEncoding archivedHostLocalInstructionBits
open WhiteBigonMixedArchiveReferences

variable {Context Strip : Type} (ctx : BitEncoding Context) (stripBits : BitEncoding Strip)
  (readOld : Program (Context × BoundHostSlot) (List ArchivedHostLocalInstruction)
    (prodBitEncoding ctx boundHostSlotBits) Tape)
  (word : Program Strip ℕ stripBits N_whiteBigonMixedArchiveReferences)

end SymPlGH.Record
