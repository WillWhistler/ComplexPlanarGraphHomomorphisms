module

public import SymPlGH.Problem.White.WhiteBigonMixedArchiveReferences
public import SymPlGH.Problem.White.WhiteBigonMeasuredSlotTree

/-!
# Read the exact physical tree of a white-bigon layer

The old slots keep their measured factors. After the first
layer, the inner socket names its whole preceding passage.
The new native strip wraps that argument once.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Record.BoundHostSlot

abbrev N_whiteBigonArchiveLayerPostorder := natBitEncoding
abbrev WhiteBigonArchiveLayerPostorder.Tape := listBitEncoding archivedHostLocalInstructionBits
open WhiteBigonArchiveLayerPostorder

variable {Context Strip : Type} (ctx : BitEncoding Context) (stripBits : BitEncoding Strip)
  (readOld : Program (Context × BoundHostSlot) (List ArchivedHostLocalInstruction)
    (prodBitEncoding ctx boundHostSlotBits) Tape)
  (word : Program Strip ℕ stripBits N_whiteBigonArchiveLayerPostorder)

end SymPlGH.Record
