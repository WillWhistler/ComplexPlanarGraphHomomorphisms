module

public import SymPlGH.Problem.White.WhiteBigonWholeBankArchiveReplay

/-!
# Read the actual successor slot of the grouped bank

The single archived strip has its allocated owner and the two
original retained-corner flags. The new host row is rooted at
the retained right corner and contains that allocated slot.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.NativeOwner SymPlGH.UnitEquation
open SymPlGH.Complexity.Structured SymPlGH.TwoSorted

abbrev N_whiteBigonWholeBankSuccessor := natBitEncoding
abbrev WhiteBigonWholeBankSuccessor.Slot := boundHostSlotBits
open WhiteBigonWholeBankSuccessor
abbrev WhiteBigonWholeBankSuccessor.Layout := liveHostSlotDirectoryBits

variable {Context Mark Entry : Type} (ctx : BitEncoding Context) (markBits : BitEncoding Mark)
    (entryBits : BitEncoding Entry)
  {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

local notation "E" => ScalarLedger G k
local notation "Strip" => whiteBigonWholeBankReceiptBits G k
local notation "Named" => registeredWhiteBigonStripBits Strip markBits

variable (decode : Program (Context × ℕ) BoundHostSlot (prodBitEncoding ctx N_whiteBigonWholeBankSuccessor) Slot)
  (store : Program (WhiteBigonStripRegistryRow (ℕ × ScalarLedger G k) Mark) Entry
    (whiteBigonStripRegistryRowBits (whiteBigonWholeBankReceiptBits G k) markBits) entryBits)
  (layout : Program Context LiveHostSlotDirectory ctx Layout)

attribute [local irreducible] whiteBigonWholeBankArchiveReplayProgram whiteBigonBoundHostStateProgram
  whiteBigonWordsAtMeasuredRimProgram whiteBigonWholeBankPaymentProgram

end SymPlGH.Record
