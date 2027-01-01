module

public import SymPlGH.Problem.BoundHostArchiveCensus
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import Mathlib.Data.List.Perm.Subperm

/-!
# Reuse physical passage slots at the retained owner references

The owner numbers are read from the emitted instruction row. Lookup uses
only the old slots of the edited host, keeping the original passage
occurrence even when the new row starts at a different corner.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Record.BoundHostSlot

abbrev N_boundHostRetainedPassages := natBitEncoding
abbrev BoundHostRetainedPassages.O := optionBitEncoding N_boundHostRetainedPassages
open BoundHostRetainedPassages
abbrev BoundHostRetainedPassages.Slot := boundHostSlotBits
abbrev BoundHostRetainedPassages.Slots := boundHostWordBits
abbrev BoundHostRetainedPassages.Storage := hostOccurrenceStorageBits
abbrev BoundHostRetainedPassages.Owners := listBitEncoding N_boundHostRetainedPassages
abbrev Indexed_boundHostRetainedPassages := prodBitEncoding Slots (listBitEncoding O)

/-- Read the owner number of a passage slot using the same binding as
the physical occurrence reader. Corners and decoders have no owner. -/
def savedHostOwnerNumberProgram : Program (HostOccurrenceStorage × BoundHostSlot) (Option ℕ)
    (prodBitEncoding Storage Slot) O :=
  let owner := (optionSome N_boundHostRetainedPassages).comp ((projectFirst N_boundHostRetainedPassages N_boundHostRetainedPassages).comp
    (projectFirst (prodBitEncoding N_boundHostRetainedPassages N_boundHostRetainedPassages) (prodBitEncoding boolBitEncoding (prodBitEncoding N_boundHostRetainedPassages N_boundHostRetainedPassages))))
  let read := twoWaySumProgram (constant (prodBitEncoding boolBitEncoding N_boundHostRetainedPassages) O none) owner
  (optionGetD O none).comp ((mapOptionProgram read (.inl (false,0))).comp boundHostOccurrenceProgram)

def selectRetainedPassageProgram :
    Program ((List BoundHostSlot × List (Option ℕ)) × ℕ) (List BoundHostSlot)
      (prodBitEncoding Indexed_boundHostRetainedPassages N_boundHostRetainedPassages) Slots :=
  let old := projectFirst Indexed_boundHostRetainedPassages N_boundHostRetainedPassages
  let refs := (projectSecond Slots (listBitEncoding O)).comp old
  let number := (optionSome N_boundHostRetainedPassages).comp (projectSecond Indexed_boundHostRetainedPassages N_boundHostRetainedPassages)
  let atSlot := (firstIndexFramedList O).comp (number.fanout refs)
  let found := (selectOptionalFramedList Slot).comp
    (atSlot.fanout ((projectFirst Slots (listBitEncoding O)).comp old))
  (optionGetD Slots []).comp ((mapOptionProgram (singletonFramedList Slot) (corner (0,0))).comp found)

/-- Reorder the retained physical passages in the order of the
emitted references. Missing owners give no slot. -/
def boundHostRetainedPassagesProgram :
    Program (HostOccurrenceStorage × List BoundHostSlot × List ℕ) (List BoundHostSlot)
      (prodBitEncoding Storage (prodBitEncoding Slots Owners)) Slots :=
  let pair := projectSecond Storage (prodBitEncoding Slots Owners)
  let slots := (projectFirst Slots Owners).comp pair
  let names := (retainedWordRow savedHostOwnerNumberProgram).comp
    ((projectFirst Storage (prodBitEncoding Slots Owners)).fanout slots)
  let scan := (retainedWordRow selectRetainedPassageProgram).comp
    ((slots.fanout names).fanout ((projectSecond Slots Owners).comp pair))
  (flattenFramedList Slot).comp scan

end SymPlGH.Record
