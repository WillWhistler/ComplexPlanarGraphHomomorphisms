module

public import SymPlGH.Problem.Live.LiveHostSlotDirectory
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.IndexedRetainedWordRow
public import SymPlGH.Complexity.Structured.FramedListLength

/-!
# Allocate measured layouts at new passage slots

An appended passage owns one whole saved product. Its fresh
layout reads that owner with an empty outer strip list. Old
layouts retain their exact physical occurrence addresses.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Record.BoundHostSlot

abbrev N_liveHostSlotDirectoryAppendPassages := natBitEncoding
abbrev LiveHostSlotDirectoryAppendPassages.Slot := boundHostSlotBits
open LiveHostSlotDirectoryAppendPassages
abbrev LiveHostSlotDirectoryAppendPassages.Word := boundHostWordBits
abbrev LiveHostSlotDirectoryAppendPassages.Layout := archivedHostLocalSlotBits
abbrev LiveHostSlotDirectoryAppendPassages.Layouts := listBitEncoding Layout
abbrev LiveHostSlotDirectoryAppendPassages.Directory := liveHostSlotDirectoryBits
abbrev LiveHostSlotDirectoryAppendPassages.Binding := hostPassageBindingBits
abbrev LiveHostSlotDirectoryAppendPassages.Bindings := listBitEncoding Binding
abbrev LiveHostSlotDirectoryAppendPassages.Start := prodBitEncoding N_liveHostSlotDirectoryAppendPassages Bindings
abbrev LiveHostSlotDirectoryAppendPassages.Fringe := archivedHostFringeBits
abbrev LiveHostSlotDirectoryAppendPassages.Port := prodBitEncoding Fringe (listBitEncoding N_liveHostSlotDirectoryAppendPassages)
abbrev LiveHostSlotDirectoryAppendPassages.Product := prodBitEncoding (listBitEncoding Port) (listBitEncoding N_liveHostSlotDirectoryAppendPassages)
abbrev LiveHostSlotDirectoryAppendPassages.Tip := prodBitEncoding (sumBitEncoding Fringe N_liveHostSlotDirectoryAppendPassages) (listBitEncoding N_liveHostSlotDirectoryAppendPassages)

def newPassageSlot : Program (ℕ × (ℕ × HostPassageBinding)) BoundHostSlot
    (prodBitEncoding N_liveHostSlotDirectoryAppendPassages (prodBitEncoding N_liveHostSlotDirectoryAppendPassages Binding)) Slot := by
  let input := prodBitEncoding N_liveHostSlotDirectoryAppendPassages (prodBitEncoding N_liveHostSlotDirectoryAppendPassages Binding)
  let base := projectFirst N_liveHostSlotDirectoryAppendPassages (prodBitEncoding N_liveHostSlotDirectoryAppendPassages Binding)
  let i := (projectFirst N_liveHostSlotDirectoryAppendPassages Binding).comp (projectSecond N_liveHostSlotDirectoryAppendPassages (prodBitEncoding N_liveHostSlotDirectoryAppendPassages Binding))
  let p := (sumInr checkerboardSocketPairBits (sumBitEncoding N_liveHostSlotDirectoryAppendPassages N_liveHostSlotDirectoryAppendPassages)).comp (sumInr N_liveHostSlotDirectoryAppendPassages N_liveHostSlotDirectoryAppendPassages)
  exact p.comp (add.comp (base.fanout i))

def newPassageLayout : Program HostPassageBinding ArchivedHostLocalSlot Binding Layout := by
  let pair := prodBitEncoding N_liveHostSlotDirectoryAppendPassages N_liveHostSlotDirectoryAppendPassages
  let flag := prodBitEncoding boolBitEncoding pair
  let owner := (projectFirst N_liveHostSlotDirectoryAppendPassages N_liveHostSlotDirectoryAppendPassages).comp (projectFirst pair flag)
  let source := (sumInr Fringe N_liveHostSlotDirectoryAppendPassages).comp owner
  exact (sumInr Product Tip).comp (source.fanout (constant Binding (listBitEncoding N_liveHostSlotDirectoryAppendPassages) []))

/-- Extend the parallel slot and layout columns by the exact
new passage bindings, in their allocated occurrence order. -/
def liveHostSlotDirectoryAppendPassagesProgram :
    Program (LiveHostSlotDirectory × (ℕ × List HostPassageBinding)) LiveHostSlotDirectory
      (prodBitEncoding Directory Start) Directory := by
  let old := projectFirst Directory Start
  let fresh := projectSecond Directory Start
  let keys := (indexedRetainedWordRow newPassageSlot).comp fresh
  let codes := (mapFramedList newPassageLayout).comp ((projectSecond N_liveHostSlotDirectoryAppendPassages Bindings).comp fresh)
  let nextKeys := (appendFramedList Slot).comp (((projectFirst Word Layouts).comp old).fanout keys)
  let nextCodes := (appendFramedList Layout).comp (((projectSecond Word Layouts).comp old).fanout codes)
  exact nextKeys.fanout nextCodes

/-- Read the new binding suffix from the actual before and after
passage columns, then append exactly those occurrence layouts. -/
def liveHostSlotDirectoryExtendStorageProgram :
    Program (LiveHostSlotDirectory × (HostOccurrenceStorage × HostOccurrenceStorage)) LiveHostSlotDirectory
      (prodBitEncoding Directory (prodBitEncoding hostOccurrenceStorageBits hostOccurrenceStorageBits)) Directory := by
  let storage := hostOccurrenceStorageBits
  let prior := projectFirst Directory (prodBitEncoding storage storage)
  let states := projectSecond Directory (prodBitEncoding storage storage)
  let entries := projectSecond rootFringeDirectoryBits Bindings
  let before := entries.comp ((projectFirst storage storage).comp states)
  let after := entries.comp ((projectSecond storage storage).comp states)
  let base := (lengthFramedList Binding).comp before
  let append := (dropVariableFramedList Binding).comp (base.fanout after)
  exact liveHostSlotDirectoryAppendPassagesProgram.comp (prior.fanout (base.fanout append))

end SymPlGH.Record
