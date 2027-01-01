module

public import SymPlGH.Problem.BlackLeaf.BlackLeafBoundSuccessor
public import SymPlGH.Problem.BoundHostArchiveCensus
public import SymPlGH.Problem.Live.LiveHostSlotDirectory
public import SymPlGH.Problem.ArchivedHostPhysicalTrees
public import SymPlGH.Problem.White.WhiteBigonMeasuredSlotTree

/-!
# Freeze the original host at a black-leaf retirement

The archive reads the original layout before the paid decoder
handles change. Each of the two COPY corners uses its own root.
Other live host rows and earlier passage bindings stay where
they were. The original contour becomes a single saved row.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Record.BoundHostSlot SymPlGH.Record.SavedHostTree

abbrev BlackLeafBoundArchive.Move := blackLeafBoundSuccessorInputBits
open BlackLeafBoundArchive
abbrev BlackLeafBoundArchive.Replay := blackLeafBoundSuccessorBits
abbrev BlackLeafBoundArchive.Tape := listBitEncoding archivedHostLocalInstructionBits
abbrev Rows_blackLeafBoundArchive := listBitEncoding Tape
abbrev BlackLeafBoundArchive.Layout := liveHostSlotDirectoryBits
abbrev Input_blackLeafBoundArchive := prodBitEncoding Move (prodBitEncoding Rows_blackLeafBoundArchive Layout)

/-- The input of the bound archive. -/
abbrev BlackLeafBoundArchiveInput :=
  BlackLeafBoundSuccessorInput × (List (List ArchivedHostLocalInstruction) × LiveHostSlotDirectory)

/-- Every old slot in the selected host is read at its original
layout. The live state and this saved row share the same selector. -/
def blackLeafBoundArchiveProgram : Program BlackLeafBoundArchiveInput
    (BlackLeafBoundSuccessor × List (List ArchivedHostLocalInstruction)) Input_blackLeafBoundArchive
    (prodBitEncoding Replay Rows_blackLeafBoundArchive) := by
  let move := projectFirst Move (prodBitEncoding Rows_blackLeafBoundArchive Layout)
  let archive := projectSecond Move (prodBitEncoding Rows_blackLeafBoundArchive Layout)
  let rows := (projectFirst Rows_blackLeafBoundArchive Layout).comp archive
  let layouts := (projectSecond Rows_blackLeafBoundArchive Layout).comp archive
  let replay := blackLeafBoundSuccessorProgram.comp move
  let oldHost := (projectFirst boundHostWordBits natBitEncoding).comp
    ((projectFirst (prodBitEncoding boundHostWordBits natBitEncoding) numberedRootRosterBits).comp
      ((projectFirst (prodBitEncoding (prodBitEncoding boundHostWordBits natBitEncoding) numberedRootRosterBits)
        boundHostStateBits).comp replay))
  let tape := liveHostArcInstructionsProgram.comp (layouts.fanout oldHost)
  exact replay.fanout ((appendFramedList Tape).comp (rows.fanout ((singletonFramedList Tape).comp tape)))

attribute [local irreducible] blackLeafBoundSuccessorProgram liveHostArcInstructionsProgram

end SymPlGH.Record
