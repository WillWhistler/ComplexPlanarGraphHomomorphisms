module

public import SymPlGH.Problem.ArchivedHostLocalTape
public import SymPlGH.Complexity.Structured.FramedListLookup

/-!
# Read the measured layouts of original host slots

The keys are physical occurrence identifiers. Each layout retains
the ordered ports and strips of that occurrence.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Record.SavedHostTree

/-- A directory of host slots and their layouts. -/
abbrev LiveHostSlotDirectory := List BoundHostSlot × List ArchivedHostLocalSlot

abbrev LiveLiveHostSlotDirectory.Slot := boundHostSlotBits
open LiveLiveHostSlotDirectory
abbrev LiveLiveHostSlotDirectory.Layout := archivedHostLocalSlotBits
abbrev LiveLiveHostSlotDirectory.Word := boundHostWordBits
abbrev LiveLiveHostSlotDirectory.Layouts := listBitEncoding Layout
abbrev Instructions := listBitEncoding archivedHostLocalInstructionBits
def emptyLayout : ArchivedHostLocalSlot := .inl ([],[])

/-- The bit encoding of `LiveHostSlotDirectory`, as pairs of `Word` and `Layouts`. -/
abbrev liveHostSlotDirectoryBits : BitEncoding LiveHostSlotDirectory := prodBitEncoding Word Layouts

/-- The program reading the layout of a slot. -/
def liveHostSlotCodeProgram :
    Program (LiveHostSlotDirectory × BoundHostSlot) ArchivedHostLocalSlot
      (prodBitEncoding liveHostSlotDirectoryBits Slot) Layout :=
  (firstValueForKey Slot Layout emptyLayout).comp
    ((projectSecond liveHostSlotDirectoryBits Slot).fanout (projectFirst liveHostSlotDirectoryBits Slot))

/-- Read and print the literal recipe of a physical host slot. -/
def liveHostSlotInstructionsProgram :
    Program (LiveHostSlotDirectory × BoundHostSlot) (List ArchivedHostLocalInstruction)
      (prodBitEncoding liveHostSlotDirectoryBits Slot) Instructions :=
  archivedHostLocalSlotProgram.comp liveHostSlotCodeProgram

/-- The slot code program reads the code of a slot from the directory. -/
theorem liveHostSlotCodeProgram_read (directory : LiveHostSlotDirectory) (slot : BoundHostSlot)
    (code : ArchivedHostLocalSlot) (found : directory.2[directory.1.idxOf slot]? = some code) :
    liveHostSlotCodeProgram.run (directory,slot) = code := by
  change directory.2[directory.1.idxOf slot]?.getD emptyLayout = code
  rw [found,Option.getD_some]

/-- The slot instructions program reads the instructions of a slot. -/
theorem liveHostSlotInstructionsProgram_reads {storage : HostOccurrenceStorage} {root : List DecoratedRootSlot}
    {slot : SelectedHostSlotRead} (p : SavedHostSlotPlacement storage root slot) (directory : LiveHostSlotDirectory)
    (present : directory.2[directory.1.idxOf slot.1]? = some p.localSlotCode) :
    liveHostSlotInstructionsProgram.run (directory,slot.1) = p.localInstructions := by
  rw [liveHostSlotInstructionsProgram,Program.comp_run,liveHostSlotCodeProgram_read directory slot.1 _ present]
  exact archivedHostLocalSlotProgram_reads p

/-- The program reading the instructions of an arc of slots. -/
def liveHostArcInstructionsProgram :
    Program (LiveHostSlotDirectory × List BoundHostSlot) (List ArchivedHostLocalInstruction)
      (prodBitEncoding liveHostSlotDirectoryBits Word) Instructions :=
  archivedHostLocalSlotsProgram.comp (retainedWordRow liveHostSlotCodeProgram)

end SymPlGH.Record
