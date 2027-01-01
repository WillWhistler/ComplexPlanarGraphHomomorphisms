module

public import SymPlGH.Problem.Live.LiveHostLayoutFit
public import SymPlGH.Problem.BoundHostArchiveCensus

/-!
# The live layout and the binding table read the same owner
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Record.BoundHostSlot

/-- Each physical slot in the layout emits the same saved owner
reference as the current occurrence binding. -/
def LiveHostSlotDirectory.ReadsOwnerNumbers (layout : LiveHostSlotDirectory)
    (storage : HostOccurrenceStorage) : Prop :=
  ∀ slot ∈ layout.1,
    archivedHostRowReferences (liveHostSlotInstructionsProgram.run (layout,slot)) =
      (savedHostOwnerNumber storage slot).toList

end SymPlGH.Record
