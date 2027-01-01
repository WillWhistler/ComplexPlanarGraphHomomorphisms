module

public import SymPlGH.Problem.Live.LiveHostReferenceCensus

/-!
# Record the physical ownership of the mixed archive

The saved and live slots have disjoint original identifiers.
The archive's references read the corresponding owner numbers
from the same bound state as the chronological selector.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Record.BoundHostSlot

/-- A record of the physical ownership of the archive. -/
structure BoundHostArchiveCensus (rows : List (List ArchivedHostLocalInstruction))
    (state : BoundHostState) (saved : List BoundHostSlot) : Prop where
  reads : archivedHostReferences rows = saved.filterMap (savedHostOwnerNumber state.1)
  earlier : ArchivedHostEarlierReferences rows
  slots : (saved ++ state.2.flatten).Nodup
  passageBound : ∀ i, passage i ∈ saved ++ state.2.flatten → i < state.1.2.length
  owners : (state.1.2.map (fun b => b.1.1)).Nodup
  ownerBound : ∀ b ∈ state.1.2, b.1.1 < rows.length

/-- The references recorded by an archive census are distinct. -/
theorem BoundHostArchiveCensus.references_nodup {rows : List (List ArchivedHostLocalInstruction)}
    {state : BoundHostState} {saved : List BoundHostSlot} (census : BoundHostArchiveCensus rows state saved) :
    (archivedHostReferences rows).Nodup := by
  rw [census.reads]
  exact savedHostOwnerNumbers_nodup state.1 saved census.owners (List.nodup_append.mp census.slots).1

end SymPlGH.Record
