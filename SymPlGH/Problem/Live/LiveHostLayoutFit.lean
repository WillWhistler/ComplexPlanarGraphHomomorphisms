module

public import SymPlGH.Problem.Live.LiveHostSlotDirectoryAppendPassages

/-!
# Bounds for the live host layout directory

A move appends layouts using the actual passage bindings it allocates.
The old window reads still address their original columns. The encoded
directory grows only by the framed keys and layouts of the new bindings.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Record.BoundHostSlot

/-- The directory fits the host occurrence storage. -/
structure LiveHostSlotDirectory.Fits (directory : LiveHostSlotDirectory)
    (storage : HostOccurrenceStorage) : Prop where
  aligned : directory.1.length = directory.2.length
  unique : directory.1.Nodup
  passageBound : ∀ i, passage i ∈ directory.1 → i < storage.2.length

private abbrev Codes := listBitEncoding archivedHostLocalSlotBits

end SymPlGH.Record
