module

public import SymPlGH.Problem.ArchivedLinearPostorderBound
public import SymPlGH.Problem.ArchivedHostSlotOwnership

/-!
# Read the owner references of an original host arc

A physical passage produces the single owner address recorded
for that slot. Decoder leaves, copied corners and unary strips
use literal instructions.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Record.SavedHostTree

private theorem literalHostInstructions_references (tokens : List ArchivedHostToken) :
    ((tokens.map (Sum.inl : ArchivedHostToken → ArchivedHostLocalInstruction)).filterMap Sum.getRight?) = [] := by
  induction tokens with
  | nil => rfl
  | cons head tail before =>
    rw [List.map_cons,List.filterMap_cons,Sum.getRight?_inl,before]

/-- If the storage records the slot's occurrence, the references of the local instructions of a
    saved slot placement are exactly the saved host owner number of the slot, when it exists. -/
theorem SavedHostSlotPlacement.localInstructions_references
    {storage : HostOccurrenceStorage} {root : List DecoratedRootSlot} {slot : SelectedHostSlotRead}
    (p : SavedHostSlotPlacement storage root slot) (recorded : storage.read slot.1 = slot.2) :
    archivedHostRowReferences p.localInstructions = (savedHostOwnerNumber storage slot.1).toList := by
  cases p with
  | copiedRoot site shore ports ordered common strips =>
    rw [SavedHostSlotPlacement.localInstructions,archivedHostRowReferences,literalHostInstructions_references]
    rfl
  | decoder id value known strips =>
    rw [SavedHostSlotPlacement.localInstructions,archivedHostRowReferences,literalHostInstructions_references]
    rfl
  | saved id binding strips =>
    change (storage.2[id]?.map Sum.inr) = some (.inr binding) at recorded
    obtain ⟨old,atId,asBinding⟩ := Option.map_eq_some_iff.mp recorded
    have same : old = binding := Sum.inr.inj asBinding
    subst old
    rw [SavedHostSlotPlacement.localInstructions,archivedHostRowReferences,List.filterMap_cons,
      Sum.getRight?_inr,literalHostInstructions_references,savedHostOwnerNumber,atId]
    rfl

end SymPlGH.Record
