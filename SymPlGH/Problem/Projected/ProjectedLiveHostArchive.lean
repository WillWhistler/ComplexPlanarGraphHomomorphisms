module

public import SymPlGH.Problem.White.WhiteBigonProjectedReferenceAlignment
public import SymPlGH.Problem.Projected.ProjectedHostArchiveRead
public import SymPlGH.Problem.BoundHostArchiveCensus

/-!
# Resolve the live projected hosts through the common archive

Each live row uses exactly the saved owners of its physical slots.
The physical census pays for resolving them all, in live roster order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH

/-- The read at an old owner is unchanged. The reads appended
after the saved owners use the current live roster order. -/
def projectedLiveHostTree (saved : ℕ) (before live : ℕ → ProjectedHostTree) (i : ℕ) :
    ProjectedHostTree :=
  if i < saved then before i else live (i-saved)

private theorem liveReference_lt_of_slot {raw : List (List ArchivedHostLocalInstruction)}
    {state : BoundHostState} {used : List BoundHostSlot}
    (census : BoundHostArchiveCensus raw state used) {slot : BoundHostSlot} {owner : ℕ}
    (read : savedHostOwnerNumber state.1 slot = some owner) :
    owner < raw.length := by
  rcases slot with socket | (fringe | i)
  · cases read
  · cases read
  · change (state.1.2[i]?).map (fun b => b.1.1) = some owner at read
    obtain ⟨binding,present,rfl⟩ := Option.map_eq_some_iff.mp read
    exact census.ownerBound binding (List.mem_of_getElem? present)

/-- Every visible reference on a live row was allocated in the
saved archive strictly before the current live roster. -/
theorem BoundHostArchiveCensus.projectedLiveReferences_lt
    {raw : List (List ArchivedHostLocalInstruction)} {state : BoundHostState} {used : List BoundHostSlot}
    (census : BoundHostArchiveCensus raw state used)
    {current : List (List ProjectedHostLocalInstruction)}
    (aligned : current.map AddressedPostorder.rowReferences =
      state.2.map (List.filterMap (savedHostOwnerNumber state.1)))
    {i : ℕ} {row : List ProjectedHostLocalInstruction} (atRow : current[i]? = some row)
    {owner : ℕ} (read : owner ∈ AddressedPostorder.rowReferences row) :
    owner < raw.length := by
  have refs := congrArg (fun xs : List (List ℕ) => xs[i]?) aligned
  rw [List.getElem?_map,atRow,Option.map_some,List.getElem?_map] at refs
  obtain ⟨slots,_,names⟩ := Option.map_eq_some_iff.mp refs.symm
  obtain ⟨slot,_,reading⟩ := List.mem_filterMap.mp (names.symm ▸ read)
  exact liveReference_lt_of_slot census reading

/-- Both the saved and current projected rows can use one
polynomial archive read. Uniqueness follows from the physical
census across the archived and live slots together. -/
theorem BoundHostArchiveCensus.projectedLiveArchive_guard
    {raw : List (List ArchivedHostLocalInstruction)} {state : BoundHostState} {used : List BoundHostSlot}
    (census : BoundHostArchiveCensus raw state used)
    {saved current : List (List ProjectedHostLocalInstruction)}
    (savedRefs : saved.map AddressedPostorder.rowReferences = raw.map archivedHostRowReferences)
    (liveRefs : current.map AddressedPostorder.rowReferences =
      state.2.map (List.filterMap (savedHostOwnerNumber state.1))) :
    AddressedPostorder.EarlierReferences (saved ++ current) ∧
      (AddressedPostorder.references (saved ++ current)).Nodup := by
  have size : saved.length = raw.length := by
    simpa only [List.length_map] using congrArg List.length savedRefs
  have prior := (projectedArchive_references_of_raw savedRefs census.earlier census.references_nodup).1
  have flatSaved : AddressedPostorder.references saved = archivedHostReferences raw :=
    congrArg List.flatten savedRefs
  have flatLive : AddressedPostorder.references current = state.2.flatten.filterMap (savedHostOwnerNumber state.1) := by
    simpa only [AddressedPostorder.references,List.flatMap,List.filterMap_flatten] using congrArg List.flatten liveRefs
  constructor
  · intro i row found owner read
    by_cases past : i < saved.length
    · rw [List.getElem?_append_left past] at found
      exact prior i row found owner read
    · rw [List.getElem?_append_right (Nat.le_of_not_gt past)] at found
      exact (census.projectedLiveReferences_lt liveRefs found read).trans_le (size ▸ Nat.le_of_not_gt past)
  · rw [AddressedPostorder.references,List.flatMap_append]
    change (AddressedPostorder.references saved ++ AddressedPostorder.references current).Nodup
    rw [flatSaved,flatLive,census.reads,← List.filterMap_append]
    exact savedHostOwnerNumbers_nodup state.1 _ census.owners census.slots

/-- Append live rows that refer only to the saved bank. The offset
of a live row is its position after the complete saved bank. -/
theorem ProjectedHostArchiveRead.appendLive
    {saved current : List (List ProjectedHostLocalInstruction)} {prior live : ℕ → ProjectedHostTree}
    (older : ProjectedHostArchiveRead saved prior)
    (allocated : ∀ (i : ℕ) (row : List ProjectedHostLocalInstruction),
      current[i]? = some row → ∀ owner ∈ AddressedPostorder.rowReferences row, owner < saved.length)
    (placed : ∀ i row, current[i]? = some row →
      row.flatMap (readProjectedHostInstruction (fun owner => (prior owner).postorder)) = (live i).postorder) :
    ProjectedHostArchiveRead (saved ++ current) (projectedLiveHostTree saved.length prior live) := by
  have earlier : AddressedPostorder.EarlierReferences (saved ++ current) := by
    intro i row present owner used
    by_cases past : i < saved.length
    · rw [List.getElem?_append_left past] at present
      exact older.1 i row present owner used
    · rw [List.getElem?_append_right (Nat.le_of_not_gt past)] at present
      exact (allocated _ row present owner used).trans_le (Nat.le_of_not_gt past)
  refine ⟨earlier,?_⟩
  intro i row found
  have savedOnly (owner : ℕ) (ref : owner ∈ AddressedPostorder.rowReferences row) : owner < saved.length := by
    by_cases past : i < saved.length
    · exact (earlier i row found owner ref).trans past
    · rw [List.getElem?_append_right (Nat.le_of_not_gt past)] at found
      exact allocated _ row found owner ref
  have same : row.flatMap (readProjectedHostInstruction
      (fun j => (projectedLiveHostTree saved.length prior live j).postorder)) =
        row.flatMap (readProjectedHostInstruction (fun j => (prior j).postorder)) := by
    apply List.flatMap_congr
    intro token used
    rcases token with token | owner
    · rfl
    · have old := savedOnly owner (List.mem_filterMap.mpr ⟨.inr owner,used,rfl⟩)
      simp only [readProjectedHostInstruction,projectedLiveHostTree,ite_eq_left old]
  rw [same]
  by_cases past : i < saved.length
  · rw [List.getElem?_append_left past] at found
    rw [projectedLiveHostTree,ite_eq_left past]
    exact older.2 i row found
  · rw [List.getElem?_append_right (Nat.le_of_not_gt past)] at found
    rw [projectedLiveHostTree,ite_eq_right past]
    exact placed _ _ found

/-- The physical census gives the owner bounds and the single-use
guard for resolving all placed live rows through the saved bank. -/
theorem BoundHostArchiveCensus.projectedLiveArchive_read
    {raw : List (List ArchivedHostLocalInstruction)} {state : BoundHostState} {used : List BoundHostSlot}
    (census : BoundHostArchiveCensus raw state used)
    {saved current : List (List ProjectedHostLocalInstruction)} {prior live : ℕ → ProjectedHostTree}
    (savedRefs : saved.map AddressedPostorder.rowReferences = raw.map archivedHostRowReferences)
    (liveRefs : current.map AddressedPostorder.rowReferences =
      state.2.map (List.filterMap (savedHostOwnerNumber state.1)))
    (older : ProjectedHostArchiveRead saved prior)
    (placed : ∀ i row, current[i]? = some row →
      row.flatMap (readProjectedHostInstruction (fun owner => (prior owner).postorder)) = (live i).postorder) :
    ProjectedHostArchiveRead (saved ++ current) (projectedLiveHostTree saved.length prior live) ∧
      (AddressedPostorder.references (saved ++ current)).Nodup := by
  have size : saved.length = raw.length := by
    simpa only [List.length_map] using congrArg List.length savedRefs
  have allocated (i : ℕ) (row : List ProjectedHostLocalInstruction) (present : current[i]? = some row) (owner : ℕ)
      (named : owner ∈ AddressedPostorder.rowReferences row) : owner < saved.length :=
    size.symm ▸ census.projectedLiveReferences_lt liveRefs present named
  exact ⟨ProjectedHostArchiveRead.appendLive older allocated placed,
    (census.projectedLiveArchive_guard savedRefs liveRefs).2⟩

end SymPlGH.Record
