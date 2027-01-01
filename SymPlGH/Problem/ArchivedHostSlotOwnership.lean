module

public import SymPlGH.Problem.HostArchivePredecessors

/-!
# Move original host slots from the live row to its saved recipe

The live roster and the saved recipe partition the former
host slots. The retained host receives one fresh occurrence
for the whole saved arc.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.BoundHostSlot
open scoped List

attribute [local irreducible] degreeTwoStepArchivedReplayProgram degreeTwoStepBoundHostReplayProgram

/-- The original archive owner reached by a saved passage slot. -/
def savedHostOwnerNumber (storage : HostOccurrenceStorage) : BoundHostSlot → Option ℕ
  | .inr (.inr index) => (storage.2[index]?).map (fun binding => binding.1.1)
  | _ => none

/-- A roster using each passage slot at most once also reaches
each older owner at most once when the allocated owner numbers
are distinct. -/
theorem savedHostOwnerNumbers_nodup (storage : HostOccurrenceStorage) (slots : List BoundHostSlot)
    (owners : (storage.2.map (fun b => b.1.1)).Nodup) (distinct : slots.Nodup) :
    (slots.filterMap (savedHostOwnerNumber storage)).Nodup := by
  apply List.Nodup.filterMap _ distinct
  intro left right owner old new
  change savedHostOwnerNumber storage left = some owner at old
  change savedHostOwnerNumber storage right = some owner at new
  rcases left with socket | (fringeSlot | i)
  · cases old
  · cases old
  rcases right with socket | (fringeSlot | j)
  · cases new
  · cases new
  let indices := storage.2.map (fun b => b.1.1)
  have first : indices[i]? = some owner := by simpa only [indices,List.getElem?_map,savedHostOwnerNumber] using old
  have second : indices[j]? = some owner := by simpa only [indices,List.getElem?_map,savedHostOwnerNumber] using new
  have same := owners.eq_of_getElem?_eq (List.getElem?_eq_some_iff.mp first).1 (first.trans second.symm)
  rw [same]

end SymPlGH.Record
