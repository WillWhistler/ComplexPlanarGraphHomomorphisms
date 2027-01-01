module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeValueClose

/-!
# The unshaded bigon on records: the reading of the face beyond after the merge (Theorem 14.10)

The face beyond the stem reads `U S V` before the merge; after the merge its entry of the dart of the deleted `P`
reads the near side of the root crossing in place of `S`, so it reads `U`, the near side of the root crossing, and
`V` (`Record.reading_mgFaceB_new`). An item reads one leg for each letter of its string (`length_flatMap_itemWord`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- **The reading of the face beyond after the merge.** -/
theorem Record.reading_mgFaceB_new (r : Record) (i : ℕ) (vis : Bool) (c : ℕ)
    (hJ : r.mgJ i < (r.mgFB i).2.1.length) :
    Record.faceReading (r.mgFaceB i (r.mgRoot i vis) ((r.mgFB i).1, (r.mgFB i).2.1, c)) =
      r.mgU i ++ rootItems (r.mgRoot i vis) ++ r.mgV i vis := by
  have hJ' : r.mgJ i < ((r.mgFB i).2.1.modify (r.mgJ i) (mergeEntry (r.mgN₀ i) (r.mgRoot i vis)
      (r.mgHasP i vis))).length := by simpa using hJ
  show ((r.mgFB i).2.1.modify (r.mgJ i) (mergeEntry (r.mgN₀ i) (r.mgRoot i vis) (r.mgHasP i vis))).reverse.flatten = _
  rw [reading_entries_split hJ']
  have hd : ((r.mgFB i).2.1.modify (r.mgJ i) (mergeEntry (r.mgN₀ i) (r.mgRoot i vis) (r.mgHasP i vis))).drop
      (r.mgJ i + 1) = (r.mgFB i).2.1.drop (r.mgJ i + 1) := by
    apply List.ext_getElem (by simp)
    intro m h₁ h₂
    simp only [List.getElem_drop, List.getElem_modify]
    rw [if_neg (by omega)]
  have ht : ((r.mgFB i).2.1.modify (r.mgJ i) (mergeEntry (r.mgN₀ i) (r.mgRoot i vis) (r.mgHasP i vis))).take
      (r.mgJ i) = (r.mgFB i).2.1.take (r.mgJ i) := by
    apply List.ext_getElem (by simp)
    intro m h₁ h₂
    simp only [List.getElem_take, List.getElem_modify]
    rw [if_neg (by simp at h₁; omega)]
  have hg : ((r.mgFB i).2.1.modify (r.mgJ i) (mergeEntry (r.mgN₀ i) (r.mgRoot i vis) (r.mgHasP i vis))).getD
      (r.mgJ i) [] = mergeEntry (r.mgN₀ i) (r.mgRoot i vis) (r.mgHasP i vis) (r.mgEntry i) := by
    rw [List.getD_eq_getElem _ _ hJ', List.getElem_modify_eq]
    show _ = mergeEntry _ _ _ ((r.mgFB i).2.1.getD (r.mgJ i) [])
    rw [List.getD_eq_getElem _ _ hJ]
  rw [hd, ht, hg]
  simp only [mergeEntry, Record.mgU, Record.mgV, List.append_assoc]

/-- **An item reads one leg for each letter of its string.** -/
theorem length_flatMap_itemWord_legs (r : Record) (nm : Naming) (l : List RItem) :
    (l.flatMap r.itemWord).length = (readingLegs r.program nm l).length := by
  induction l with
  | nil => rfl
  | cons it l ih =>
    simp only [List.flatMap_cons, List.length_append, readingLegs] at ih ⊢
    rw [ih]
    congr 1
    simp only [Record.itemWord, RItem.legs, length_names]
    split <;> simp [length_crossWord, WordNode.dualWord]

end SymPlGH.Paper.Section14Record
