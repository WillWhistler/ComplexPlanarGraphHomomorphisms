module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivShapeView
public import SymPlGH.Paper.Section14RecordPlusRunsMoveCloseDiagram
public import SymPlGH.Paper.Section14RecordEntranceRunInv

/-!
# The place of the cups in the target of the content of the face of `ra` (Lemma 14.8)

The items of the target of the content of a face spell the string of its reading. Cut at the letter position of the
cups, the items before the cut spell the string of the items of the reading before the cut, so the letters of the
datum of the items before the cut are those of the reading before the cut (`flatLen_cut_prefix`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {P : PlusData} (Cat : PlusCatalogue P)

theorem length_flatMap_itemWord' (r : Record) (l : List RItem) :
    (l.flatMap r.itemWord).length = itemLetters r.program l := by
  induction l with
  | nil => rfl
  | cons it l ih =>
    rw [List.flatMap_cons, List.length_append, ih, length_itemWord]
    simp [itemLetters]

/-- **The letters of the datum of the items before the cut of a target spelling a reading.** -/
theorem flatLen_cut_prefix {r : Record} {ws : WordProgram} {n : ℕ} {tgt : List Item} {s : List Item × List Item}
    (hsp : splitItems ws n tgt = some s) {Pre Rest : List RItem}
    (hw : itemsWord ws tgt = (Pre ++ Rest).flatMap r.itemWord) (hn : itemLetters r.program Pre = n) :
    flatLenItems (Cat := Cat) (ws := ws) s.1 = (slotsOf Cat r Pre).length := by
  obtain ⟨e, hl⟩ := splitItems_spec ws n tgt s hsp
  rw [e, itemsWord_append' ws, List.flatMap_append] at hw
  have h1 : itemsWord ws s.1 = Pre.flatMap r.itemWord :=
    (List.append_inj hw (by rw [hl, length_flatMap_itemWord', hn])).1
  unfold flatLenItems
  rw [h1, length_flatW_flatMap_itemWord]

end SymPlGH.Paper.Section14Record
