module

public import SymPlGH.Paper.Section14RecordPlusRunsWhole
public import SymPlGH.Paper.Section14RecordMoveShaded

/-!
# The faces of a record after one face is removed

A move that merges two faces removes one of them from the list (the face `g`) and renumbers the darts of the others
(`renumberFace`). The face `f` of the new list is the face `skipIdx g f` of the old one (`getD_eraseIdx_map`): its
content and its reading stay (`faceContent_eraseIdx`, `faceReading_eraseIdx`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- **The old number of the face `f` of the list with the face `g` removed.** -/
def skipIdx (g f : ℕ) : ℕ := if f < g then f else f + 1

theorem skipIdx_ne (g f : ℕ) : skipIdx g f ≠ g := by unfold skipIdx; split <;> omega

theorem skipIdx_injective (g : ℕ) : Function.Injective (skipIdx g) := by
  intro a b h; unfold skipIdx at h; split at h <;> split at h <;> omega

theorem skipIdx_lt {g f n : ℕ} (hf : f < n) : skipIdx g f < n + 1 := by
  unfold skipIdx; split <;> omega

theorem getElem?_eraseIdx_skip {α : Type} (l : List α) (g f : ℕ) : (l.eraseIdx g)[f]? = l[skipIdx g f]? := by
  unfold skipIdx
  rw [List.getElem?_eraseIdx]
  split <;> rfl

theorem getD_eraseIdx_map {α β : Type} (l : List α) (g f : ℕ) (m : α → β) (a : α) :
    ((l.eraseIdx g).map m).getD f (m a) = m (l.getD (skipIdx g f) a) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, getElem?_eraseIdx_skip]
  cases l[skipIdx g f]? <;> rfl

theorem length_eraseIdx_map {α β : Type} (l : List α) {g : ℕ} (hg : g < l.length) (m : α → β) :
    ((l.eraseIdx g).map m).length + 1 = l.length := by
  rw [List.length_map, List.length_eraseIdx_of_lt hg]; omega

/-- **A face of the list with the face `g` removed keeps its content.** -/
theorem faceContent_eraseIdx (keep : ℕ → Bool) (fs : List (List ℕ × List (List RItem) × ℕ)) (g f : ℕ) :
    (((fs.eraseIdx g).map (renumberFace keep)).getD f ([], [], 0)).2.2 = (fs.getD (skipIdx g f) ([], [], 0)).2.2 := by
  rw [show (([], [], 0) : List ℕ × List (List RItem) × ℕ) = renumberFace keep ([], [], 0) from rfl,
    getD_eraseIdx_map]
  rfl

/-- **A face of the list with the face `g` removed keeps its reading.** -/
theorem faceReading_eraseIdx (keep : ℕ → Bool) (fs : List (List ℕ × List (List RItem) × ℕ)) (g f : ℕ) :
    Record.faceReading (((fs.eraseIdx g).map (renumberFace keep)).getD f ([], [], 0)) =
      Record.faceReading (fs.getD (skipIdx g f) ([], [], 0)) := by
  rw [show (([], [], 0) : List ℕ × List (List RItem) × ℕ) = renumberFace keep ([], [], 0) from rfl,
    getD_eraseIdx_map]
  rfl

end SymPlGH.Paper.Section14Record
