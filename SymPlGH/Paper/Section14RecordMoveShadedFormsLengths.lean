module

public import SymPlGH.Paper.Section14RecordMoveShadedFormsBare
public import SymPlGH.Paper.Section14RecordMoveShadedFacesInnerW

/-!
# The rotations of the merged content, with and without forms (proof of Lemma 14.23, `Boxes`)

The merged content with its form rotates the two contents past the words of the items before the corners and of the
stretches `I` and `J`, and the juxtaposition past `pI^∨` and the rest of the entry of `P_x`; these are as many
letters as the rotations of the merged content of `Record.sb` (`Record.sb_rot₁_length`, `Record.sb_rot₂_length`,
`Record.sb_its₆_length`), so the two merged values are one (`Record.sb_mergedVal_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

theorem sbItemsLen_append (ws : WordProgram) (a b : List RItem) :
    sbItemsLen ws (a ++ b) = sbItemsLen ws a + sbItemsLen ws b := by
  simp [sbItemsLen, List.map_append, List.sum_append]

theorem sbItemsLen_take_of_prefix (ws : WordProgram) {a b : List RItem} (h : a <+: b) :
    sbItemsLen ws (b.take a.length) = sbItemsLen ws a := by
  rw [← List.prefix_iff_eq_take.mp h]

theorem length_flatMap_itemWord_sb (r : Record) (l : List RItem) :
    (l.flatMap r.itemWord).length = sbItemsLen r.program l := by
  rw [List.length_flatMap, sbItemsLen]
  congr 1
  exact List.map_congr_left fun it _ => itemWord_length r it

theorem getLastD_rotate_succ {α : Type} (L : List α) (i : ℕ) (hi : i < L.length) (dflt : α) :
    (L.rotate (i + 1)).getLastD dflt = L.getD i dflt := by
  have hne : L ≠ [] := List.ne_nil_of_length_pos (by omega)
  rw [List.getLastD_eq_getLast?, getLast?_rotate L hne,
    show (L.length - 1 + (i + 1)) % L.length = i by
      rw [show L.length - 1 + (i + 1) = i + L.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi],
    List.getElem?_eq_getElem hi, List.getD_eq_getElem _ _ hi]
  rfl

namespace Record

variable {K : RecordKit} {r : Record} (hI : RunInv K r) (d : ℕ)
include hI

/-- The entry of a dart of a face starts with the items of the stretch across its edge. -/
theorem entry_starts {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {i : ℕ} (hi : i ∈ f.1) :
    r.stretchItems (r.graph.right.getD i 0) <+: f.2.1.getD (f.1.idxOf i) [] := by
  have hlen := hI.facesNodup.2.2 f hf
  have hj : f.1.idxOf i < f.1.length := List.idxOf_lt_length_of_mem hi
  have hj' : f.1.idxOf i < f.2.1.length := by rw [hlen]; exact hj
  have hmem : (i, f.2.1.getD (f.1.idxOf i) []) ∈ f.1.zip f.2.1 := by
    rw [List.getD_eq_getElem _ _ hj']
    have hz : f.1.idxOf i < (f.1.zip f.2.1).length := by simp [hlen, hj]
    have := List.getElem_mem hz
    rw [List.getElem_zip] at this
    simpa [List.getElem_idxOf] using this
  exact hI.entriesStart f hf _ hmem

/-- The words of a list of items of the record, on the program after the move, have the letters of their nodes. -/
theorem itemsWord_itemOf_length {l : List RItem} (hl : ∀ it ∈ l, it ∈ r.allItems) :
    (itemsWord (r.sb d).program (l.map r.itemOf)).length = sbItemsLen r.program l := by
  obtain ⟨more, hmore⟩ := (Record.sb_extends hI d).program
  rw [hmore, Record.itemsWord_itemOf hI hl more, length_flatMap_itemWord_sb]

theorem sb_rot_length {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {i : ℕ} (hi : i ∈ f.1) (s : ℕ)
    (hs : (r.graph.right.getD i 0) = s) :
    sbItemsLen r.program (((f.2.1.drop (f.1.idxOf i + 1)).reverse.flatten ++
        (f.2.1.getD (f.1.idxOf i) []).take (stretchItemsOf ((r.stretches.lookup s).getD [])).length)) =
      (endAt r.program f i).2.2.2 + sbItemsLen r.program (stretchItemsOf ((r.stretches.lookup s).getD [])) := by
  have hp := entry_starts hI hf hi
  rw [hs] at hp
  have hp' : stretchItemsOf ((r.stretches.lookup s).getD []) <+: f.2.1.getD (f.1.idxOf i) [] := hp
  rw [sbItemsLen_append, sbItemsLen_take_of_prefix _ hp']
  rfl

/-- **The first content is rotated by as many letters with its form as without.** -/
theorem sb_rot₁_length (h₁ : r.sbF₁ d ∈ r.faces) (hQ : r.graph.sbQ d ∈ (r.sbF₁ d).1)
    (hR : r.graph.R (r.graph.sbQ d) = r.graph.sbE₁ d) :
    (itemsWord (r.sb d).program ((r.sbRot₁ d).map r.itemOf)).length = r.sbK₁ d := by
  have hl : ∀ x ∈ r.sbRot₁ d, x ∈ r.allItems := fun x hx =>
    List.mem_flatMap.mpr ⟨_, h₁, rot_mem_flatten _ _ _ (.inl hx)⟩
  rw [itemsWord_itemOf_length hI d hl]
  exact sb_rot_length hI h₁ hQ _ hR

/-- **The second content is rotated by as many letters with its form as without.** -/
theorem sb_rot₂_length (h₂ : r.sbF₂ d ∈ r.faces) (hP : r.graph.sbP d ∈ (r.sbF₂ d).1)
    (hR : r.graph.R (r.graph.sbP d) = r.graph.sbE₂ d) :
    (itemsWord (r.sb d).program ((r.sbRot₂ d).map r.itemOf)).length = r.sbK₂ d := by
  have hl : ∀ x ∈ r.sbRot₂ d, x ∈ r.allItems := fun x hx =>
    List.mem_flatMap.mpr ⟨_, h₂, rot_mem_flatten _ _ _ (.inl hx)⟩
  rw [itemsWord_itemOf_length hI d hl]
  exact sb_rot_length hI h₂ hP _ hR

/-- **The juxtaposition is rotated by as many letters with its form as without.** -/
theorem sb_its₆_length (h₂ : r.sbF₂ d ∈ r.faces) (hP : r.graph.sbP d ∈ (r.sbF₂ d).1) :
    (itemsWord (r.sb d).program (r.sbIts₆ d)).length = r.sbMr d := by
  have hlen := hI.facesNodup.2.2 _ h₂
  have hj : (r.sbF₂ d).1.idxOf (r.graph.sbP d) < (r.sbF₂ d).2.1.length := by
    rw [hlen]; exact List.idxOf_lt_length_of_mem hP
  have hrest : ((r.sbG₂ d).2.1.getLastD []).drop (stretchItemsOf (r.sbParts d).J).length = r.sbRest₂ d := by
    show (((r.sbF₂ d).2.1.rotate _).getLastD []).drop _ = _
    rw [getLastD_rotate_succ _ _ hj]
    rfl
  have hI' := sb_word_sI hI d
  unfold sbIts₆ sbMr sbLI
  rw [hrest, ← hI', itemsWord, List.flatMap_append, List.length_append]
  have h6 := itemsWord_itemOf_length hI d (l := r.sbRest₂ d) fun x hx =>
    List.mem_flatMap.mpr ⟨_, h₂, rot_mem_flatten _ _ _ (.inr hx)⟩
  unfold itemsWord at h6
  rw [h6]
  congr 1
  cases (r.sbParts d).sI.1 with
  | none => rfl
  | some p => simp [Item.word, accWordS, WordNode.dualWord]

/-- **The merged value with the forms is the merged value of `Record.sb`.** -/
theorem sb_mergedVal_eq (h₁ : r.sbF₁ d ∈ r.faces) (h₂ : r.sbF₂ d ∈ r.faces) (hQ : r.graph.sbQ d ∈ (r.sbF₁ d).1)
    (hP : r.graph.sbP d ∈ (r.sbF₂ d).1) (hR₁ : r.graph.R (r.graph.sbQ d) = r.graph.sbE₁ d)
    (hR₂ : r.graph.R (r.graph.sbP d) = r.graph.sbE₂ d) (V₁ V₂ : NVal) :
    sbMergedVal (r.sb d).program (r.sbParts d).sLL.1 (r.sbParts d).sI.1
        (itemsWord (r.sb d).program ((r.sbRot₁ d).map r.itemOf)).length
        (itemsWord (r.sb d).program ((r.sbRot₂ d).map r.itemOf)).length
        (itemsWord (r.sb d).program (r.sbIts₆ d)).length V₁ V₂ =
      sbMergedVal (r.sb d).program (r.sbParts d).sLL.1 (r.sbParts d).sI.1 (r.sbK₁ d) (r.sbK₂ d) (r.sbMr d) V₁ V₂ := by
  rw [sb_rot₁_length hI d h₁ hQ hR₁, sb_rot₂_length hI d h₂ hP hR₂, sb_its₆_length hI d h₂ hP]

/-- **The merged content with its form agrees with the content of the merged face of `Record.sb`**, when the
closings fit. -/
theorem sb_agree_bare (hK : K.DetachedLocal) (h₁ : r.sbF₁ d ∈ r.faces) (h₂ : r.sbF₂ d ∈ r.faces)
    (hQ : r.graph.sbQ d ∈ (r.sbF₁ d).1) (hP : r.graph.sbP d ∈ (r.sbF₂ d).1)
    (hR₁ : r.graph.R (r.graph.sbQ d) = r.graph.sbE₁ d) (hR₂ : r.graph.R (r.graph.sbP d) = r.graph.sbE₂ d)
    {x : NVal}
    (hx : NVal.AgreeL x (sbCloseVal K.A.dim (r.sb d).program (NormStep.stubs (r.sbParts d).steps) (r.sbReading₀ d)
      (sbMergedVal (r.sb d).program (r.sbParts d).sLL.1 (r.sbParts d).sI.1
        (itemsWord (r.sb d).program ((r.sbRot₁ d).map r.itemOf)).length
        (itemsWord (r.sb d).program ((r.sbRot₂ d).map r.itemOf)).length
        (itemsWord (r.sb d).program (r.sbIts₆ d)).length
        (nodeValue K r (r.sbF₁ d).2.2) (nodeValue K r (r.sbF₂ d).2.2))))
    (H₇ : SbClosesFit (r.sb d).program (NormStep.stubs (r.sbParts d).steps) (r.sbReading₀ d)
      (sbMergedVal (r.sb d).program (r.sbParts d).sLL.1 (r.sbParts d).sI.1
        (itemsWord (r.sb d).program ((r.sbRot₁ d).map r.itemOf)).length
        (itemsWord (r.sb d).program ((r.sbRot₂ d).map r.itemOf)).length
        (itemsWord (r.sb d).program (r.sbIts₆ d)).length
        (nodeValue K r (r.sbF₁ d).2.2) (nodeValue K r (r.sbF₂ d).2.2)).tgt) :
    NVal.AgreeL x (nodeValue K (r.sb d) (r.sbCl d).2.2) := by
  rw [sb_mergedVal_eq hI d h₁ h₂ hQ hP hR₁ hR₂] at hx H₇
  have hm := sb_merged_agree hK hI d h₁ h₂
  rw [sb_content_eq hK hI d]
  exact hx.trans (NVal.AgreeL.sbCloseVal K.A.dim _ _ _ hm.symm H₇)

end Record

end SymPlGH.Paper.Section14Record
