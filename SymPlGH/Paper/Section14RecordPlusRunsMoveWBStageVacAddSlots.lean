module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVacAddFacts

/-!
# The readings of the addition of the vacuum step (Theorem 14.10, Lemma 14.40)

After the addition, the reading of the disk is the reading before the step followed by the near side of `kM`, and the
reading of the face beyond is the reading after the first rotation followed by the far side of `kM`; the other faces
keep their readings (`Record.vacAdd_readD`, `Record.vacAdd_readB`, `Record.vacAdd_faceOther`). When `M` spells one
letter, the letters of the readings follow (`Record.vacAdd_slotsD`, `Record.vacAdd_slotsB`), and the readings after
the first rotation carry no letter of `kM` (`Record.vacAdd_slotFresh`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open Classical

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

theorem vacAdd_flatten_map_flatMap (g : RItem → List RItem) :
    ∀ E : List (List RItem), (E.map (List.flatMap g)).flatten = E.flatten.flatMap g
  | [] => rfl
  | e :: E => by simp [List.flatMap_append, vacAdd_flatten_map_flatMap g E]

theorem vacAdd_reading_flatMap (g : RItem → List RItem) (f : List ℕ × List (List RItem) × ℕ) (ds : List ℕ) (c : ℕ) :
    Record.faceReading (ds, f.2.1.map (List.flatMap g), c) = (Record.faceReading f).flatMap g := by
  unfold Record.faceReading
  simp only
  rw [← List.map_reverse, vacAdd_flatten_map_flatMap]

theorem vacAdd_flatMap_id {g : RItem → List RItem} : ∀ {l : List RItem}, (∀ x ∈ l, g x = [x]) → l.flatMap g = l
  | [], _ => rfl
  | x :: l, h => by
    rw [List.flatMap_cons, h x List.mem_cons_self, vacAdd_flatMap_id fun y hy => h y (List.mem_cons_of_mem _ hy)]
    rfl

section Slots

variable (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  {r : Record} {i kb kz : ℕ} {ps : StripStack} (C : VacCtx K letters r i kb kz ps) {N : ℕ} {fm fm₂ : BVForm}

include C in
/-- **The reading of the disk after the addition.** -/
theorem Record.vacAdd_readD :
    Record.faceReading ((r.vacTrack₃ ops i N fm fm₂).faces.getD (r.vacFaceIdx i) ([], [], 0)) =
      Record.faceReading (r.faces.getD (r.vacFaceIdx i) ([], [], 0)) ++ [r.vacNM i] := by
  have hfi := C.site.fi_lt
  rw [Record.vacTrack₃_face ops hfi]
  unfold Record.vacFace₃
  rw [if_pos rfl, vacAdd_reading_flatMap]
  obtain ⟨-, -, -, ⟨A, hA₀, hA₁, hAw⟩, -⟩ := vac_readings C (K.wire N)
  have e : (r.vacTrees i (K.wire N)).faces.getD (r.vacFaceIdx i) ([], [], 0) = r.vacFaceOf i (r.faces.getD (r.vacFaceIdx i) ([], [], 0)) := by
    rw [vacTrees_faces_eq, List.getD_eq_getElem _ _ (by simpa using hfi), List.getElem_map, ← List.getD_eq_getElem _ _ hfi]
  rw [e] at hA₁
  rw [hA₁, hA₀, List.flatMap_append, vacAdd_flatMap_id, List.flatMap_singleton]
  · unfold Record.vacUnmerge; rw [if_pos rfl, List.append_assoc]
  · intro x hx
    unfold Record.vacUnmerge
    rw [if_neg]
    intro hxe
    have := (hAw x hx).1
    rw [hxe] at this
    exact this rfl

include C in
/-- **The reading of the face beyond after the addition and after the first rotation.** -/
theorem Record.vacAdd_readB (hm₂ : fm₂ ∈ r.forms)
    (hn₂ : fm₂.node = (r.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)).2.2) :
    Record.faceReading ((r.vacTrack₃ ops i N fm fm₂).faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)) =
      Record.faceReading ((r.vacTrackY₁ ops i N fm fm₂).faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)) ++
        [r.vacMM i] ∧
    Record.faceReading ((r.vacTrackY₁ ops i N fm fm₂).faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)) =
      (r.vacSplit i (K.wire N)).2 ++ (r.vacSplit i (K.wire N)).1 := by
  have hfj := C.site.fj_lt
  have hne : r.vacFaceIdx (r.graph.vacKb i) ≠ r.vacFaceIdx i := fun h => C.site.ne h.symm
  have h2 : Record.faceReading ((r.vacTrackY₁ ops i N fm fm₂).faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)) =
      (r.vacSplit i (K.wire N)).2 ++ (r.vacSplit i (K.wire N)).1 := by
    rw [Record.vacTrackY₁_face ops hfj hn₂, if_pos rfl]
    obtain ⟨-, -, -, -, ⟨B, hB₂, hrd, -, -⟩⟩ := vac_readings C (K.wire N)
    split_ifs with hY
    · show Record.faceReading (r.faces.getD _ ([], [], 0)) = _
      rw [hrd, hY, hB₂]; simp
    · exact faceReading_single _ _ _
  refine ⟨?_, h2⟩
  rw [h2, Record.vacTrack₃_face ops hfj]
  unfold Record.vacFace₃
  rw [if_neg hne, if_pos rfl, faceReading_single]

include C in
theorem Record.vacAdd_faceOther {k : ℕ} (hk : k < r.faces.length) (hD : k ≠ r.vacFaceIdx i)
    (hB : k ≠ r.vacFaceIdx (r.graph.vacKb i))
    (hn₂ : fm₂.node = (r.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)).2.2) :
    (r.vacTrack₃ ops i N fm fm₂).faces.getD k ([], [], 0) = r.faces.getD k ([], [], 0) ∧
      (r.vacTrackY₁ ops i N fm fm₂).faces.getD k ([], [], 0) = r.faces.getD k ([], [], 0) := by
  refine ⟨?_, ?_⟩
  · rw [Record.vacTrack₃_face ops hk]; unfold Record.vacFace₃; rw [if_neg hD, if_neg hB]
  · rw [Record.vacTrackY₁_face ops hk hn₂, if_neg hB]

include C in
theorem Record.vacAdd_faceD :
    (r.vacTrackY₁ ops i N fm fm₂).faces.getD (r.vacFaceIdx i) ([], [], 0) = r.faces.getD (r.vacFaceIdx i) ([], [], 0) := by
  have hne : r.vacFaceIdx i ≠ r.vacFaceIdx (r.graph.vacKb i) := C.site.ne
  unfold Record.vacTrackY₁
  split_ifs
  · rfl
  · simp only [Record.rotWrap, Record.withPEOf]
    simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne)]

theorem Record.vacAdd_itemLen₃ : Record.itemLen Cat (r.vacTrack₃ ops i N fm fm₂) = Record.itemLen Cat (r.vacFull ops i) :=
  itemLen_of_program Cat (Record.vacTrack₃_program ops)

theorem Record.vacAdd_itemLen₂ : Record.itemLen Cat (r.vacTrackY₁ ops i N fm fm₂) = Record.itemLen Cat (r.vacFull ops i) :=
  itemLen_of_program Cat (Record.vacTrackY₁_program ops)

include C in
/-- **The letters of the reading of the disk after the addition.** -/
theorem Record.vacAdd_slotsD (hw1 : Record.itemLen Cat (r.vacFull ops i) r.program.length = 1) :
    Record.readingSlots Cat (r.vacTrack₃ ops i N fm fm₂) (r.vacFaceIdx i) =
      Record.readingSlots Cat (r.vacTrackY₁ ops i N fm fm₂) (r.vacFaceIdx i) ++ [(r.vacKM i, 0, 0)] := by
  unfold Record.readingSlots
  rw [Record.vacAdd_readD ops C, Record.vacAdd_faceD ops C, List.flatMap_append, Record.vacAdd_itemLen₃,
    Record.vacAdd_itemLen₂]
  simp [Record.vacNM, hw1, RItem.sideCode, nearSide]

include C in
/-- **The letters of the reading of the face beyond after the addition.** -/
theorem Record.vacAdd_slotsB (hw1 : Record.itemLen Cat (r.vacFull ops i) r.program.length = 1) (hm₂ : fm₂ ∈ r.forms)
    (hn₂ : fm₂.node = (r.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)).2.2) :
    Record.readingSlots Cat (r.vacTrack₃ ops i N fm fm₂) (r.vacFaceIdx (r.graph.vacKb i)) =
      Record.readingSlots Cat (r.vacTrackY₁ ops i N fm fm₂) (r.vacFaceIdx (r.graph.vacKb i)) ++ [(r.vacKM i, 1, 0)] := by
  unfold Record.readingSlots
  rw [(Record.vacAdd_readB ops C hm₂ hn₂).1, List.flatMap_append, Record.vacAdd_itemLen₃, Record.vacAdd_itemLen₂]
  simp [Record.vacMM, hw1, RItem.sideCode, farSide]

include C in
theorem Record.vacAdd_slotsOther {k : ℕ} (hD : k ≠ r.vacFaceIdx i) (hB : k ≠ r.vacFaceIdx (r.graph.vacKb i))
    (hn₂ : fm₂.node = (r.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)).2.2) :
    Record.readingSlots Cat (r.vacTrack₃ ops i N fm fm₂) k = Record.readingSlots Cat (r.vacTrackY₁ ops i N fm fm₂) k := by
  unfold Record.readingSlots
  rw [Record.vacAdd_itemLen₃, Record.vacAdd_itemLen₂]
  by_cases hk : k < r.faces.length
  · obtain ⟨h3, h2⟩ := Record.vacAdd_faceOther ops C hk hD hB hn₂
    rw [h3, h2]
  · rw [List.getD_eq_default _ _ (by rw [Record.vacTrack₃_length]; omega),
      List.getD_eq_default _ _ (by rw [Record.vacTrackY₁_length]; omega)]

include C in
/-- **The readings after the first rotation carry no letter of `kM`.** -/
theorem Record.vacAdd_slotFresh (hm₂ : fm₂ ∈ r.forms)
    (hn₂ : fm₂.node = (r.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)).2.2) :
    ∀ f < (r.vacTrackY₁ ops i N fm fm₂).faces.length, ∀ t ∈ Record.readingSlots Cat (r.vacTrackY₁ ops i N fm fm₂) f,
      t.1 ≠ r.vacKM i := by
  intro f hf t ht
  rw [Record.vacTrackY₁_length] at hf
  unfold Record.readingSlots at ht
  obtain ⟨it, hit, ht'⟩ := List.mem_flatMap.mp ht
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp ht'
  have hkey : it.key < r.vacFreshKey := by
    by_cases hB : f = r.vacFaceIdx (r.graph.vacKb i)
    · subst hB
      rw [(Record.vacAdd_readB ops C hm₂ hn₂).2] at hit
      obtain ⟨-, -, -, -, ⟨B, hB₂, hrd, -, -⟩⟩ := vac_readings C (K.wire N)
      apply (vacAdd_keys_lt r).2.2 _ hf
      rw [hrd, List.append_assoc, ← hB₂]
      rcases List.mem_append.mp hit with h | h
      · exact List.mem_append_right _ h
      · exact List.mem_append_left _ h
    · have e : (r.vacTrackY₁ ops i N fm fm₂).faces.getD f ([], [], 0) = r.faces.getD f ([], [], 0) := by
        rw [Record.vacTrackY₁_face ops hf hn₂, if_neg hB]
      rw [e] at hit
      exact (vacAdd_keys_lt r).2.2 _ hf _ hit
  have := r.vacKM_ge i
  simp only; omega

end Slots

end SymPlGH.Paper.Section14Record
