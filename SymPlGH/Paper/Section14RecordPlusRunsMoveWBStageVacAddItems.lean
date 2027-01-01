module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVacAddAbsent
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsRotFacts
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitOcc

/-!
# The items of the record after the addition (Theorem 14.10, Lemma 14.40)

The record after the addition reads the items of the record after the first rotation and the two sides of `kM`: its
near side last in the disk and its far side last in the face beyond (`Record.vacAdd_allItems`). So its item nodes are
those of the record after the first rotation and the node `pA` of `M` (`Record.vacAdd_itemNodes`), its items have
distinct keys and sides (`Record.vacAdd_keyed`), and its crossings and readout leaves lie on its program
(`Record.vacAdd_crossLt`, `Record.vacAdd_readLt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

/-- **A list with one entry replaced, through a map of lists**, when the new entry gives the old one and more. -/
theorem flatMap_set_perm_vac {α β : Type} (g : α → List β) (d : α) (l : List α) {i : ℕ} (hi : i < l.length) (a : α)
    (x : List β) (h' : g a = g (l.getD i d) ++ x) : ((l.set i a).flatMap g).Perm (l.flatMap g ++ x) := by
  have h : g a = g l[i] ++ x := by rw [h', List.getD_eq_getElem _ _ hi]
  have e1 : l.set i a = l.take i ++ a :: l.drop (i + 1) := by rw [List.set_eq_take_append_cons_drop, if_pos hi]
  have e2 : l = l.take i ++ l[i] :: l.drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i l]
    rw [List.drop_eq_getElem_cons hi]
  rw [e1]
  conv_rhs => rw [e2]
  simp only [List.flatMap_append, List.flatMap_cons, h, List.append_assoc]
  exact List.Perm.append_left _ (List.Perm.append_left _ List.perm_append_comm)

/-- A reading with one more item read last. -/
def vacAddLast (f : List ℕ × List (List RItem) × ℕ) (it : RItem) : List ℕ × List (List RItem) × ℕ :=
  (f.1, [it] :: f.2.1, f.2.2)

theorem faceReading_vacAddLast (f : List ℕ × List (List RItem) × ℕ) (it : RItem) :
    Record.faceReading (vacAddLast f it) = Record.faceReading f ++ [it] := by
  simp [Record.faceReading, vacAddLast]

section Items

variable (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  {r : Record} {i kb kz : ℕ} {ps : StripStack} (C : VacCtx K letters r i kb kz ps) {N : ℕ} {fm fm₂ : BVForm}

include C in
/-- **The items of the record after the addition**: those after the first rotation and the two sides of `kM`. -/
theorem Record.vacAdd_allItems (hm₂ : fm₂ ∈ r.forms)
    (hn₂ : fm₂.node = (r.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)).2.2) :
    (r.vacTrack₃ ops i N fm fm₂).allItems.Perm ((r.vacTrackY₁ ops i N fm fm₂).allItems ++ [r.vacNM i, r.vacMM i]) := by
  set s₂ := r.vacTrackY₁ ops i N fm fm₂ with hs₂
  set s₃ := r.vacTrack₃ ops i N fm fm₂ with hs₃
  have hfi : r.vacFaceIdx i < r.faces.length := C.site.fi_lt
  have hfj : r.vacFaceIdx (r.graph.vacKb i) < r.faces.length := C.site.fj_lt
  have hne : r.vacFaceIdx i ≠ r.vacFaceIdx (r.graph.vacKb i) := C.site.ne
  have hl₂ : s₂.faces.length = r.faces.length := Record.vacTrackY₁_length ops
  have hl₃ : s₃.faces.length = r.faces.length := Record.vacTrack₃_length ops
  have e : ∀ t : Record, t.allItems.Perm (t.faces.flatMap fun f => Record.faceReading f) := fun t =>
    flatMap_perm_pointwise _ _ (fun f => (faceReading_perm f).symm) t.faces
  set L₁ := s₂.faces.set (r.vacFaceIdx i) (vacAddLast (s₂.faces.getD (r.vacFaceIdx i) ([], [], 0)) (r.vacNM i))
    with hL₁
  set L₂ := L₁.set (r.vacFaceIdx (r.graph.vacKb i))
    (vacAddLast (s₂.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)) (r.vacMM i)) with hL₂
  have hlL₁ : L₁.length = s₂.faces.length := List.length_set ..
  have hlL₂ : L₂.length = s₂.faces.length := by rw [hL₂, List.length_set, hlL₁]
  have gD : L₂.getD (r.vacFaceIdx i) ([], [], 0) =
      vacAddLast (s₂.faces.getD (r.vacFaceIdx i) ([], [], 0)) (r.vacNM i) := by
    rw [hL₂, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne), hL₁,
      List.getElem?_set_self (by omega)]
    rfl
  have gB : L₂.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0) =
      vacAddLast (s₂.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)) (r.vacMM i) := by
    rw [hL₂, List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]; rfl
  have gO : ∀ k, k ≠ r.vacFaceIdx i → k ≠ r.vacFaceIdx (r.graph.vacKb i) →
      L₂.getD k ([], [], 0) = s₂.faces.getD k ([], [], 0) := by
    intro k h1 h2
    rw [hL₂, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h2), hL₁, List.getElem?_set_ne (Ne.symm h1),
      ← List.getD_eq_getElem?_getD]
  have h3 : (s₃.faces.flatMap fun f => Record.faceReading f).Perm (L₂.flatMap fun f => Record.faceReading f) := by
    refine flatMap_perm_of_getD _ ([], [], 0) _ _ (by rw [hl₃, hlL₂, hl₂]) fun k _ => ?_
    by_cases h1 : k = r.vacFaceIdx i
    · rw [h1, gD, faceReading_vacAddLast, Record.vacAdd_readD ops C, Record.vacAdd_faceD ops C]
    · by_cases h2 : k = r.vacFaceIdx (r.graph.vacKb i)
      · rw [h2, gB, faceReading_vacAddLast, (Record.vacAdd_readB ops C hm₂ hn₂).1]
      · rw [gO k h1 h2]
        by_cases hk : k < r.faces.length
        · obtain ⟨e3, e2⟩ := Record.vacAdd_faceOther ops C hk h1 h2 hn₂
          rw [e3, e2]
        · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
  have h4 : (L₂.flatMap fun f => Record.faceReading f).Perm
      ((s₂.faces.flatMap fun f => Record.faceReading f) ++ [r.vacNM i, r.vacMM i]) := by
    have p1 := flatMap_set_perm_vac (fun f => Record.faceReading f) ([], [], 0) L₁ (i := r.vacFaceIdx (r.graph.vacKb i))
      (by rw [hlL₁, hl₂]; exact hfj)
      (vacAddLast (s₂.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)) (r.vacMM i)) [r.vacMM i] (by
        rw [faceReading_vacAddLast, hL₁, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_set_ne hne])
    have p2 := flatMap_set_perm_vac (fun f => Record.faceReading f) ([], [], 0) s₂.faces (i := r.vacFaceIdx i)
      (by rw [hl₂]; exact hfi)
      (vacAddLast (s₂.faces.getD (r.vacFaceIdx i) ([], [], 0)) (r.vacNM i)) [r.vacNM i] (by
        rw [faceReading_vacAddLast])
    refine p1.trans ?_
    have := p2.append_right [r.vacMM i]
    simpa only [List.append_assoc, List.singleton_append] using this
  exact ((e s₃).trans (h3.trans h4)).trans ((e s₂).symm.append_right _)

include C in
/-- **The item nodes after the addition**: those after the first rotation and `pA`. -/
theorem Record.vacAdd_itemNodes (hm₂ : fm₂ ∈ r.forms)
    (hn₂ : fm₂.node = (r.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)).2.2) :
    ∀ x, x ∈ Record.itemNodes (r.vacTrack₃ ops i N fm fm₂) ↔
      x ∈ Record.itemNodes (r.vacTrackY₁ ops i N fm fm₂) ∨ x = r.program.length := by
  intro x
  have hp := Record.vacAdd_allItems ops C (N := N) (fm := fm) hm₂ hn₂
  unfold Record.itemNodes
  rw [Record.vacTrack₃_cross, Record.vacTrackY₁_cross, Record.vacTrack₃_reads, Record.vacTrackY₁_reads]
  simp only [List.mem_append, List.mem_map]
  constructor
  · rintro ((⟨it, hit, rfl⟩ | ⟨c, hc, rfl⟩) | h)
    · rcases List.mem_append.mp (hp.mem_iff.mp hit) with h | h
      · exact .inl (.inl (.inl ⟨it, h, rfl⟩))
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
        rcases h with rfl | rfl <;> exact .inr rfl
    · rcases hc with h | h
      · exact .inl (.inl (.inr ⟨c, h, rfl⟩))
      · simp only [List.mem_singleton] at h; subst h; exact .inr rfl
    · exact .inl (.inr h)
  · rintro (((⟨it, hit, rfl⟩ | ⟨c, hc, rfl⟩) | h) | rfl)
    · exact .inl (.inl ⟨it, hp.mem_iff.mpr (List.mem_append_left _ hit), rfl⟩)
    · exact .inl (.inr ⟨c, .inl hc, rfl⟩)
    · exact .inr h
    · exact .inl (.inr ⟨_, .inr (List.mem_singleton_self _), rfl⟩)

include C in
/-- The items after the first rotation have keys below the fresh key. -/
theorem Record.vacAdd_keyLt₂ (hm₂ : fm₂ ∈ r.forms)
    (hn₂ : fm₂.node = (r.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)).2.2) :
    ∀ it ∈ (r.vacTrackY₁ ops i N fm fm₂).allItems, it.key < r.vacFreshKey := by
  intro it hit
  obtain ⟨f, hf, hit⟩ := (mem_allItems_iff_getD _ _).mp hit
  rw [Record.vacTrackY₁_length] at hf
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

include C in
/-- **The items after the addition have distinct keys and sides.** -/
theorem Record.vacAdd_keyed (hm₂ : fm₂ ∈ r.forms)
    (hn₂ : fm₂.node = (r.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)).2.2)
    (hk : ((r.vacTrackY₁ ops i N fm fm₂).allItems.map RItem.vacPair).Nodup) :
    ((r.vacTrack₃ ops i N fm fm₂).allItems.map RItem.vacPair).Nodup := by
  refine ((Record.vacAdd_allItems ops C hm₂ hn₂).map _).nodup_iff.mpr ?_
  rw [List.map_append, List.nodup_append]
  have hge := r.vacKM_ge i
  refine ⟨hk, by simp [RItem.vacPair, Record.vacNM, Record.vacMM], ?_⟩
  intro a ha b hb hab
  obtain ⟨it, hit, rfl⟩ := List.mem_map.mp ha
  have hlt := Record.vacAdd_keyLt₂ ops C hm₂ hn₂ it hit
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.mem_nil_iff, or_false] at hb
  rcases hb with rfl | rfl <;>
  · simp only [RItem.vacPair, Record.vacNM, Record.vacMM, Prod.mk.injEq] at hab
    omega

include C in
theorem Record.vacAdd_crossLt (hlt : ∀ κ p, (κ, p) ∈ Record.crossingItems (r.vacTrackY₁ ops i N fm fm₂) →
      p < (r.vacTrackY₁ ops i N fm fm₂).program.length)
    (hfm : r.formOfNode (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 = some fm) (hL : fm.left = some N) :
    ∀ κ p, (κ, p) ∈ Record.crossingItems (r.vacTrack₃ ops i N fm fm₂) →
      p < (r.vacTrack₃ ops i N fm fm₂).program.length := by
  intro κ p h
  rw [Record.vacTrack₃_cross, List.mem_append] at h
  rcases h with h | h
  · have := hlt κ p (by rw [Record.vacTrackY₁_cross]; exact h)
    rwa [Record.vacTrackY₁_program] at this
  · simp only [List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    obtain ⟨h1, -⟩ := Record.vacAdd_words ops C (fm₂ := fm₂) hfm hL
    exact h1

theorem Record.vacAdd_readLt (hlt : ∀ κ p d, (κ, p, d) ∈ Record.readoutItems (r.vacTrackY₁ ops i N fm fm₂) →
      p < (r.vacTrackY₁ ops i N fm fm₂).program.length) :
    ∀ κ p d, (κ, p, d) ∈ Record.readoutItems (r.vacTrack₃ ops i N fm fm₂) →
      p < (r.vacTrack₃ ops i N fm fm₂).program.length := by
  intro κ p d h
  rw [Record.vacTrack₃_reads, ← Record.vacTrackY₁_reads ops r i N fm fm₂] at h
  have := hlt κ p d h
  rwa [Record.vacTrackY₁_program] at this

end Items

end SymPlGH.Paper.Section14Record
