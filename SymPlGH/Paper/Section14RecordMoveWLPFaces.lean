module

public import SymPlGH.Paper.Section14RecordMoveWLPItems

/-!
# The faces that a move does not touch (Lemma 14.23)

A face of a record whose darts all survive a move, whose entries the state after the move reads as before, and whose
items and content read as before, is matched by the face of the state after the move on the surviving darts
(`faceMatch_untouched`). The darts are enumerated by rank (`dartsOf_rank`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

theorem forall₂_imp_mem₂ {α β : Type} {P Q : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ P l l' → (∀ a b, a ∈ l → b ∈ l' → P a b → Q a b) →
      List.Forall₂ Q l l'
  | [], [], _, _ => List.Forall₂.nil
  | _ :: _, _ :: _, List.Forall₂.cons h hs, hq =>
    List.Forall₂.cons (hq _ _ List.mem_cons_self List.mem_cons_self h)
      (forall₂_imp_mem₂ hs fun a b ha hb => hq a b (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb))

section Rank

variable {Dt E : Type} {m m' : ℕ} (e : Dt ≃ Fin m) (e' : E ≃ Fin m') (flag : E ↪ Dt) (rank : ℕ → ℕ)
  (hrank : ∀ y, (e' y).val = rank (e (flag y))) (keep : ℕ → Bool)
  (hkeep : ∀ x, (∃ y, flag y = x) ↔ keep (e x) = true)

include hrank hkeep in
/-- **The surviving darts of a face, numbered by rank, are read through the enumeration after the move.** -/
theorem dartsOf_rank : ∀ l : List ℕ, (∀ i ∈ l, i < m ∧ keep i = true) →
    (dartsOf e' (l.map rank)).map flag = dartsOf e l
  | [], _ => rfl
  | i :: l, h => by
    obtain ⟨hi, hk⟩ := h i List.mem_cons_self
    have ih := dartsOf_rank l fun j hj => h j (List.mem_cons_of_mem _ hj)
    obtain ⟨y, hy⟩ := (hkeep (e.symm ⟨i, hi⟩)).2 (by simpa using hk)
    have hyr : (e' y).val = rank i := by rw [hrank, hy]; simp
    have hlt : rank i < m' := hyr ▸ (e' y).isLt
    have hsy : e'.symm ⟨rank i, hlt⟩ = y := by
      rw [Equiv.symm_apply_eq]; exact Fin.ext hyr.symm
    simp only [dartsOf, List.map_cons, List.filterMap_cons, dif_pos hlt, dif_pos hi, List.map_cons] at ih ⊢
    rw [hsy, hy, ih]

end Rank

/-- **A face that the move does not touch** is matched after the move on the surviving darts, numbered by rank. -/
theorem faceMatch_untouched {K : RecordKit} {r r' : Record} {nm nm' : Naming} {Dt E : Type} {m m' : ℕ}
    (e : Dt ≃ Fin m) (e' : E ≃ Fin m') (flag : E ↪ Dt) (rank : ℕ → ℕ)
    (hrank : ∀ y, (e' y).val = rank (e (flag y))) (keep : ℕ → Bool)
    (hkeep : ∀ x, (∃ y, flag y = x) ↔ keep (e x) = true)
    {entry : Dt → Dt → List SymPlGH.Decision.Even.Open.Item}
    {entry' : E → E → List SymPlGH.Decision.Even.Open.Item} {f : List ℕ × List (List RItem) × ℕ} {ds : List Dt}
    {R : List ℕ → ℂ} {reading : List SymPlGH.Decision.Even.Open.Item}
    {ltr : ℕ → Letter} (hf : FaceMatch K r nm e entry ltr f ds R reading) (hdarts : ∀ i ∈ f.1, i < m ∧ keep i = true)
    (hentry : ∀ y y', flag y ∈ ds → flag y' ∈ ds → entry' y y' = entry (flag y) (flag y'))
    (hlegs : ∀ its ∈ f.2.1, readingLegs r'.program nm' its = readingLegs r.program nm its)
    (hcont : contentMap K r' f.2.2 = contentMap K r f.2.2) :
    FaceMatch K r' nm' e' entry' ltr (f.1.map rank, f.2.1, f.2.2) (pullList flag ds) R reading := by
  obtain ⟨hent, j, t, hds, hrd, hR⟩ := hf
  set L := dartsOf e' (f.1.map rank) with hLdef
  have hLD : L.map flag = dartsOf e f.1 := dartsOf_rank e e' flag rank hrank keep hkeep f.1 hdarts
  have hmemL : ∀ y ∈ L, flag y ∈ ds := fun y hy => by
    rw [hds, List.mem_rotate, ← hLD]
    exact List.mem_map_of_mem hy
  have hread : readingLegs r'.program nm' (Record.faceReading (f.1.map rank, f.2.1, f.2.2)) =
      readingLegs r.program nm (Record.faceReading f) := by
    simp only [Record.faceReading, readingLegs_flatten, List.map_reverse]
    congr 2
    exact List.map_congr_left hlegs
  refine ⟨?_, j, t, ?_, ?_, ?_⟩
  · show List.Forall₂ _ (L.zip (L.rotate (L.length - 1))) f.2.1
    rw [← hLD, ← List.map_rotate, List.length_map, List.zip_map, List.forall₂_map_left_iff] at hent
    refine forall₂_imp_mem₂ hent fun ww its hww hits h => ?_
    have hw := List.of_mem_zip hww
    simp only [Prod.map_fst, Prod.map_snd] at h
    rw [hentry _ _ (hmemL _ hw.1) (hmemL _ (List.mem_rotate.mp hw.2)), h, hlegs its hits]
  · rw [hds, ← hLD, ← List.map_rotate, pullList_map]
  · rw [hrd, hread]
  · intro l hl
    rw [hread] at hl
    rw [hR l hl, hcont]

end SymPlGH.Paper.Section14Record
