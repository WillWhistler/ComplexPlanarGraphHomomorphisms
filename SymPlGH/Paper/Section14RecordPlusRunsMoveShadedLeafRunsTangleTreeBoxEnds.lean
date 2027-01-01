module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleTreeBoxFwd

/-!
# The letters of a tree put into a box on the runs of their images (Lemma 14.39(d), Lemma 14.22)

Every letter and every end of the new record off the new runs lies on the run of the image of its letter taken back
(`Record.TreeBox.fwd_back`): a letter of the box at a place of its target through the far and the near side of the
crossing of the item at that place, a far letter of a crossing through the crossing. So a letter and an end whose
letters taken back lie on one run lie on one run (`Record.TreeBox.linkEnd`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}
variable {r r' : Record} {t : RTree} {kf : ℕ → ℕ} {π : TPt → TPt}

namespace Record.TreeBox

variable (H : Record.TreeBox Cat K r r' t kf π)
include H

theorem tbSlot_inj {j j' : ℕ} (hj : j < mapTreeLen Cat r.program t) (hj' : j' < mapTreeLen Cat r.program t)
    (h : tbSlot Cat r t j = tbSlot Cat r t j') : j = j' := by
  obtain ⟨hl, -⟩ := mapTreePart_slots (Cat := Cat) H.back t H.slotOK
  exact getD_inj_of_nodup (List.nodup_reverse.mpr (treeSlots_nodup t H.tkeys)) (0, 0, 0)
    (by simp [hl]; omega) (by simp [hl]; omega) h

/-- **The box letter of a place of its target lies on the run of its letter taken back and forward.** -/
theorem fwd_back_box {y : ℕ × ℕ} (hn : ¬ tbNew Cat K r r' t (.content r.faces.length y)) :
    Record.WLinked Cat K r' (.content r.faces.length y)
      (tbFwd t kf (tbBack Cat K r r' t kf (.content r.faces.length y))) := by
  have hex : ∃ j, j < mapTreeLen Cat r.program t ∧ LinkedAt (tbW Cat r') (tbBox Cat K r r') 0 y
      ((tgtL (tbW Cat r') (tbBox Cat K r r') 0).getD j (0, 0)) := by
    by_contra hc; exact hn ⟨rfl, hc⟩
  obtain ⟨j, hj, hl⟩ := hex
  have hex' : ∃ j, j < mapTreeLen Cat r.program t ∧ LinkedAt (tbW Cat r') (tbBox Cat K r r') 0
      (boxRep Cat K r r' y) ((tgtL (tbW Cat r') (tbBox Cat K r r') 0).getD j (0, 0)) :=
    ⟨j, hj, (boxRep_linked y).symm.trans _ _ _ hl⟩
  have hb : tbBack Cat K r r' t kf (.content r.faces.length y) =
      .side (tbSlot Cat r t (Classical.choose hex')).1 (tbSlot Cat r t (Classical.choose hex')).2.1
        (tbSlot Cat r t (Classical.choose hex')).2.2 := by
    simp only [tbBack, lt_irrefl, if_false, boxBackZ]
    rw [dif_pos hex']
  rw [hb]
  obtain ⟨hlt, hls⟩ := Classical.choose_spec hex'
  set j₀ := Classical.choose hex'
  obtain ⟨hl₀, -⟩ := mapTreePart_slots (Cat := Cat) H.back t H.slotOK
  obtain ⟨i, hi, k, hk, -, h2⟩ := boxSlots_treeSlots (Cat := Cat) r t kf
    (show j₀ < (boxSlots Cat r t kf).length by rw [length_boxSlots, hl₀]; exact hlt)
  have hslot : tbSlot Cat r t j₀ = ((tItem t i).key, (tItem t i).sideCode,
      Record.itemLen Cat r (tItem t i).node - 1 - k) := h2
  obtain ⟨j', hj', hs', hl'⟩ := H.fwd_item (i := i) (k := Record.itemLen Cat r (tItem t i).node - 1 - k) hi
    (by omega)
  have hjj : j' = j₀ := H.tbSlot_inj hj' hlt (by rw [hs', hslot])
  rw [hjj] at hl'
  rw [hslot]
  have hy : LinkedAt (tbW Cat r') (tbBox Cat K r r') 0 y ((tgtL (tbW Cat r') (tbBox Cat K r r') 0).getD j₀ (0, 0)) :=
    (boxRep_linked y).trans _ _ _ hls
  exact (linkedAt_wLinked (Cat := Cat) (K := K) (by rw [H.flen]; omega) hy).trans _ _ _
    (Relation.EqvGen.symm _ _ hl')

/-- **Every letter and every end of the new record off the new runs lies on the run of the image of its letter
taken back.** -/
theorem fwd_back {x : WPos} (hx : Record.WLetter Cat K r' x ∨ Record.WEnd Cat K r' x)
    (hn : ¬ tbNew Cat K r r' t x) : Record.WLinked Cat K r' x (tbFwd t kf (tbBack Cat K r r' t kf x)) := by
  match x, hx, hn with
  | .content f y, hx, hn =>
    have hf : f < r'.faces.length := by rcases hx with ⟨hf, -⟩ | ⟨hf, -⟩ <;> exact hf
    rw [H.flen] at hf
    by_cases hfm : f < r.faces.length
    · rw [H.tbBack_old hfm]; exact Relation.EqvGen.refl _
    · have hfe : f = r.faces.length := by omega
      subst hfe
      exact H.fwd_back_box hn
  | .side κ c k, hx, _ =>
    have hx' : (∃ p, (κ, p) ∈ Record.crossingItems r' ∧ c < 2 ∧ k < Record.itemLen Cat r' p) ∨
        (∃ p d, (κ, p, d) ∈ Record.readoutItems r' ∧ c = 2) := by
      rcases hx with hx | hx
      · simp only [Record.WLetter] at hx
        rcases hx with ⟨p, hp, hc, hk⟩ | ⟨p, d, hp, hc, -⟩
        · exact Or.inl ⟨p, hp, hc, hk⟩
        · exact Or.inr ⟨p, d, hp, hc⟩
      · simp only [Record.WEnd] at hx
        obtain ⟨p, d, hp, hc, -⟩ := hx; exact Or.inr ⟨p, d, hp, hc⟩
    rcases hx' with ⟨p, hp, hc, hk⟩ | ⟨p, d, hp, -⟩
    · rcases (H.crossNew κ p).mp hp with ⟨hp₀, hκt⟩ | ⟨i, hi, rfl, rfl⟩
      · have hnf : ¬ ∃ i, i < t.ritems.length ∧ kf i = κ := by
          rintro ⟨i, hi, rfl⟩; exact H.freshC i p hi hp₀
        rw [H.back_side_old hnf]
        simp only [tbFwd, if_neg hκt]
        exact Relation.EqvGen.refl _
      · rw [H.tbItemLen_eq] at hk
        have hkey : (tItem t i).key ∈ t.keys := RTree.ritems_key_mem t _ (tItem_mem hi)
        rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
        · rw [H.back_fresh_near hi]
          simp only [tbFwd, if_pos hkey, H.tIdx_item hi]
          exact Relation.EqvGen.refl _
        · rw [H.back_fresh_far hi]
          simp only [tbFwd, if_pos hkey, H.tIdx_item hi]
          have hj := H.fresh_join (i := i) (k := Record.itemLen Cat r (tItem t i).node - 1 - k) hi (by omega)
          rw [show Record.itemLen Cat r (tItem t i).node - 1 - (Record.itemLen Cat r (tItem t i).node - 1 - k) = k by
            omega] at hj
          exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hj)
    · obtain ⟨hp₀, hκt⟩ := (H.readNew κ p d).mp hp
      have hnf : ¬ ∃ i, i < t.ritems.length ∧ kf i = κ := by
        rintro ⟨i, hi, rfl⟩; exact H.freshR i p d hi hp₀
      rw [H.back_side_old hnf]
      simp only [tbFwd, if_neg hκt]
      exact Relation.EqvGen.refl _

/-- **A letter and an end whose letters taken back lie on one run lie on one run.** -/
theorem tbLinkEnd {x a : WPos} (hx : Record.WLetter Cat K r' x) (hxn : ¬ tbNew Cat K r r' t x)
    (ha : Record.WEnd Cat K r' a) (han : ¬ tbNew Cat K r r' t a)
    (h : Record.WLinked Cat K r (tbBack Cat K r r' t kf x) (tbBack Cat K r r' t kf a)) :
    Record.WLinked Cat K r' x a :=
  (H.fwd_back (Or.inl hx) hxn).trans _ _ _ ((H.linkFwd h).trans _ _ _
    (Relation.EqvGen.symm _ _ (H.fwd_back (Or.inr ha) han)))

end Record.TreeBox

end SymPlGH.Paper.Section14Record
