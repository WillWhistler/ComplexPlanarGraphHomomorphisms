module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleTreeBoxNew

/-!
# The ends of a tree put into a box (Lemma 14.39(d), Lemma 14.22)

The ends of the old record are taken to ends of the new one (`tbEndFwd`): a letter of the string of a listed readout
of `t` to the marker of the box that the place of the letter goes to, every other end to itself. The two maps are
inverse bijections between the old ends and the new ends off the new runs (`Record.TreeBox.wend`,
`Record.TreeBox.wend'`, `Record.TreeBox.fbEnd`, `Record.TreeBox.bfEnd`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

section Def

attribute [local instance] Classical.propDecidable

variable (Cat) (r : Record) (t : RTree) (π : TPt → TPt)

/-- **The ends of the old record taken to the new one** (see the head of the file). -/
def tbEndFwd : WPos → WPos
  | .side κ c k =>
    if h : ∃ j, j < mapTreeLen Cat r.program t ∧ tbSlot Cat r t j = (κ, c, k) ∧ ∃ x, π (.t j) = .e x then
      .content r.faces.length (Classical.choose (Classical.choose_spec h).2.2)
    else .side κ c k
  | .content f y => .content f y

end Def

variable {r r' : Record} {t : RTree} {kf : ℕ → ℕ} {π : TPt → TPt}

namespace Record.TreeBox

variable (H : Record.TreeBox Cat K r r' t kf π)
include H

theorem tVal {j : ℕ} (hj : j < mapTreeLen Cat r.program t) : (TPt.t j).Valid (tbW Cat r') (tbBox Cat K r r') 0 := by
  show j < _; rw [H.tgt]; exact hj

theorem tLetter (j : ℕ) : TPt.letter (tbW Cat r') (tbBox Cat K r r') 0 (.t j) =
    (tgtL (tbW Cat r') (tbBox Cat K r r') 0).getD j (0, 0) := rfl

/-- The box letter taken back from a letter on the run of the place `j`. -/
theorem back_box_of_linked {y : ℕ × ℕ} {j : ℕ} (hj : j < mapTreeLen Cat r.program t)
    (hl : LinkedAt (tbW Cat r') (tbBox Cat K r r') 0 y ((tgtL (tbW Cat r') (tbBox Cat K r r') 0).getD j (0, 0))) :
    ∃ j', j' < mapTreeLen Cat r.program t ∧
      LinkedAt (tbW Cat r') (tbBox Cat K r r') 0 ((tgtL (tbW Cat r') (tbBox Cat K r r') 0).getD j (0, 0))
        ((tgtL (tbW Cat r') (tbBox Cat K r r') 0).getD j' (0, 0)) ∧
      tbBack Cat K r r' t kf (.content r.faces.length y) =
        .side (tbSlot Cat r t j').1 (tbSlot Cat r t j').2.1 (tbSlot Cat r t j').2.2 := by
  have hex : ∃ j', j' < mapTreeLen Cat r.program t ∧ LinkedAt (tbW Cat r') (tbBox Cat K r r') 0
      (boxRep Cat K r r' y) ((tgtL (tbW Cat r') (tbBox Cat K r r') 0).getD j' (0, 0)) :=
    ⟨j, hj, (boxRep_linked y).symm.trans _ _ _ hl⟩
  obtain ⟨hlt, hls⟩ := Classical.choose_spec hex
  refine ⟨Classical.choose hex, hlt, hl.symm.trans _ _ _ ((boxRep_linked y).trans _ _ _ hls), ?_⟩
  simp only [tbBack, lt_irrefl, if_false, boxBackZ]
  rw [dif_pos hex]

/-- A place of the box whose place goes to a marker is the place of every target letter on the run of the marker. -/
theorem place_of_marker {j j' : ℕ} (hj : j < mapTreeLen Cat r.program t) (hj' : j' < mapTreeLen Cat r.program t)
    {x : ℕ × ℕ} (hx : π (.t j) = .e x)
    (hl : LinkedAt (tbW Cat r') (tbBox Cat K r r') 0 ((tgtL (tbW Cat r') (tbBox Cat K r r') 0).getD j (0, 0))
      ((tgtL (tbW Cat r') (tbBox Cat K r r') 0).getD j' (0, 0))) : j' = j := by
  rcases H.tangle.exact (H.tVal hj) (H.tVal hj') (by rw [H.tLetter, H.tLetter]; exact hl) with h | h
  · cases h; rfl
  · rw [hx] at h; cases h

/-- **A letter of the string of a listed readout of `t` is at a place of the box that goes to a marker.** -/
theorem tEnd_place {a : ℕ × ℕ × ℕ} (ha : TEnd Cat r t a) :
    ∃ j, j < mapTreeLen Cat r.program t ∧ tbSlot Cat r t j = a ∧ ∃ x, π (.t j) = .e x := by
  obtain ⟨κ, p, d, hm, k, rfl, hk, hn⟩ := ha
  have hit := (RTree.items_of_kn t).2 κ p d hm
  obtain ⟨i, hi, hie⟩ := idx_of_mem hit
  obtain ⟨j, hj, hs, -⟩ := H.slot_index hi (k := k) (by rw [hie]; exact hk)
  have hs' : tbSlot Cat r t j = (κ, 2, k) := by rw [hs, hie]; simp [RItem.sideCode, readSide]
  refine ⟨j, hj, hs', ?_⟩
  have hp := mapTreePart_of_tEnd (Cat := Cat) H.back H.slotOK H.tkeys hj
    (by rw [show (treeSlots Cat r t).reverse.getD j (0, 0, 0) = tbSlot Cat r t j from rfl, hs'];
        exact ⟨κ, p, d, hm, k, rfl, hk, hn⟩)
  have hpj := H.pair j hj
  rw [hp] at hpj
  exact hpj

theorem endFwd_spec {a : ℕ × ℕ × ℕ} {j : ℕ} (hj : j < mapTreeLen Cat r.program t) (hs : tbSlot Cat r t j = a)
    {x : ℕ × ℕ} (hx : π (.t j) = .e x) : tbEndFwd Cat r t π (.side a.1 a.2.1 a.2.2) = .content r.faces.length x := by
  have hex : ∃ j, j < mapTreeLen Cat r.program t ∧ tbSlot Cat r t j = (a.1, a.2.1, a.2.2) ∧ ∃ x, π (.t j) = .e x :=
    ⟨j, hj, hs, x, hx⟩
  simp only [tbEndFwd]
  rw [dif_pos hex]
  obtain ⟨hlt, hsl, -⟩ := Classical.choose_spec hex
  have hjj : Classical.choose hex = j := H.tbSlot_inj hlt hj (hsl.trans hs.symm)
  have h1 := Classical.choose_spec (Classical.choose_spec hex).2.2
  have h2 : π (.t (Classical.choose hex)) = .e x := hjj ▸ hx
  have h3 := h1.symm.trans h2
  injection h3 with h4
  rw [h4]

theorem endFwd_side_off {κ c k : ℕ} (hκ : κ ∉ t.keys) : tbEndFwd Cat r t π (.side κ c k) = .side κ c k := by
  simp only [tbEndFwd]
  rw [dif_neg]
  rintro ⟨j, hj, hs, -⟩
  obtain ⟨hl, -⟩ := mapTreePart_slots (Cat := Cat) H.back t H.slotOK
  obtain ⟨i, hi, k', -, -, h2⟩ := boxSlots_treeSlots (Cat := Cat) r t kf
    (show j < (boxSlots Cat r t kf).length by rw [length_boxSlots, hl]; exact hj)
  rw [show (treeSlots Cat r t).reverse.getD j (0, 0, 0) = tbSlot Cat r t j from rfl, hs] at h2
  simp only [Prod.mk.injEq] at h2
  exact hκ (h2.1 ▸ RTree.ritems_key_mem t _ (tItem_mem hi))

/-- **An old end is taken to a new end off the new runs.** -/
theorem tbWend {a : WPos} (ha : Record.WEnd Cat K r a) :
    Record.WEnd Cat K r' (tbEndFwd Cat r t π a) ∧ ¬ tbNew Cat K r r' t (tbEndFwd Cat r t π a) := by
  match a, ha with
  | .content f y, ⟨hf, hm⟩ =>
    refine ⟨⟨by rw [H.flen]; omega, ?_⟩, fun h => by have := h.1; omega⟩
    rw [H.nodeTagged_eq, H.content f hf]; exact hm
  | .side κ c k, ⟨p, d, hp, hc2, hk, hn⟩ =>
    subst hc2
    by_cases hκ : κ ∈ t.keys
    · have hkn := H.ownR κ p d hp hκ
      obtain ⟨j, hj, hs, x, hx⟩ := H.tEnd_place ⟨κ, p, d, hkn, k, rfl, hk, hn⟩
      rw [show WPos.side κ 2 k = .side (κ, 2, k).1 (κ, 2, k).2.1 (κ, 2, k).2.2 from rfl, H.endFwd_spec hj hs hx]
      have hv := H.tangle.valid _ (H.tVal hj)
      rw [hx] at hv
      refine ⟨⟨by rw [H.flen]; omega, (endsAt_zero _ x).mp hv⟩, fun hnw => hnw.2 ⟨j, hj, ?_⟩⟩
      have hl := H.tangle.link _ (H.tVal hj)
      rw [hx] at hl
      exact Relation.EqvGen.symm _ _ hl
    · rw [H.endFwd_side_off hκ]
      refine ⟨⟨p, d, (H.readNew κ p d).mpr ⟨hp, hκ⟩, rfl, by rw [H.tbItemLen_eq]; exact hk, ?_⟩, fun h => h.elim⟩
      rw [H.tbReadoutPairs_eq]; exact hn

/-- **A new end off the new runs is taken back to an old end.** -/
theorem tbWend' {a : WPos} (ha : Record.WEnd Cat K r' a) (hn : ¬ tbNew Cat K r r' t a) :
    Record.WEnd Cat K r (tbBack Cat K r r' t kf a) := by
  match a, ha, hn with
  | .content f y, ⟨hf, hm⟩, hn =>
    rw [H.flen] at hf
    by_cases hfm : f < r.faces.length
    · rw [H.tbBack_old hfm]
      refine ⟨hfm, ?_⟩
      rw [H.nodeTagged_eq, H.content f hfm] at hm; exact hm
    · have hfe : f = r.faces.length := by omega
      subst hfe
      obtain ⟨j, hj, hl⟩ : ∃ j, j < mapTreeLen Cat r.program t ∧ LinkedAt (tbW Cat r') (tbBox Cat K r r') 0 y
          ((tgtL (tbW Cat r') (tbBox Cat K r r') 0).getD j (0, 0)) := by
        by_contra hc; exact hn ⟨rfl, hc⟩
      obtain ⟨j', hj', hjj, hb⟩ := H.back_box_of_linked hj hl
      rw [hb]
      have hyv : (TPt.e y).Valid (tbW Cat r') (tbBox Cat K r r') 0 := by
        show y ∈ endsAt _ _; rw [endsAt_zero]; exact hm
      have hl' := Relation.EqvGen.trans _ _ _ hl hjj
      rcases H.tangle.exact (H.tVal hj') hyv (by rw [H.tLetter]; exact Relation.EqvGen.symm _ _ hl') with h | h
      · cases h
      · obtain ⟨-, hsp⟩ := mapTreePart_slots (Cat := Cat) H.back t H.slotOK
        have hpj := H.pair j' hj'
        cases hp : mapTreePart Cat r.program t j' with
        | some j'' => rw [hp] at hpj; rw [hpj] at h; cases h
        | none => exact tEnd_wEnd (K := K) H.tmem ((hsp j' hj').2 hp)
  | .side κ c k, ⟨p, d, hp, hc2, hk, hn'⟩, _ =>
    subst hc2
    obtain ⟨hp₀, hκt⟩ := (H.readNew κ p d).mp hp
    have hnf : ¬ ∃ i, i < t.ritems.length ∧ kf i = κ := by
      rintro ⟨i, hi, rfl⟩; exact H.freshR i p d hi hp₀
    rw [H.back_side_old hnf]
    refine ⟨p, d, hp₀, rfl, by rw [← H.tbItemLen_eq]; exact hk, ?_⟩
    rw [← H.tbReadoutPairs_eq]; exact hn'

/-- **An old end taken forward and back is itself.** -/
theorem fbEnd {a : WPos} (ha : Record.WEnd Cat K r a) :
    tbBack Cat K r r' t kf (tbEndFwd Cat r t π a) = a := by
  match a, ha with
  | .content f y, ⟨hf, _⟩ => exact H.tbBack_old hf y
  | .side κ c k, ⟨p, d, hp, hc2, hk, hn⟩ =>
    subst hc2
    by_cases hκ : κ ∈ t.keys
    · have hkn := H.ownR κ p d hp hκ
      obtain ⟨j, hj, hs, x, hx⟩ := H.tEnd_place ⟨κ, p, d, hkn, k, rfl, hk, hn⟩
      rw [show WPos.side κ 2 k = .side (κ, 2, k).1 (κ, 2, k).2.1 (κ, 2, k).2.2 from rfl, H.endFwd_spec hj hs hx]
      have hl : LinkedAt (tbW Cat r') (tbBox Cat K r r') 0 ((tgtL (tbW Cat r') (tbBox Cat K r r') 0).getD j (0, 0)) x := by
        have := H.tangle.link _ (H.tVal hj); rw [hx] at this; exact this
      obtain ⟨j', hj', hjj, hb⟩ := H.back_box_of_linked hj (Relation.EqvGen.symm _ _ hl)
      rw [hb, H.place_of_marker hj hj' hx hjj, hs]
    · have hnf : ¬ ∃ i, i < t.ritems.length ∧ kf i = κ := by
        rintro ⟨i, hi, rfl⟩; exact H.freshR i p d hi hp
      rw [H.endFwd_side_off hκ, H.back_side_old hnf]

/-- **A new end off the new runs taken back and forward is itself.** -/
theorem bfEnd {a : WPos} (ha : Record.WEnd Cat K r' a) (hn : ¬ tbNew Cat K r r' t a) :
    tbEndFwd Cat r t π (tbBack Cat K r r' t kf a) = a := by
  match a, ha, hn with
  | .content f y, ⟨hf, hm⟩, hn =>
    rw [H.flen] at hf
    by_cases hfm : f < r.faces.length
    · rw [H.tbBack_old hfm]; rfl
    · have hfe : f = r.faces.length := by omega
      subst hfe
      obtain ⟨j, hj, hl⟩ : ∃ j, j < mapTreeLen Cat r.program t ∧ LinkedAt (tbW Cat r') (tbBox Cat K r r') 0 y
          ((tgtL (tbW Cat r') (tbBox Cat K r r') 0).getD j (0, 0)) := by
        by_contra hc; exact hn ⟨rfl, hc⟩
      obtain ⟨j', hj', hjj, hb⟩ := H.back_box_of_linked hj hl
      rw [hb]
      have hyv : (TPt.e y).Valid (tbW Cat r') (tbBox Cat K r r') 0 := by
        show y ∈ endsAt _ _; rw [endsAt_zero]; exact hm
      have hl' := Relation.EqvGen.trans _ _ _ hl hjj
      rcases H.tangle.exact (H.tVal hj') hyv (by rw [H.tLetter]; exact Relation.EqvGen.symm _ _ hl') with h | h
      · cases h
      · exact H.endFwd_spec hj' rfl h.symm
  | .side κ c k, ⟨p, d, hp, hc2, hk, hn'⟩, _ =>
    subst hc2
    obtain ⟨hp₀, hκt⟩ := (H.readNew κ p d).mp hp
    have hnf : ¬ ∃ i, i < t.ritems.length ∧ kf i = κ := by
      rintro ⟨i, hi, rfl⟩; exact H.freshR i p d hi hp₀
    rw [H.back_side_old hnf, H.endFwd_side_off hκt]

end Record.TreeBox

end SymPlGH.Paper.Section14Record
