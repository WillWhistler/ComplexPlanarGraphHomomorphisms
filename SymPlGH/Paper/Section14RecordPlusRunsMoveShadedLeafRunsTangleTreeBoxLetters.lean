module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleTreeBoxBack

/-!
# The letters of a tree put into a box (Lemma 14.39(d), Lemma 14.22)

Every letter of the new record off the new runs is taken back to a letter of the old record
(`Record.TreeBox.letterBack`): the letter of the items of `t` at a place of the box is a letter of the side of a
crossing or of the string of a readout leaf of `t` (`Record.TreeBox.slot_letter`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

mutual
/-- **An item of a tree is a side of one of its crossings or one of its readout leaves**, with its node. -/
theorem RTree.ritems_itemKN : ∀ (t : RTree), ∀ it ∈ t.ritems,
    (∀ b, it.side = some b → (it.key, it.node) ∈ t.crossingsKN) ∧
      (it.side = none → ∃ e, (it.key, it.node, e) ∈ t.readoutsKND)
  | .equality cs, it, h => RForest.ritems_itemKN cs it h
  | .crossing key p inv c, it, h => by
    simp only [RTree.ritems, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
    rcases h with rfl | h | rfl
    · exact ⟨fun _ _ => by simp [RTree.crossingsKN], fun h => by simp at h⟩
    · obtain ⟨h₁, h₂⟩ := RTree.ritems_itemKN c it h
      refine ⟨fun b hb => ?_, fun hb => ?_⟩
      · simp only [RTree.crossingsKN, List.mem_cons]; exact .inr (h₁ b hb)
      · obtain ⟨e, he⟩ := h₂ hb; exact ⟨e, by simpa [RTree.readoutsKND] using he⟩
    · exact ⟨fun _ _ => by simp [RTree.crossingsKN], fun h => by simp at h⟩
  | .readout key k p d, it, h => by
    simp only [RTree.ritems, List.mem_singleton] at h
    subst h
    exact ⟨fun _ h => by simp at h, fun _ => ⟨d, by simp [RTree.readoutsKND]⟩⟩
  | .corner _, it, h => by simp [RTree.ritems] at h

theorem RForest.ritems_itemKN : ∀ (cs : RForest), ∀ it ∈ (RTree.equality cs).ritems,
    (∀ b, it.side = some b → (it.key, it.node) ∈ (RTree.equality cs).crossingsKN) ∧
      (it.side = none → ∃ e, (it.key, it.node, e) ∈ (RTree.equality cs).readoutsKND)
  | .nil, it, h => by simp [RTree.ritems, RForest.ritems] at h
  | .cons t rest, it, h => by
    simp only [RTree.ritems, RForest.ritems, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨h₁, h₂⟩ := RTree.ritems_itemKN t it h
      refine ⟨fun b hb => ?_, fun hb => ?_⟩
      · simp [RTree.crossingsKN, RForest.crossingsKN, h₁ b hb]
      · obtain ⟨e, he⟩ := h₂ hb; exact ⟨e, by simp [RTree.readoutsKND, RForest.readoutsKND, he]⟩
    · obtain ⟨h₁, h₂⟩ := RForest.ritems_itemKN rest it (by simpa [RTree.ritems] using h)
      refine ⟨fun b hb => ?_, fun hb => ?_⟩
      · have := h₁ b hb
        simp only [RTree.crossingsKN] at this
        simp [RTree.crossingsKN, RForest.crossingsKN, this]
      · obtain ⟨e, he⟩ := h₂ hb
        simp only [RTree.readoutsKND] at he
        exact ⟨e, by simp [RTree.readoutsKND, RForest.readoutsKND, he]⟩
end

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

theorem tItem_mem {t : RTree} {i : ℕ} (hi : i < t.ritems.length) : tItem t i ∈ t.ritems := by
  unfold tItem; rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi

/-- **A letter of an item of a tree of a record is a letter of the diagram.** -/
theorem item_wLetter {r : Record} {t : RTree} (ht : t ∈ r.trees) {it : RItem} (hit : it ∈ t.ritems) {k : ℕ}
    (hk : k < Record.itemLen Cat r it.node) : Record.WLetter Cat K r (.side it.key it.sideCode k) := by
  obtain ⟨h₁, h₂⟩ := RTree.ritems_itemKN t it hit
  rcases hs : it.side with _ | b
  · obtain ⟨e, he⟩ := h₂ hs
    refine Or.inr ⟨it.node, e, List.mem_flatMap.mpr ⟨t, ht, he⟩, ?_, hk⟩
    simp [RItem.sideCode, hs, readSide]
  · refine Or.inl ⟨it.node, List.mem_flatMap.mpr ⟨t, ht, h₁ b hs⟩, ?_, hk⟩
    cases b <;> simp [RItem.sideCode, hs, nearSide, farSide]

variable {r r' : Record} {t : RTree} {kf : ℕ → ℕ} {π : TPt → TPt}

namespace Record.TreeBox

variable (H : Record.TreeBox Cat K r r' t kf π)
include H

theorem slot_letter {j : ℕ} (hj : j < mapTreeLen Cat r.program t) :
    Record.WLetter Cat K r (.side (tbSlot Cat r t j).1 (tbSlot Cat r t j).2.1 (tbSlot Cat r t j).2.2) := by
  obtain ⟨hl, -⟩ := mapTreePart_slots (Cat := Cat) H.back t H.slotOK
  obtain ⟨i, hi, k, hk, -, h2⟩ := boxSlots_treeSlots (Cat := Cat) r t kf
    (show j < (boxSlots Cat r t kf).length by rw [length_boxSlots, hl]; exact hj)
  rw [tbSlot, h2]
  exact item_wLetter H.tmem (tItem_mem hi) (show Record.itemLen Cat r (tItem t i).node - 1 - k < _ by omega)

/-- **Every letter of the new record off the new runs is taken back to a letter of the old record.** -/
theorem letterBack {x : WPos} (hx : Record.WLetter Cat K r' x) (hn : ¬ tbNew Cat K r r' t x) :
    Record.WLetter Cat K r (tbBack Cat K r r' t kf x) := by
  match x, hx, hn with
  | .content f y, ⟨hf, hy⟩, hn =>
    rw [H.flen] at hf
    by_cases hfm : f < r.faces.length
    · rw [H.tbBack_old hfm]
      refine ⟨hfm, ?_⟩
      rw [H.prog, H.nodeTagged_eq, H.content f hfm] at hy
      exact hy
    · have hfe : f = r.faces.length := by omega
      subst hfe
      have hex : ∃ j, j < mapTreeLen Cat r.program t ∧ LinkedAt (tbW Cat r') (tbBox Cat K r r') 0 y
          ((tgtL (tbW Cat r') (tbBox Cat K r r') 0).getD j (0, 0)) := by
        by_contra hc; exact hn ⟨rfl, hc⟩
      obtain ⟨j, hj, hl⟩ := hex
      have hex' : ∃ j, j < mapTreeLen Cat r.program t ∧ LinkedAt (tbW Cat r') (tbBox Cat K r r') 0
          (boxRep Cat K r r' y) ((tgtL (tbW Cat r') (tbBox Cat K r r') 0).getD j (0, 0)) :=
        ⟨j, hj, (boxRep_linked y).symm.trans _ _ _ hl⟩
      simp only [tbBack, lt_irrefl, if_false, boxBackZ]
      rw [dif_pos hex']
      exact H.slot_letter (Classical.choose_spec hex').1
  | .side κ c k, hx, _ =>
    rcases hx with ⟨p, hp, hc, hk⟩ | ⟨p, d, hp, rfl, hk⟩
    · rcases (H.crossNew κ p).mp hp with ⟨hp₀, -⟩ | ⟨i, hi, rfl, rfl⟩
      · have hnf : ¬ ∃ i, i < t.ritems.length ∧ kf i = κ := by
          rintro ⟨i, hi, rfl⟩; exact H.freshC i p hi hp₀
        rw [H.back_side_old hnf]
        rw [H.tbItemLen_eq] at hk
        exact Or.inl ⟨p, hp₀, hc, hk⟩
      · rw [H.tbItemLen_eq] at hk
        rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
        · rw [H.back_fresh_near hi]
          exact item_wLetter H.tmem (tItem_mem hi) hk
        · rw [H.back_fresh_far hi]
          exact item_wLetter H.tmem (tItem_mem hi) (by omega)
    · obtain ⟨hp₀, -⟩ := (H.readNew κ p d).mp hp
      have hnf : ¬ ∃ i, i < t.ritems.length ∧ kf i = κ := by
        rintro ⟨i, hi, rfl⟩; exact H.freshR i p d hi hp₀
      rw [H.back_side_old hnf]
      rw [H.tbItemLen_eq] at hk
      exact Or.inr ⟨p, d, hp₀, rfl, hk⟩

end Record.TreeBox

end SymPlGH.Paper.Section14Record
