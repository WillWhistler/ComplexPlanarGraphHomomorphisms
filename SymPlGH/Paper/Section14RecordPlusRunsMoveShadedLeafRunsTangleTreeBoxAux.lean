module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleTreeBoxEndMap
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBoxSigns

/-!
# The auxiliary ends and the starts of a tree put into a box (Lemma 14.39(d), Lemma 14.22)

The letter of the target of the box at a place is the dual of the letter of the string of the item of `t` at that
place (`mapTreeWord_letter`): the target reads the dual of the string of the contour of `t`, and the items read the
strings of their nodes, place by place. So the marker of the box at the place of a letter of a listed readout of `t`
is auxiliary exactly when the letter is no colour letter, and starts its run exactly when the readout reads it as a
dual letter (`Record.boxMarker_signs`): the auxiliary ends and the starts are those of the old record
(`Record.TreeBox.aux`, `Record.TreeBox.start`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-- **Two lists of blocks of equal lengths over the same list**: a place of the first concatenation and the same place
of the second lie in the same block at the same place. -/
theorem flatMap_getD_blocks' {γ α β : Type} (A : γ → List α) (B : γ → List β) (x : α) (y : β) :
    ∀ (l : List γ), (∀ c ∈ l, (A c).length = (B c).length) → ∀ (j : ℕ), j < (l.flatMap A).length →
      ∃ c ∈ l, ∃ k, k < (A c).length ∧ (l.flatMap A).getD j x = (A c).getD k x ∧
        (l.flatMap B).getD j y = (B c).getD k y
  | [], _, j, h => by simp at h
  | c :: l, hAB, j, h => by
    have hc := hAB c List.mem_cons_self
    simp only [List.flatMap_cons, List.length_append] at h ⊢
    by_cases hj : j < (A c).length
    · refine ⟨c, List.mem_cons_self, j, hj, ?_, ?_⟩
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hj, ← List.getD_eq_getElem?_getD]
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [← hc]; exact hj),
          ← List.getD_eq_getElem?_getD]
    · obtain ⟨c', hc', k, hk, h1, h2⟩ := flatMap_getD_blocks' A B x y l
        (fun c' h' => hAB c' (List.mem_cons_of_mem _ h')) (j - (A c).length) (by omega)
      refine ⟨c', List.mem_cons_of_mem _ hc', k, hk, ?_, ?_⟩
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), ← List.getD_eq_getElem?_getD, h1]
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [← hc]; omega), ← hc,
          ← List.getD_eq_getElem?_getD, h2]

mutual
/-- **A readout leaf of a tree reads its node forwards.** -/
theorem RTree.zitems_readout : ∀ t : RTree, ∀ z ∈ t.zitems, z.1.side = none → z.2 = (z.1.node, false)
  | .equality cs => RForest.zitems_readout cs
  | .crossing key p inv c => by
    intro z hz hs
    simp only [RTree.zitems, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | hz | rfl
    · simp at hs
    · exact RTree.zitems_readout c z hz hs
    · simp at hs
  | .readout _ _ p _ => by intro z hz _; simp [RTree.zitems] at hz; subst hz; rfl
  | .corner _ => by intro z hz; simp [RTree.zitems] at hz

theorem RForest.zitems_readout : ∀ cs : RForest, ∀ z ∈ cs.zitems, z.1.side = none → z.2 = (z.1.node, false)
  | .nil => by intro z hz; simp [RForest.zitems] at hz
  | .cons t rest => by
    intro z hz hs
    rcases List.mem_append.mp hz with hz | hz
    · exact RTree.zitems_readout t z hz hs
    · exact RForest.zitems_readout rest z hz hs
end

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

theorem length_flatW_crossWord_tb (ws : WordProgram) (p : ℕ) (b : Bool) :
    (Cat.flatW (crossWord ws p b)).length = (Cat.flatW (ws.word p)).length := by
  unfold crossWord
  split
  · exact length_flatW_dualWord (Cat := Cat) _
  · rfl

/-- **The letters of the items of a tree and the letters of the string of its contour, place by place.** -/
theorem treeSlots_letters (r : Record) (t : RTree) {j : ℕ} (hj : j < (treeSlots Cat r t).length) :
    ∃ z ∈ t.zitems, ∃ k, k < Record.itemLen Cat r z.1.node ∧
      (treeSlots Cat r t).getD j (0, 0, 0) = (z.1.key, z.1.sideCode, k) ∧
      (Cat.flatW (itemsString r.program t.contour)).getD j (0, false) =
        (Cat.flatW (crossWord r.program z.2.1 z.2.2)).getD k (0, false) := by
  have hT : treeSlots Cat r t = t.zitems.flatMap fun z =>
      (List.range (Record.itemLen Cat r z.1.node)).map fun k => (z.1.key, z.1.sideCode, k) := by
    rw [treeSlots, ← RTree.zitems_fst, List.flatMap_map]
  have hS : Cat.flatW (itemsString r.program t.contour) =
      t.zitems.flatMap fun z => Cat.flatW (crossWord r.program z.2.1 z.2.2) := by
    rw [← RTree.zitems_snd, itemsString, List.flatMap_map]
    simp only [PlusCatalogue.flatW, List.flatMap_assoc]
  rw [hT] at hj ⊢
  rw [hS]
  obtain ⟨z, hz, k, hk, h1, h2⟩ := flatMap_getD_blocks'
    (fun z : RItem × (ℕ × Bool) => (List.range (Record.itemLen Cat r z.1.node)).map fun k => (z.1.key, z.1.sideCode, k))
    (fun z : RItem × (ℕ × Bool) => Cat.flatW (crossWord r.program z.2.1 z.2.2)) (0, 0, 0) (0, false) t.zitems
    (fun z hz => by
      simp only [List.length_map, List.length_range, Record.itemLen]
      rw [length_flatW_crossWord_tb, RTree.zitems_aligned t z hz]) j hj
  simp only [List.length_map, List.length_range] at hk
  refine ⟨z, hz, k, hk, ?_, h2⟩
  rw [h1, List.getD_eq_getElem?_getD]; simp [hk]

theorem length_flatW_itemsString (r : Record) (t : RTree) :
    (Cat.flatW (itemsString r.program t.contour)).length = (treeSlots Cat r t).length := by
  have hT : treeSlots Cat r t = t.zitems.flatMap fun z =>
      (List.range (Record.itemLen Cat r z.1.node)).map fun k => (z.1.key, z.1.sideCode, k) := by
    rw [treeSlots, ← RTree.zitems_fst, List.flatMap_map]
  have hS : Cat.flatW (itemsString r.program t.contour) =
      t.zitems.flatMap fun z => Cat.flatW (crossWord r.program z.2.1 z.2.2) := by
    rw [← RTree.zitems_snd, itemsString, List.flatMap_map]
    simp only [PlusCatalogue.flatW, List.flatMap_assoc]
  rw [hT, hS, List.length_flatMap, List.length_flatMap]
  congr 1
  refine List.map_congr_left fun z hz => ?_
  simp only [List.length_map, List.length_range, Record.itemLen]
  rw [length_flatW_crossWord_tb, RTree.zitems_aligned t z hz]

theorem getD_dualWord_flip (w : Word) {j : ℕ} (hj : j < w.length) :
    (WordNode.dualWord w).getD j (0, false) = ((w.getD (w.length - 1 - j) (0, false)).1,
      !(w.getD (w.length - 1 - j) (0, false)).2) := by
  unfold WordNode.dualWord
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by omega)]
  simp [List.getElem_reverse]

/-- **The letter of the target of the box at the place of a letter of a listed readout** is the dual of the letter of
the string of its node. -/
theorem mapTreeWord_letter {r : Record} {t : RTree} (hU : KeyedUnique t) {j : ℕ}
    (hj : j < (treeSlots Cat r t).length) {κ k p d : ℕ} (hs : tbSlot Cat r t j = (κ, 2, k))
    (hm : (κ, p, d) ∈ t.readoutsKND) :
    k < Record.itemLen Cat r p ∧ (Cat.flatW (mapTreeWord r.program t)).getD j (0, false) =
      (((Cat.flatW (r.program.word p)).getD k (0, false)).1, !((Cat.flatW (r.program.word p)).getD k (0, false)).2) := by
  set N := (treeSlots Cat r t).length
  have hN := length_flatW_itemsString (Cat := Cat) r t
  have hs' : (treeSlots Cat r t).getD (N - 1 - j) (0, 0, 0) = (κ, 2, k) := by
    rw [← hs, tbSlot, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_reverse (by omega)]
  obtain ⟨z, hz, k', hk', h1, h2⟩ := treeSlots_letters (Cat := Cat) r t (j := N - 1 - j) (by omega)
  rw [hs', Prod.mk.injEq, Prod.mk.injEq] at h1
  obtain ⟨hκ, hc, rfl⟩ := h1
  have hside : z.1.side = none := by
    rcases hzs : z.1.side with _ | b
    · rfl
    · cases b <;> simp [RItem.sideCode, hzs, nearSide, farSide] at hc
  have hz2 := RTree.zitems_readout t z hz hside
  have hit : z.1 ∈ t.ritems := by rw [← RTree.zitems_fst]; exact List.mem_map_of_mem hz
  obtain ⟨-, hr⟩ := RTree.ritems_itemKN t z.1 hit
  obtain ⟨d', hd'⟩ := hr hside
  rw [← hκ] at hd'
  obtain ⟨hp, -⟩ := hU.2.1 κ z.1.node d' p d hd' hm
  rw [hp] at hk'
  refine ⟨hk', ?_⟩
  rw [mapTreeWord_eq]
  have hfd : Cat.flatW (WordNode.dualWord (itemsString r.program t.contour)) =
      WordNode.dualWord (Cat.flatW (itemsString r.program t.contour)) := Cat.flatMap_wl_dualWord _
  rw [hfd, getD_dualWord_flip _ (by omega), hN, h2, hz2]
  simp only [crossWord, Bool.false_eq_true, ↓reduceIte, hp]

variable {r r' : Record} {t : RTree} {kf : ℕ → ℕ} {π : TPt → TPt}

namespace Record.TreeBox

variable (H : Record.TreeBox Cat K r r' t kf π)
include H

theorem legAux_eq : Record.legAux Cat K r' = Record.legAux Cat K r := by
  funext i j o; unfold Record.legAux Record.legLetter Record.legWords; rw [H.prog, H.exprs]

theorem legLeaving_eq : Record.legLeaving Cat K r' = Record.legLeaving Cat K r := by
  funext i j o; unfold Record.legLeaving Record.legWords; rw [H.prog, H.exprs]

theorem tbRunStarts_eq : Record.runStarts Cat K r' = Record.runStarts Cat K r := by
  funext i j o; unfold Record.runStarts; rw [H.legAux_eq, H.legLeaving_eq]

theorem tbMarkerAux_eq : Record.markerAux Cat K r' = Record.markerAux Cat K r := by
  funext e; unfold Record.markerAux; rw [H.legAux_eq]

/-- At an old face, the auxiliary ends and the starts are those of the old record. -/
theorem auxStart_old {f : ℕ} (hf : f < r.faces.length) (y : ℕ × ℕ) :
    (Record.AuxAt Cat K r' (.content f y) ↔ Record.AuxAt Cat K r (.content f y)) ∧
      (Record.StartAt Cat K r' (.content f y) ↔ Record.StartAt Cat K r (.content f y)) := by
  have hm : markers (Record.nodeTagged Cat K r' (Record.faceContent r' f)) =
      markers (Record.nodeTagged Cat K r (Record.faceContent r f)) := by rw [H.nodeTagged_eq, H.content f hf]
  have hfl : f < r'.faces.length := by rw [H.flen]; omega
  constructor
  · constructor
    · rintro (⟨f', y', he, -, e, hem, hy, ha⟩ | ⟨_, _, he, -⟩)
      · cases he; rw [hm] at hem; rw [H.tbMarkerAux_eq] at ha
        exact Or.inl ⟨f, y, rfl, hf, e, hem, hy, ha⟩
      · cases he
    · rintro (⟨f', y', he, -, e, hem, hy, ha⟩ | ⟨_, _, he, -⟩)
      · cases he; rw [← hm] at hem; rw [← H.tbMarkerAux_eq] at ha
        exact Or.inl ⟨f, y, rfl, hfl, e, hem, hy, ha⟩
      · cases he
  · constructor
    · rintro (⟨f', y', he, -, e, hem, hy, ha⟩ | ⟨_, _, he, -⟩)
      · cases he; rw [hm] at hem; rw [H.tbRunStarts_eq] at ha
        exact Or.inl ⟨f, y, rfl, hf, e, hem, hy, ha⟩
      · cases he
    · rintro (⟨f', y', he, -, e, hem, hy, ha⟩ | ⟨_, _, he, -⟩)
      · cases he; rw [← hm] at hem; rw [← H.tbRunStarts_eq] at ha
        exact Or.inl ⟨f, y, rfl, hfl, e, hem, hy, ha⟩
      · cases he

/-- At an old readout leaf, the auxiliary ends and the starts are those of the old record. -/
theorem auxStart_side {κ k : ℕ} (hκ : κ ∉ t.keys) :
    (Record.AuxAt Cat K r' (.side κ 2 k) ↔ Record.AuxAt Cat K r (.side κ 2 k)) ∧
      (Record.StartAt Cat K r' (.side κ 2 k) ↔ Record.StartAt Cat K r (.side κ 2 k)) := by
  have hR : ∀ p d, (κ, p, d) ∈ Record.readoutItems r' ↔ (κ, p, d) ∈ Record.readoutItems r := fun p d =>
    ⟨fun h => ((H.readNew κ p d).mp h).1, fun h => (H.readNew κ p d).mpr ⟨h, hκ⟩⟩
  have hA : Record.WSideAux Cat r' κ k ↔ Record.WSideAux Cat r κ k := by
    unfold Record.WSideAux
    simp only [hR, H.tbItemLen_eq, H.tbReadoutPairs_eq, H.prog]
  have hS : Record.WSideStart Cat r' κ k ↔ Record.WSideStart Cat r κ k := by
    unfold Record.WSideStart
    simp only [hR, H.tbItemLen_eq, H.tbReadoutPairs_eq, H.prog]
  unfold Record.AuxAt Record.StartAt
  constructor
  · constructor
    · rintro (⟨_, _, he, -⟩ | ⟨κ', k', he, h⟩)
      · cases he
      · cases he; exact Or.inr ⟨κ, k, rfl, hA.mp h⟩
    · rintro (⟨_, _, he, -⟩ | ⟨κ', k', he, h⟩)
      · cases he
      · cases he; exact Or.inr ⟨κ, k, rfl, hA.mpr h⟩
  · constructor
    · rintro (⟨_, _, he, -⟩ | ⟨κ', k', he, h⟩)
      · cases he
      · cases he; exact Or.inr ⟨κ, k, rfl, hS.mp h⟩
    · rintro (⟨_, _, he, -⟩ | ⟨κ', k', he, h⟩)
      · cases he
      · cases he; exact Or.inr ⟨κ, k, rfl, hS.mpr h⟩

/-- **At a marker of the box, the auxiliary end and the start are those of the letter of the listed readout taken
back.** -/
theorem auxStart_box (hinj : Cat.LettersApart) (htr : Cat.TransColour) (hE : Record.ExpOK Cat K r') {ta : List Item}
    (hlm : r'.exprLegs K (Record.faceContent r' r.faces.length) = some ([], ta))
    (hw : itemsWord r'.program ta = mapTreeWord r'.program t) {y : ℕ × ℕ}
    (ha : Record.WEnd Cat K r' (.content r.faces.length y)) (hn : ¬ tbNew Cat K r r' t (.content r.faces.length y)) :
    (Record.AuxAt Cat K r' (.content r.faces.length y) ↔
        Record.AuxAt Cat K r (tbBack Cat K r r' t kf (.content r.faces.length y))) ∧
      (Record.StartAt Cat K r' (.content r.faces.length y) ↔
        Record.StartAt Cat K r (tbBack Cat K r r' t kf (.content r.faces.length y))) := by
  obtain ⟨-, eh, heh, hyeh⟩ := ha
  obtain ⟨j, hj, hl⟩ : ∃ j, j < mapTreeLen Cat r.program t ∧ LinkedAt (tbW Cat r') (tbBox Cat K r r') 0 y
      ((tgtL (tbW Cat r') (tbBox Cat K r r') 0).getD j (0, 0)) := by
    by_contra hc; exact hn ⟨rfl, hc⟩
  obtain ⟨j', hj', hjj, hb⟩ := H.back_box_of_linked (kf := kf) hj hl
  rw [hb]
  have hyv : (TPt.e y).Valid (tbW Cat r') (tbBox Cat K r r') 0 := by
    show y ∈ endsAt _ _; rw [endsAt_zero]; exact ⟨eh, heh, hyeh⟩
  have hl' := Relation.EqvGen.trans _ _ _ hl hjj
  have hπ : π (.t j') = .e y := by
    rcases H.tangle.exact (H.tVal hj') hyv (by rw [H.tLetter]; exact Relation.EqvGen.symm _ _ hl') with h | h
    · cases h
    · exact h.symm
  obtain ⟨hlS, hsp⟩ := mapTreePart_slots (Cat := Cat) H.back t H.slotOK
  have hnone : mapTreePart Cat r.program t j' = none := by
    have hpj := H.pair j' hj'
    cases hp : mapTreePart Cat r.program t j' with
    | none => rfl
    | some j'' => rw [hp] at hpj; rw [hpj] at hπ; cases hπ
  obtain ⟨κ, p, d, hm, k, hs, hk, hnp⟩ := (hsp j' hj').2 hnone
  have hU := keyedUnique_tree t H.tkeys
  obtain ⟨-, hlet⟩ := mapTreeWord_letter (Cat := Cat) hU (by rw [hlS]; exact hj') hs hm
  set aold := (Cat.flatW (r.program.word p)).getD k (0, false) with haold
  have hflen : (Cat.flatW (itemsWord r'.program ta)).length = mapTreeLen Cat r.program t := by
    rw [hw, H.prog, mapTreeWord_eq]
    have := Cat.flatMap_wl_dualWord (itemsString r.program t.contour)
    simp only [PlusCatalogue.flatW] at this ⊢
    rw [this, length_dualWord']
    have := length_flatW_itemsString (Cat := Cat) r t
    simp only [PlusCatalogue.flatW] at this
    rw [this, hlS]
  have hbox : (Cat.flatW (itemsWord r'.program ta))[j']? = some (aold.1, !aold.2) := by
    rw [List.getElem?_eq_getElem (by omega), ← List.getD_eq_getElem _ (0, false) (by omega), hw, H.prog, hlet]
  have hsig : ∀ e ∈ markers (Record.nodeTagged Cat K r' (Record.faceContent r' r.faces.length)), y = (e.1, 0) →
      (Record.runStarts Cat K r' (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 = true ↔
        aold.2 = true ∧ Cat.isColour aold = false) ∧ Record.markerAux Cat K r' e = !Cat.isColour aold := by
    intro e he hye
    obtain ⟨h1, h2⟩ := Record.boxMarker_signs (Cat := Cat) hinj htr hE hlm H.tangle (by rw [H.tgt]; exact hj')
      hπ he hye hbox
    rw [isColour_flip] at h1 h2
    refine ⟨?_, h2⟩
    rw [h1]
    cases aold.2 <;> simp
  have hp' : ∀ p' d', (κ, p', d') ∈ Record.readoutItems r → p' = p := by
    intro p' d' h'
    have hκ : κ ∈ t.keys := RTree.readoutsKND_keys t _ hm
    exact (hU.2.1 κ p' d' p d (H.ownR κ p' d' h' hκ) hm).1
  have hmR : (κ, p, d) ∈ Record.readoutItems r := List.mem_flatMap.mpr ⟨t, H.tmem, hm⟩
  have hkf : k < (Cat.flatW (r.program.word p)).length := hk
  have hget : (Cat.flatW (r.program.word p))[k]? = some aold := by
    rw [haold, List.getD_eq_getElem _ _ hkf, List.getElem?_eq_getElem hkf]
  rw [show tbSlot Cat r t j' = (κ, 2, k) from hs]
  unfold Record.AuxAt Record.StartAt
  constructor
  · constructor
    · rintro (⟨f', y', he, -, e, hem, hy, hax⟩ | ⟨_, _, he, -⟩)
      · cases he
        have h2 := (hsig e hem hy).2
        rw [hax] at h2
        refine Or.inr ⟨κ, k, rfl, p, d, hmR, hk, hnp, aold, hget, ?_⟩
        cases hc : Cat.isColour aold <;> simp [hc] at h2 ⊢
      · cases he
    · rintro (⟨_, _, he, -⟩ | ⟨κ', k', he, p', d', h', hk', -, a', ha', hc'⟩)
      · cases he
      · cases he
        obtain rfl := hp' p' d' h'
        rw [hget, Option.some.injEq] at ha'
        subst ha'
        refine Or.inl ⟨r.faces.length, y, rfl, by rw [H.flen]; omega, eh, heh, hyeh, ?_⟩
        rw [(hsig eh heh hyeh).2, hc']; rfl
  · constructor
    · rintro (⟨f', y', he, -, e, hem, hy, hst⟩ | ⟨_, _, he, -⟩)
      · cases he
        obtain ⟨h2, h3⟩ := (hsig e hem hy).1.mp hst
        exact Or.inr ⟨κ, k, rfl, p, d, hmR, hk, hnp, aold, hget, h3, h2⟩
      · cases he
    · rintro (⟨_, _, he, -⟩ | ⟨κ', k', he, p', d', h', hk', -, a', ha', hc', h2'⟩)
      · cases he
      · cases he
        obtain rfl := hp' p' d' h'
        rw [hget, Option.some.injEq] at ha'
        subst ha'
        exact Or.inl ⟨r.faces.length, y, rfl, by rw [H.flen]; omega, eh, heh, hyeh,
          (hsig eh heh hyeh).1.mpr ⟨h2', hc'⟩⟩

end Record.TreeBox

end SymPlGH.Paper.Section14Record
