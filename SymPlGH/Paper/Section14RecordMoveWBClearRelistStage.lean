module

public import SymPlGH.Paper.Section14RecordMoveWBClearRelist

/-!
# A face listed from another dart keeps the invariants between the stages (proof of Theorem 14.10, `Clearing`)

The record with the face `fi` listed from its `j`-th dart (`Record.relistPlain`) keeps the invariants between the
stages (`relistPlain_stageInv`), and its forms are sound with a form for every face but the relisted one
(`relistPlain_formsSoundOff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

theorem perm_set_of_perm {α β : Type} (g : α → List β) (L : List α) {i : ℕ} (hi : i < L.length) (y : α)
    (hy : (g y).Perm (g L[i])) : ((L.set i y).flatMap g).Perm (L.flatMap g) := by
  have h := relist_flatMap_set_perm g L hi y
  exact (List.perm_append_right_iff _).mp (h.trans (List.Perm.append_left _ hy))

section Stage

variable {K : RecordKit} {letters : List ℕ} {r : Record} {fi j : ℕ}
  (hS : StageInv K letters r) (hK : K.DetachedLocal) (hfi : fi < r.faces.length)
  (hj : j ≤ (r.faceGet fi).2.1.length)

include hS hfi in
theorem relist_content_lt : (r.faceGet fi).2.2 < r.exprs.length := by
  obtain ⟨its, hl, -⟩ := hS.contentItems _ (faceGet_mem hfi)
  exact lt_of_exprLegs_some hl

include hS hK in
theorem relist_old_value {i : ℕ} (hi : i < r.exprs.length) : nodeValue K (r.relistPlain fi j) i = nodeValue K r i :=
  nodeValue_extend hK relistPlain_extends hS.backward hS.exprsBelow i hi

include hS hK in
theorem relist_old_legs {i : ℕ} (hi : i < r.exprs.length) :
    (r.relistPlain fi j).exprLegs K i = r.exprLegs K i :=
  exprLegs_extend hK relistPlain_extends hS.backward hS.exprsBelow (itemsOn_of_wellTyped hS.typed) i hi

theorem relist_new_value_gen (K : RecordKit) :
    nodeValue K (r.relistPlain fi j) r.exprs.length =
      NVal.rotateOut (r.relistLetters fi j) (nodeValue K r (r.faceGet fi).2.2) := by
  rw [relistPlain_nodeValue]
  have h := nodeValue_pushExprs_mid K r [] (r.relistNode fi j) []
  simp only [List.nil_append, List.length_nil, Nat.add_zero] at h
  rw [h]
  rfl

include hS hfi hj in
/-- The target of the old content, item block by item block, and of the new one. -/
theorem relist_tgts :
    (nodeValue K r (r.faceGet fi).2.2).tgt =
        (r.relistFront fi j).flatMap r.itemWord ++ (r.relistBack fi j).flatMap r.itemWord ∧
      (nodeValue K (r.relistPlain fi j) r.exprs.length).tgt =
        (r.relistBack fi j).flatMap r.itemWord ++ (r.relistFront fi j).flatMap r.itemWord := by
  have h1 : (nodeValue K r (r.faceGet fi).2.2).tgt =
      (r.relistFront fi j).flatMap r.itemWord ++ (r.relistBack fi j).flatMap r.itemWord := by
    rw [hS.contentWord _ (faceGet_mem hfi), relist_reading hj, List.flatMap_append]
  refine ⟨h1, ?_⟩
  rw [relist_new_value_gen, NVal.rotateOut]
  simp only
  rw [h1, Record.relistLetters, List.drop_left, List.take_left]

include hfi in
theorem relist_allItems_perm : (r.relistPlain fi j).allItems.Perm r.allItems := by
  unfold Record.allItems
  rw [relistPlain_faces]
  refine perm_set_of_perm _ _ hfi _ ?_
  rw [← faceGet_eq hfi]
  simp only [Record.relistFace]
  exact (List.rotate_perm _ _).flatten

include hS hfi in
theorem relist_mem_faces_old {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ (r.relistPlain fi j).faces)
    (hne : f ≠ r.relistFace fi j r.exprs.length) : f ∈ r.faces ∧ f.2.2 ≠ (r.faceGet fi).2.2 := by
  rcases mem_relistPlain_faces hf with h | ⟨i, hi, hne', rfl⟩
  · exact absurd h hne
  · refine ⟨List.getElem_mem hi, fun e => hne' ?_⟩
    have hnd := hS.contentsFree.1
    rw [faceGet_eq hfi] at e
    have h' : (r.faces.map fun f => f.2.2)[i]'(by simpa using hi) =
        (r.faces.map fun f => f.2.2)[fi]'(by simpa using hfi) := by simp [e]
    exact (List.Nodup.getElem_inj_iff hnd).mp h'

include hS in
theorem relist_contents_lt : ∀ f ∈ r.faces, f.2.2 < r.exprs.length := by
  intro f hf
  obtain ⟨its, hl, -⟩ := hS.contentItems _ hf
  exact lt_of_exprLegs_some hl

theorem relist_argRefs :
    (r.relistPlain fi j).exprs.flatMap ENode.argRefs = r.exprs.flatMap ENode.argRefs ++ [(r.faceGet fi).2.2] := by
  rw [relistPlain_exprs, List.flatMap_append]; rfl

theorem relist_mapRefs :
    (r.relistPlain fi j).exprs.flatMap ENode.mapRefs = r.exprs.flatMap ENode.mapRefs := by
  rw [relistPlain_exprs, List.flatMap_append]; simp [Record.relistNode, ENode.mapRefs]

theorem relist_refs :
    (r.relistPlain fi j).exprs.flatMap ENode.refs = r.exprs.flatMap ENode.refs ++ [(r.faceGet fi).2.2] := by
  rw [relistPlain_exprs, List.flatMap_append]; rfl

include hS in
theorem relist_below_old {u : ℕ} (hu : u < r.exprs.length) :
    (r.relistPlain fi j).below ((r.relistPlain fi j).exprs.length + 1) u = r.below (r.exprs.length + 1) u := by
  rw [below_append_eq relistPlain_exprs hS.exprBackward _ u hu,
    below_fuel_eq hS.exprBackward u ((r.relistPlain fi j).exprs.length + 1) (r.exprs.length + 1)
      (by rw [relistPlain_length]; omega) (by omega)]

include hS hfi in
theorem relist_below_new :
    (r.relistPlain fi j).below ((r.relistPlain fi j).exprs.length + 1) r.exprs.length =
      r.exprs.length :: r.below (r.exprs.length + 1) (r.faceGet fi).2.2 := by
  have hc := relist_content_lt hS hfi
  have hg : (r.relistPlain fi j).exprs[r.exprs.length]? = some (r.relistNode fi j) := by
    rw [relistPlain_exprs]; simp
  rw [relistPlain_length, show r.exprs.length + 1 + 1 = (r.exprs.length + 1) + 1 from rfl, relist_below_getD hg]
  simp only [Record.relistNode, ENode.refs, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  congr 1
  rw [below_append_eq relistPlain_exprs hS.exprBackward _ _ hc,
    below_fuel_eq hS.exprBackward _ (r.exprs.length + 1) (r.exprs.length + 1) (by omega) (by omega)]

include hS hK hfi hj in
/-- **The relisted record keeps the invariants between the stages.** -/
theorem relistPlain_stageInv : StageInv K letters (r.relistPlain fi j) := by
  have hc := relist_content_lt hS hfi
  have hmem := faceGet_mem hfi
  obtain ⟨TA, TB, hl, hlen, hne, hon, hwA, hwB, itsA, itsB, rfl, rfl, hFA, hFB⟩ := relistPlain_split hS hfi hj
  have hnl := relistPlain_newLegs hS hK hl hlen hne
  obtain ⟨htc, htn⟩ := relist_tgts hS hfi hj
  have hext : r.Extends (r.relistPlain fi j) := relistPlain_extends
  have hO : OldExprs K r := ⟨hS.backward, hS.exprsBelow, hS.typed, hK⟩
  have hlenE := relistPlain_length (r := r) (fi := fi) (j := j)
  set n := r.exprs.length with hndef
  have hcfree : (r.faceGet fi).2.2 ∉ r.exprs.flatMap ENode.refs := hS.contentsFree.2 _ hmem
  have hperm := relist_allItems_perm (j := j) hfi
  -- the contents
  have hcont : ((r.relistPlain fi j).faces.map fun f => f.2.2) = (r.faces.map fun f => f.2.2).set fi n := by
    rw [relistPlain_faces, List.map_set]; rfl
  have hfaces_cases : ∀ f ∈ (r.relistPlain fi j).faces,
      f = r.relistFace fi j n ∨ (f ∈ r.faces ∧ f.2.2 ≠ (r.faceGet fi).2.2) := by
    intro f hf
    by_cases h : f = r.relistFace fi j n
    · exact Or.inl h
    · exact Or.inr (relist_mem_faces_old hS hfi hf h)
  have hclt := relist_contents_lt hS
  refine
    { backward := hS.backward
      treesBelow := hS.treesBelow
      fit := hS.fit
      keyed := ?_
      typed := ?_
      exprsBelow := ?_
      exprLinear := ?_
      exprBackward := ?_
      contentsFree := ?_
      contentItems := ?_
      stretchesKeyed := hS.stretchesKeyed
      facesNodup := ?_
      keysNodup := hS.keysNodup
      wordsNonempty := hS.wordsNonempty
      formItems := ?_
      mapsFree := ?_
      formsNodup := ?_
      formsInBanks := fun fm hfm => hS.formsInBanks fm (List.mem_of_mem_filter hfm)
      formsGen := ?_
      exprTyped := ?_
      entriesStart := ?_
      fixedArity := ?_
      programOn := hS.programOn
      itemsOfTrees := fun it hit => hS.itemsOfTrees it (hperm.subset hit)
      vertexLeaves := hS.vertexLeaves
      stretchesShaded := hS.stretchesShaded
      contentLetters := ?_
      belowSep := ?_
      contentWord := ?_ }
  · -- keyed
    obtain ⟨h1, h2⟩ := hS.keyed
    exact ⟨(hperm.map _).nodup_iff.mpr h1, fun i hi => h2 i (hperm.subset hi)⟩
  · -- typed
    refine wellTyped_extend hO hext fun i hi hi' => ?_
    have hi : i = n := by rw [hlenE] at hi'; omega
    subst hi
    obtain ⟨src, tgt, he, hs, ht, hon'⟩ := hS.typed (r.faceGet fi).2.2 hc
    rw [hl] at he; cases he
    refine ⟨[], (itsB.flatten ++ itsA.flatten), hnl, ?_, ?_, ?_⟩
    · rw [relist_new_value_gen]; exact hs
    · rw [htn, ← hwA, ← hwB, itemsWord_app]; rfl
    · intro it hit
      simp only [List.nil_append, List.mem_append] at hit
      exact hon it (List.mem_append.mpr hit.symm)
  · -- exprsBelow
    intro e he
    rw [relistPlain_exprs] at he
    rcases List.mem_append.mp he with he | he
    · exact hS.exprsBelow e he
    · rw [List.mem_singleton] at he; subst he; trivial
  · -- exprLinear
    intro x
    rw [relist_argRefs, relist_mapRefs, List.count_append]
    refine ⟨?_, (hS.exprLinear x).2⟩
    have h0 : (r.exprs.flatMap ENode.argRefs).count (r.faceGet fi).2.2 = 0 :=
      List.count_eq_zero.mpr fun h => hcfree (List.mem_flatMap.mpr (by
        obtain ⟨e, he, h⟩ := List.mem_flatMap.mp h; exact ⟨e, he, argRefs_sub_refs e _ h⟩))
    have h1 := (hS.exprLinear x).1
    simp only [List.count_cons, List.count_nil, beq_iff_eq]
    split
    · rename_i hx; rw [← hx, h0]
    · omega
  · -- exprBackward
    refine exprsBackward_extend hext hS.exprBackward fun i hi hi' c' hc' => ?_
    have hi'' : i = n := by rw [hlenE] at hi; omega
    subst hi''
    have : (r.relistPlain fi j).exprs[n] = r.relistNode fi j := by simp [relistPlain_exprs, hndef]
    rw [this] at hc'
    simp only [Record.relistNode, ENode.refs, List.mem_singleton] at hc'
    rw [hc']; exact hc
  · -- contentsFree
    refine ⟨?_, fun f hf => ?_⟩
    · rw [hcont]
      exact hS.contentsFree.1.set fun h => by
        obtain ⟨f, hf, e⟩ := List.mem_map.mp h; have := hclt f hf; omega
    · rw [relist_refs]
      intro h
      rcases List.mem_append.mp h with h | h
      · rcases hfaces_cases f hf with rfl | ⟨hf', -⟩
        · obtain ⟨e, he, hc'⟩ := List.mem_flatMap.mp h
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
          have := hS.exprBackward i hi _ hc'
          simp only [Record.relistFace] at this; omega
        · exact hS.contentsFree.2 f hf' h
      · rw [List.mem_singleton] at h
        rcases hfaces_cases f hf with rfl | ⟨-, hne'⟩
        · simp [Record.relistFace] at h; omega
        · exact hne' h
  · -- contentItems
    intro f hf
    rcases hfaces_cases f hf with rfl | ⟨hf', -⟩
    · refine ⟨itsB ++ itsA, by rw [List.flatten_append]; exact hnl, ?_⟩
      rw [relist_reading' hj]
      exact List.rel_append hFB hFA
    · obtain ⟨its, hl', hF'⟩ := hS.contentItems f hf'
      exact ⟨its, by rw [relist_old_legs hS hK (hclt f hf'), hl'], hF'⟩
  · -- facesNodup
    obtain ⟨h1, h2, h3⟩ := hS.facesNodup
    have hp : ((r.relistPlain fi j).faces.flatMap Prod.fst).Perm (r.faces.flatMap Prod.fst) := by
      rw [relistPlain_faces]
      refine perm_set_of_perm _ _ hfi _ ?_
      rw [← faceGet_eq hfi]; exact List.rotate_perm _ _
    refine ⟨hp.nodup_iff.mpr h1, fun f hf i hi => ?_, fun f hf => ?_⟩
    · rcases hfaces_cases f hf with rfl | ⟨hf', -⟩
      · exact h2 _ hmem i (List.mem_rotate.mp hi)
      · exact h2 f hf' i hi
    · rcases hfaces_cases f hf with rfl | ⟨hf', -⟩
      · simp only [Record.relistFace, List.length_rotate]; exact h3 _ hmem
      · exact h3 f hf'
  · -- formItems
    intro fm hfm
    have hfm' := List.mem_of_mem_filter hfm
    obtain ⟨src, tgt, h1, h2⟩ := hS.formItems fm hfm'
    obtain ⟨n1, n2⟩ := form_lt' hS hfm'
    exact ⟨src, tgt, by rw [relist_old_legs hS hK n1, h1], by rw [relist_old_legs hS hK n2, h2]⟩
  · -- mapsFree
    intro fm hfm
    have hfm' := List.mem_of_mem_filter hfm
    obtain ⟨h1, h2, h3⟩ := hS.mapsFree fm hfm'
    obtain ⟨n1, n2⟩ := form_lt' hS hfm'
    refine ⟨?_, ?_, fun f hf => ?_⟩
    · rw [relist_argRefs]
      intro h
      rcases List.mem_append.mp h with h | h
      · exact h1 h
      · exact h3 _ hmem (List.mem_singleton.mp h)
    · rw [relist_mapRefs]
      intro h
      obtain ⟨b, hb⟩ := h2 h
      refine ⟨b, ?_⟩
      rw [relistPlain_exprs, List.getElem?_append_left n1, hb]
    · rcases hfaces_cases f hf with rfl | ⟨hf', -⟩
      · simp only [Record.relistFace]; omega
      · exact h3 f hf'
  · -- formsNodup
    obtain ⟨h1, h2⟩ := hS.formsNodup
    exact ⟨h1.sublist ((List.filter_sublist).map _), h2.sublist ((List.filter_sublist).map _)⟩
  · -- formsGen
    intro fm hfm
    have hfm' := List.mem_of_mem_filter hfm
    rw [relist_old_value hS hK (form_lt' hS hfm').2]
    exact hS.formsGen fm hfm'
  · -- exprTyped
    refine exprTyped_extend_of hO hext hS.exprTyped hS.exprBackward fun i hi hi' => ?_
    have hi'' : i = n := by rw [hlenE] at hi; omega
    subst hi''
    have : (r.relistPlain fi j).exprs[n] = r.relistNode fi j := by simp [relistPlain_exprs, hndef]
    simp only [this, Record.relistNode]
    rw [relist_old_value hS hK hc]
    obtain ⟨src, tgt, he, hs, -, -⟩ := hS.typed (r.faceGet fi).2.2 hc
    rw [hl] at he; cases he
    exact hs.symm
  · -- entriesStart
    intro f hf a ha
    rcases hfaces_cases f hf with rfl | ⟨hf', -⟩
    · simp only [Record.relistFace] at ha
      rw [zip_rotate (by rw [(hS.facesNodup.2.2 _ hmem)]), List.mem_rotate] at ha
      exact hS.entriesStart _ hmem a ha
    · exact hS.entriesStart f hf' a ha
  · -- fixedArity
    intro e he
    rw [relistPlain_exprs] at he
    rcases List.mem_append.mp he with he | he
    · exact hS.fixedArity e he
    · rw [List.mem_singleton] at he; subst he; trivial
  · -- contentLetters
    intro f hf
    rcases hfaces_cases f hf with rfl | ⟨hf', -⟩
    · rw [show (r.relistFace fi j n).2.2 = n from rfl, htn, relist_reading' hj]
      simp only [List.map_append, List.flatMap_append, List.map_flatMap]
      rfl
    · rw [relist_old_value hS hK (hclt f hf')]
      exact hS.contentLetters f hf'
  · -- belowSep
    obtain ⟨s1, s2, s3⟩ := hS.belowSep
    have hlt : ∀ u, u < n → ∀ x ∈ r.below (n + 1) u, x < n := fun u hu => below_lt hS.exprBackward _ u hu
    refine ⟨?_, ?_, fun f hf fm hfm hne x hx hx' => ?_⟩
    · rw [hcont]
      set L := r.faces.map fun f => f.2.2 with hL
      have hfiL : fi < L.length := by simpa [hL] using hfi
      have hY : L.flatMap ((r.relistPlain fi j).below ((r.relistPlain fi j).exprs.length + 1)) =
          L.flatMap (r.below (n + 1)) := by
        refine relist_flatMap_congr fun x hx => ?_
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
        exact relist_below_old hS (hclt f hf)
      have h := relist_flatMap_set_perm ((r.relistPlain fi j).below ((r.relistPlain fi j).exprs.length + 1)) L hfiL n
      have hLfi : L[fi] = (r.faceGet fi).2.2 := by simp [hL, faceGet_eq hfi]
      rw [hLfi, relist_below_old hS hc, relist_below_new hS hfi, hY] at h
      have h2 := h.trans (List.perm_middle (a := n) (l₁ := L.flatMap (r.below (n + 1)))
        (l₂ := r.below (n + 1) (r.faceGet fi).2.2))
      rw [← List.cons_append] at h2
      have hX := (List.perm_append_right_iff _).mp h2
      refine hX.nodup_iff.mpr (List.nodup_cons.mpr ⟨fun hn => ?_, s1⟩)
      obtain ⟨u, hu, hn⟩ := List.mem_flatMap.mp hn
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hu
      have := hlt _ (hclt f hf) _ hn
      omega
    · have e : ((r.relistPlain fi j).forms.map BVForm.map).flatMap
          ((r.relistPlain fi j).below ((r.relistPlain fi j).exprs.length + 1)) =
          ((r.relistPlain fi j).forms.map BVForm.map).flatMap (r.below (n + 1)) := by
        refine relist_flatMap_congr fun x hx => ?_
        obtain ⟨fm, hfm, rfl⟩ := List.mem_map.mp hx
        exact relist_below_old hS (form_lt' hS (List.mem_of_mem_filter hfm)).2
      rw [e]
      exact s2.sublist (((List.filter_sublist).map _).flatMap _)
    · have hfm' := List.mem_of_mem_filter hfm
      have hmapl := (form_lt' hS hfm').2
      rw [relist_below_old hS hmapl] at hx'
      rcases hfaces_cases f hf with rfl | ⟨hf', -⟩
      · simp only [Record.relistFace] at hx
        rw [relist_below_new hS hfi] at hx
        rcases List.mem_cons.mp hx with rfl | hx
        · have := hlt _ hmapl _ hx'; omega
        · have hnc : fm.node ≠ (r.faceGet fi).2.2 := by simpa using (List.mem_filter.mp hfm).2
          exact s3 _ hmem fm hfm' hnc x hx hx'
      · rw [relist_below_old hS (hclt f hf')] at hx
        exact s3 f hf' fm hfm' hne x hx hx'
  · -- contentWord
    intro f hf
    rcases hfaces_cases f hf with rfl | ⟨hf', -⟩
    · rw [show (r.relistFace fi j n).2.2 = n from rfl, htn, relist_reading' hj]
      simp only [List.flatMap_append]
      rfl
    · rw [relist_old_value hS hK (hclt f hf')]
      exact hS.contentWord f hf'

end Stage

end SymPlGH.Paper.Section14Record
