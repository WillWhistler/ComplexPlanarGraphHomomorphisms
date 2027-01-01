module

public import SymPlGH.Paper.Section14RecordMoveShadedCoarseRuns

/-!
# The merged face after the normal forms reads the merged reading (proof of Lemma 14.23, `Boxes`)

An item of a tree that the move keeps, with a key of neither grafted tree, is left alone by the normal forms and reads
the same string before and after the move (`Record.sb_untouched_words`). An entry of the merged face that is such
items, then such items or a run of a grafted tree (`Record.SbEntryOK`), reads, without the removed crossings, the
strings after the move of what the normal forms make of it (`Record.sb_entry_words`); so, when every entry is such,
the merged face after the move reads the strings of the merged reading without the removed crossings
(`Record.sb_merged_words_of_entries`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

namespace Record

/-- **An item that the move leaves alone**: an item of a tree that the move keeps, with a key of neither grafted
tree. -/
def SbUntouched (r : Record) (d : ℕ) (it : RItem) : Prop :=
  ∃ t ∈ r.rtrees, t ∈ (r.sb d).rtrees ∧ it ∈ t.ritems ∧
    it.key ∉ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2).keys ∧
    it.key ∉ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2).keys

/-- **An entry of the merged face of the right shape**: items that the move leaves alone, then items that the move
leaves alone or a run of a grafted tree. -/
def SbEntryOK (r : Record) (d : ℕ) (l : List RItem) : Prop :=
  ∃ S G, l = S ++ G ∧ (∀ it ∈ S, r.SbUntouched d it) ∧ ((∀ it ∈ G, r.SbUntouched d it) ∨
    (∃ c₁ c₂, Delim c₁ c₂ G
      (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2).citems) ∨
    (∃ c₁ c₂, Delim c₁ c₂ G
      (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2).citems))

variable {K : RecordKit} {r : Record} (hI : RunInv K r) (d : ℕ) (h : SBShape r d)
include hI h

/-- **Items that the move leaves alone read the same strings after the move**, one by one. -/
theorem sb_untouched_map {S : List RItem} (hS : ∀ it ∈ S, r.SbUntouched d it) :
    (S.filter fun it => decide (it.key ∉ r.sbStubKeys d)).map (r.sbV d) =
      ((NormStep.applyAll (r.sbParts d).steps S).filter fun it => decide (it.key ∉ r.sbStubKeys d)).map
        (r.sb d).itemWord := by
  have hf := Record.sb_pre_x hI d
  have hfy := Record.sb_pre_y hI d
  have hokx := Record.sb_norm_x hI d shadedKit₀ false
  have hbF : r.sbKeyBound ≤ 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length := by omega
  have hk : ∀ it ∈ S, it.key < r.sbKeyBound := fun it hit => by
    obtain ⟨t, ht, -, hit', -⟩ := hS it hit
    exact Record.tree_key_lt hI ht (RTree.key_mem_of_ritems_norm _ it hit')
  -- the steps leave the items alone
  have e₁ : NormStep.applyAll (r.sbParts d).steps S = S := by
    unfold SBParts.steps
    refine applyAll_of_free fun it hit x hx hr => ?_
    obtain ⟨t, -, -, -, hx', hy'⟩ := hS it hit
    have := hk it hit
    rcases List.mem_append.mp hx with hx | hx
    · rcases RTree.norm_reads _ ((r.sbParts d).sLL.2, 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length)
        (sb_pre_x_keys hI h).1 hf.2.1 x hx it.key hr with h₁ | h₁
      · exact hx' h₁
      · simp at h₁; omega
    · rcases RTree.norm_reads _ (r.sbParts d).nx.2.1 (sb_pre_y_keys hI h).1 hfy.2.1 x hx it.key hr with h₁ | h₁
      · exact hy' h₁
      · have := hokx.keys; omega
  -- no removed crossing
  have e₂ : S.filter (fun it => decide (it.key ∉ r.sbStubKeys d)) = S := by
    refine List.filter_eq_self.mpr fun it hit => ?_
    obtain ⟨t, -, -, -, hx', hy'⟩ := hS it hit
    have hdead : r.sbStubKeys d = ((RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg
        (r.sbParts d).vx.1.2).deadCross ++ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg
        (r.sbParts d).vy.1.2).deadCross).map Prod.fst := by
      unfold Record.sbStubKeys; rw [sb_stubs_dead]
    simp only [hdead, List.map_append, List.mem_append, not_or, decide_eq_true_eq]
    exact ⟨fun hm => hx' (RTree.mem_deadCross_keys hm), fun hm => hy' (RTree.mem_deadCross_keys hm)⟩
  rw [e₁, e₂]
  -- the strings
  refine List.map_congr_left fun it hit => ?_
  obtain ⟨t, ht, ht', hit', -, -⟩ := hS it hit
  have hb := hI.treesBelow t ht
  obtain ⟨hkt, hn⟩ := RTree.mem_ritems t hb it hit'
  rw [Record.sbV_old hI d (hk it hit) hn, Record.itemWord_eq, Record.itemWord_eq]
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht'
  rw [sb_passage hI d h hi rfl hkt]
  obtain ⟨j, hj, hjt⟩ := List.getElem_of_mem ht
  have hnd := hI.keysNodup
  rw [reduceOption_headD_of_unique false _ j (by simpa using hj)]
  · simp only [List.getElem_map, hjt]
    obtain ⟨more, hmore⟩ := (Record.sb_extends hI d).program
    rw [hmore, wordOf_append _ hn]
  · intro k hk' hne
    simp only [List.getElem_map]
    exact RTree.invOf_none _ (flatMap_nodup_disjoint hnd hj (by simpa using hk') (Ne.symm hne) (hjt ▸ hkt))

/-- **Items that the move leaves alone read the same strings after the move.** -/
theorem sb_untouched_words {S : List RItem} (hS : ∀ it ∈ S, r.SbUntouched d it) :
    (S.filter fun it => decide (it.key ∉ r.sbStubKeys d)).flatMap (r.sbV d) =
      ((NormStep.applyAll (r.sbParts d).steps S).filter fun it => decide (it.key ∉ r.sbStubKeys d)).flatMap
        (r.sb d).itemWord := by
  rw [List.flatMap_def, List.flatMap_def, sb_untouched_map hI d h hS]

/-- **An entry of the right shape, after the move, merges the strings of the merged reading in neighbouring
blocks**, without the removed crossings. -/
theorem sb_entry_coarse {l : List RItem} (hl : r.SbEntryOK d l) :
    Coarsens ((l.filter fun it => decide (it.key ∉ r.sbStubKeys d)).map (r.sbV d))
      (((NormStep.applyAll (r.sbParts d).steps l).filter fun it => decide (it.key ∉ r.sbStubKeys d)).map
        (r.sb d).itemWord) := by
  obtain ⟨S, G, rfl, hS, hG⟩ := hl
  rw [NormStep.applyAll_append_items, List.filter_append, List.filter_append, List.map_append,
    List.map_append, sb_untouched_map hI d h hS]
  refine (Coarsens.refl _).append ?_
  rcases hG with hG | ⟨c₁, c₂, hG⟩ | ⟨c₁, c₂, hG⟩
  · rw [sb_untouched_map hI d h hG]; exact Coarsens.refl _
  · exact sb_x_run_coarse hI d h hG
  · exact sb_y_run_coarse hI d h hG

/-- **An entry of the right shape reads, after the move, the strings of the merged reading** without the removed
crossings. -/
theorem sb_entry_words {l : List RItem} (hl : r.SbEntryOK d l) :
    (l.filter fun it => decide (it.key ∉ r.sbStubKeys d)).flatMap (r.sbV d) =
      ((NormStep.applyAll (r.sbParts d).steps l).filter fun it => decide (it.key ∉ r.sbStubKeys d)).flatMap
        (r.sb d).itemWord := by
  obtain ⟨S, G, rfl, hS, hG⟩ := hl
  rw [NormStep.applyAll_append_items, List.filter_append, List.filter_append, List.flatMap_append,
    List.flatMap_append, sb_untouched_words hI d h hS]
  congr 1
  rcases hG with hG | ⟨c₁, c₂, hG⟩ | ⟨c₁, c₂, hG⟩
  · exact sb_untouched_words hI d h hG
  · exact sb_x_run_words hI d h hG
  · exact sb_y_run_words hI d h hG

omit hI h in
theorem coarsens_filter_reverse {P : RItem → Bool} {V W : RItem → Word} (F : List RItem → List RItem) :
    ∀ L : List (List RItem), (∀ l ∈ L, Coarsens ((l.filter P).map V) ((F l).map W)) →
      Coarsens ((L.reverse.flatten.filter P).map V) ((L.map F).reverse.flatten.map W)
  | [], _ => Coarsens.nil
  | l :: L, hL => by
    simp only [List.reverse_cons, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.filter_append, List.map_append, List.map_cons]
    exact (coarsens_filter_reverse F L fun l' hl' => hL l' (List.mem_cons_of_mem _ hl')).append
      (hL l List.mem_cons_self)

omit hI h in
theorem flatMap_filter_reverse {P : RItem → Bool} {V W : RItem → Word} (F : List RItem → List RItem) :
    ∀ L : List (List RItem), (∀ l ∈ L, (l.filter P).flatMap V = (F l).flatMap W) →
      (L.reverse.flatten.filter P).flatMap V = (L.map F).reverse.flatten.flatMap W
  | [], _ => rfl
  | l :: L, hL => by
    simp only [List.reverse_cons, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.filter_append, List.flatMap_append, List.map_cons]
    rw [flatMap_filter_reverse F L fun l' hl' => hL l' (List.mem_cons_of_mem _ hl'), hL l List.mem_cons_self]

/-- **The merged face after the move reads the merged reading** without the removed crossings, when every entry of
the merged face before the normal forms has the right shape. -/
theorem sb_merged_words_of_entries
    (hE : ∀ e ∈ (r.sbE₁' d :: ((r.sbG₁ d).2.1.drop 1).dropLast) ++ (r.sbE₂' d :: ((r.sbG₂ d).2.1.drop 1).dropLast),
      r.SbEntryOK d (e.map (r.sbRR d))) :
    (stubsFilter (NormStep.stubs (r.sbParts d).steps) (r.sbReading₀ d)).flatMap (r.sbV d) =
      (Record.faceReading (r.sbMerged d)).flatMap (r.sb d).itemWord := by
  rw [stubsFilter_eq]
  show ((Record.faceReading (r.sbMdarts d, _, 0)).filter _).flatMap _ = _
  unfold Record.faceReading Record.sbMerged renumberFace Record.sbMerged₀ Record.sbMents
  refine (flatMap_filter_reverse (W := (r.sb d).itemWord) (fun l => (NormStep.applyAll (r.sbParts d).steps l).filter
    fun it => decide (it.key ∉ r.sbStubKeys d)) _ fun l hl => ?_).trans ?_
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hl
    exact sb_entry_words hI d h (hE e he)
  · simp only [List.map_map, Function.comp_def]

/-- **The merged face after the move merges the merged reading in neighbouring blocks**, without the removed
crossings, when every entry of the merged face before the normal forms has the right shape. -/
theorem sb_merged_coarse_of_entries
    (hE : ∀ e ∈ (r.sbE₁' d :: ((r.sbG₁ d).2.1.drop 1).dropLast) ++ (r.sbE₂' d :: ((r.sbG₂ d).2.1.drop 1).dropLast),
      r.SbEntryOK d (e.map (r.sbRR d))) :
    Coarsens ((stubsFilter (NormStep.stubs (r.sbParts d).steps) (r.sbReading₀ d)).map (r.sbV d))
      ((Record.faceReading (r.sbMerged d)).map (r.sb d).itemWord) := by
  rw [stubsFilter_eq]
  show Coarsens (((Record.faceReading (r.sbMdarts d, _, 0)).filter _).map _) _
  unfold Record.faceReading Record.sbMerged renumberFace Record.sbMerged₀ Record.sbMents
  refine (coarsens_filter_reverse (W := (r.sb d).itemWord) (fun l => (NormStep.applyAll (r.sbParts d).steps l).filter
    fun it => decide (it.key ∉ r.sbStubKeys d)) _ fun l hl => ?_).of_eq rfl ?_
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hl
    exact sb_entry_coarse hI d h (hE e he)
  · simp only [List.map_map, Function.comp_def]

/-- **The items of a tree that the move keeps, other than those of `x`, `y` and the hanging trees of the bigon, are
left alone**, and are not re-keyed. -/
theorem sb_untouched_of {t : RTree} (ht : t ∈ r.rtrees) (ht' : t ∈ (r.sb d).rtrees)
    (hk : ∀ κ ∈ t.keys, κ ∈ sbOtherVKeys r d ++ sbOtherSKeys r d) :
    ∀ it ∈ t.ritems, r.SbUntouched d it ∧ r.sbRR d it = it := by
  intro it hit
  obtain ⟨hnd, hlt⟩ := sb_old_parts hI h
  have hκ := hk it.key (RTree.key_mem_of_ritems_norm t it hit)
  have hc := List.nodup_iff_count_le_one.mp hnd it.key
  simp only [List.count_append] at hc
  have hpos : 0 < (sbOtherVKeys r d).count it.key + (sbOtherSKeys r d).count it.key := by
    rcases List.mem_append.mp hκ with h₁ | h₁
    · have := List.count_pos_iff.mpr h₁; omega
    · have := List.count_pos_iff.mpr h₁; omega
  have hb : it.key < r.sbKeyBound := hlt _ (by
    simp only [List.mem_append] at hκ ⊢
    rcases hκ with h₁ | h₁
    · exact .inl (.inl (.inl (.inl (.inl h₁))))
    · exact .inl (.inl (.inl (.inl (.inr h₁)))))
  have nX : it.key ∉ (r.sbX d).keys := fun hm => by have := List.count_pos_iff.mpr hm; omega
  have nY : it.key ∉ (r.sbY d).keys := fun hm => by have := List.count_pos_iff.mpr hm; omega
  have nL : it.key ∉ leftKeys ((r.sbParts d).J ++ (r.sbParts d).I) := fun hm => by
    have := List.count_pos_iff.mpr hm; omega
  have nR : it.key ∉ rightKeys ((r.sbParts d).J ++ (r.sbParts d).I) := fun hm => by
    have := List.count_pos_iff.mpr hm; omega
  refine ⟨⟨t, ht, ht', hit, fun hm => ?_, fun hm => ?_⟩, ?_⟩
  · rcases (sb_pre_x_keys hI h).2 _ hm with h₁ | h₁ | h₁ | h₁
    · exact nX h₁
    · omega
    · omega
    · exact nL h₁
  · rcases (sb_pre_y_keys hI h).2 _ hm with h₁ | h₁ | h₁ | h₁
    · exact nY h₁
    · omega
    · omega
    · exact nR h₁
  · have path : ∀ (v : ℕ × RTree) (r' κ : ℕ), κ ∈ (sbRerootAt r.graph r.sbKeyBound v r').2 → κ ∈ v.2.keys := by
      intro v r' κ hκ
      unfold sbRerootAt at hκ
      split at hκ
      · simp at hκ
      · exact RTree.sbPathKeys_keys _ _ κ hκ
    unfold Record.sbRR
    rw [RItem.reroot_of_not_mem (keys := (r.sbParts d).vy.2) fun hm => nY (path _ _ _ hm),
      RItem.reroot_of_not_mem (keys := (r.sbParts d).vx.2) fun hm => nX (path _ _ _ hm)]

/-- **The items of a stretch that the move keeps are left alone.** -/
theorem sb_stretch_alone {k : ℕ} (hk : ubKeep r.graph d k = true) :
    ∀ it ∈ r.stretchItems k, r.SbUntouched d it ∧ r.sbRR d it = it := by
  intro it hit
  unfold Record.stretchItems at hit
  obtain ⟨f, hf, hit⟩ := List.mem_flatMap.mp hit
  cases hl : r.stretches.lookup k with
  | none => simp [hl] at hf
  | some l =>
    rw [hl] at hf
    simp only [Option.getD_some] at hf
    have hs := mem_of_lookup' hl
    have ht : f.2 ∈ r.rtrees := by
      unfold Record.rtrees
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨(k, l), hs, List.mem_map_of_mem hf⟩)
    have ht' : f.2 ∈ (r.sb d).rtrees := by
      unfold Record.rtrees
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨(rankBelow (ubKeep r.graph d) k, l), ?_,
        List.mem_map_of_mem hf⟩)
      rw [Record.sb_stretches]
      exact List.mem_map.mpr ⟨(k, l), List.mem_filter.mpr ⟨hs, hk⟩, rfl⟩
    refine sb_untouched_of hI d h ht ht' (fun κ hκ => List.mem_append_right _ ?_) it hit
    exact List.mem_flatMap.mpr ⟨(k, l), List.mem_filter.mpr ⟨hs, hk⟩, List.mem_flatMap.mpr ⟨f, hf, hκ⟩⟩

/-- **The items of a vertex tree other than those of `x` and `y` are left alone.** -/
theorem sb_vertex_alone {i : ℕ} (hi : i < r.vertexTrees.length) (hx : i ≠ (r.sbParts d).ix)
    (hy : i ≠ (r.sbParts d).iy) : ∀ it ∈ (r.vertexTrees[i]).2.ritems, r.SbUntouched d it ∧ r.sbRR d it = it := by
  have ht : (r.vertexTrees[i]).2 ∈ r.rtrees := by
    unfold Record.rtrees
    exact List.mem_append_left _ (List.mem_map_of_mem (List.getElem_mem hi))
  have hl : (r.sb d).vertexTrees.length = r.vertexTrees.length := Record.sb_vertexTrees_length r d
  have ht' : (r.vertexTrees[i]).2 ∈ (r.sb d).rtrees := by
    unfold Record.rtrees
    refine List.mem_append_left _ (List.mem_map.mpr ⟨(r.sb d).vertexTrees[i]'(by omega),
      List.getElem_mem _, ?_⟩)
    simp only [Record.sb_vertexTrees, List.getElem_map]
    rw [List.getElem_set_ne (Ne.symm hy), List.getElem_set_ne (Ne.symm hx)]
  refine sb_untouched_of hI d h ht ht' fun κ hκ => List.mem_append_left _ ?_
  unfold sbOtherVKeys
  refine List.mem_flatMap.mpr ⟨r.vertexTrees.getD i (0, .equality .nil), List.mem_map.mpr ⟨i, ?_, rfl⟩, ?_⟩
  · simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]; exact ⟨hi, hx, hy⟩
  · rw [List.getD_eq_getElem _ _ hi]; exact hκ

end Record

end SymPlGH.Paper.Section14Record
