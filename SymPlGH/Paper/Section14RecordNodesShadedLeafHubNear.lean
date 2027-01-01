module

public import SymPlGH.Paper.Section14RecordNodesShadedLeafTree
public import SymPlGH.Paper.Section14RecordWiringShadedLeafPost
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxMergeReading
public import SymPlGH.Paper.Section14RecordMoveShadedLeafBoxKeys

/-!
# The near sides of the crossings before the normal form of the hub are read (Lemma 14.39 (b))

Away from the final digon, every crossing of the trees after the merge of `W` with the box (`Record.slPostMerge`), but
the removed crossings of the hub, has its near side in an entry of the faces after the merge
(`Record.slPostMerge_nearCov`), when every side of every crossing of the record before the move is read in it: a
crossing of a tree away from the hub, or of the re-rooted tree of the hub, is read where its side (the far side on the
path of the re-rooting) was read before the move, in a face other than `W` or in the merged face, since the entries of
`W` that the merge drops read only the stretches of the bigon and the white corner of the leaf; a crossing of the graft
of the hub is read in the graft, in the merged face.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

namespace Record

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (N : ℕ) {r : Record} {d : ℕ}

theorem slPostFaces_W_mem (hFS : SLFaceShape r d) :
    renumberFace (ubKeep r.graph d) (r.slDarts d, [stubsFilter (r.slStubsH d) (r.slReading₀ d)],
      (r.slCl ops scale d N).2.1.node) ∈ r.slPostFaces d ops scale N := by
  unfold Record.slPostFaces
  exact List.mem_mapIdx.mpr ⟨_, hFS.W_lt, by simp⟩

/-- **An item of the merged reading, of a crossing that the hub keeps, stands in an entry after the merge.** -/
theorem slPost_entry_of_merged (hI : RunInv K r) (h : SLShape r d) (hFS : SLFaceShape r d) {it : RItem} (hit : it ∈ r.slReading₀ d)
    (hk : it.key ∉ r.slHubStubKeys d) :
    ∃ f ∈ r.slPostFaces d ops scale N, ∃ e ∈ f.2.1, it ∈ e := by
  refine ⟨_, slPostFaces_W_mem ops scale N hFS, _, List.mem_singleton_self _, ?_⟩
  rw [stubsFilter_eq]
  exact List.mem_filter.mpr ⟨hit, by
    simp only [decide_eq_true_eq]; exact fun hm => hk ((Record.slStubsH_mem hI h).mp hm)⟩

/-- An item of the entries of the merged face that the merge keeps is read in the merged reading, re-keyed. -/
theorem slReading₀_of_mem {e : List RItem} (he : e ∈ r.slE₁ d :: ((r.slEn d).drop 1).dropLast.dropLast)
    {y : RItem} (hy : y ∈ e) : r.slRR d y ∈ r.slReading₀ d := by
  unfold Record.slReading₀ Record.faceReading Record.slMents₀
  exact List.mem_flatten.mpr ⟨e.map (r.slRR d), List.mem_reverse.mpr (List.mem_map_of_mem he),
    List.mem_map_of_mem hy⟩

/-- **An item of a face before the move**, off the stretches of the bigon and the white corner of the leaf,
re-keyed, stands in an entry after the merge when the hub keeps its crossing. -/
theorem slPost_entry_of_old (hI : RunInv K r) (h : SLShape r d) (hFS : SLFaceShape r d)
    (hRR : ∀ x < r.graph.count, r.graph.R x < r.graph.count ∧ r.graph.R (r.graph.R x) = x)
    (hdc : d < r.graph.count) {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {e : List RItem}
    (he : e ∈ f.2.1) {y : RItem} (hy : y ∈ e) (hBA : y ∉ r.slBs d ++ r.slA d) (hU : y ∉ r.slSegU d)
    (hk : (r.slRR d y).key ∉ r.slHubStubKeys d) :
    ∃ f ∈ r.slPostFaces d ops scale N, ∃ e ∈ f.2.1, r.slRR d y ∈ e := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
  by_cases hiW : i = Section14Record.faceOf r (r.graph.L d)
  · subst hiW
    rw [← slW_eq_getElem hFS] at he
    have he' : e ∈ r.slEn d := List.mem_rotate.mpr he
    rw [sl_W_split hI hFS hRR hdc] at he'
    refine slPost_entry_of_merged ops scale N hI h hFS ?_ hk
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at he'
    rcases he' with (rfl | he') | rfl | rfl
    · exact slReading₀_of_mem List.mem_cons_self (by
        unfold Record.slE₁; exact List.mem_append_left _ (List.mem_append_left _ hy))
    · exact slReading₀_of_mem (List.mem_cons_of_mem _ he') hy
    · rcases List.mem_append.mp hy with hy | hy
      · exact absurd (List.mem_append_left _ hy) hBA
      · exact slReading₀_of_mem List.mem_cons_self (by unfold Record.slE₁; exact List.mem_append_right _ hy)
    · rcases List.mem_append.mp hy with hy | hy
      · exact absurd (List.mem_append_right _ hy) hBA
      · exact absurd hy hU
  · refine ⟨renumberFace (ubKeep r.graph d) (r.faces[i].1, r.faces[i].2.1.map (List.map (r.slRR d)),
      r.faces[i].2.2), ?_, e.map (r.slRR d), List.mem_map_of_mem he, List.mem_map_of_mem hy⟩
    unfold Record.slPostFaces
    exact List.mem_mapIdx.mpr ⟨i, hi, by simp [hiW]⟩

section Keys

variable (hI : RunInv K r) (h : SLShape r d)
include hI h

omit hI h in
/-- An item of the stretches `B` and `A` carries a key of a tree of the stretches of the bigon. -/
theorem sl_BA_key (hRL : r.graph.R (r.graph.L d) = r.graph.F d) (hFF : r.graph.F (r.graph.F d) = d) {y : RItem}
    (hy : y ∈ r.slBs d ++ r.slA d) :
    y.key ∈ leftKeys ((r.sbParts d).J ++ (r.sbParts d).I) ∨ y.key ∈ rightKeys ((r.sbParts d).J ++ (r.sbParts d).I) := by
  have hc := sl_JI_count (r := r) (d := d) hRL hFF y.kside
  have hpos : 0 < ksCount y.kside (r.slBs d ++ r.slA d) := List.count_pos_iff.mpr (List.mem_map_of_mem hy)
  rw [ksCount_append] at hpos
  have hpos' : 0 < ksCount y.kside (stretchItemsOf ((r.sbParts d).J ++ (r.sbParts d).I)) := by omega
  obtain ⟨z, hz, hzk⟩ := List.mem_map.mp (List.count_pos_iff.mp hpos')
  have hzk' : z.key = y.key := congrArg Prod.fst hzk
  have hz' : z ∈ stretchItemsOf (r.sbParts d).I ∨ z ∈ stretchItemsOf (r.sbParts d).J := by
    unfold stretchItemsOf at hz
    rw [List.flatMap_append] at hz
    rcases List.mem_append.mp hz with hz | hz
    · exact .inr hz
    · exact .inl hz
  rw [← hzk']
  exact sb_stretch_item_key hz'

/-- A key of the old parts away from the stretches of the bigon is no key of those stretches. -/
theorem sl_old_not_JI {κ : ℕ}
    (hκ : κ ∈ sbOtherVKeys r d ∨ κ ∈ sbOtherSKeys r d ∨ κ ∈ (r.sbX d).keys ∨ κ ∈ (r.sbY d).keys) :
    κ ∉ leftKeys ((r.sbParts d).J ++ (r.sbParts d).I) ∧ κ ∉ rightKeys ((r.sbParts d).J ++ (r.sbParts d).I) := by
  obtain ⟨hnd, -⟩ := sl_old_parts hI h
  refine ⟨fun hL => ?_, fun hR => ?_⟩ <;>
  rcases hκ with hκ | hκ | hκ | hκ <;>
  first
  | exact count_two_false hnd hκ hL (by simp only [List.count_append]; omega)
  | exact count_two_false hnd hκ hR (by simp only [List.count_append]; omega)

end Keys

/-- The re-keying keeps an item off the paths of the re-rooting. -/
theorem slRR_of_off {it : RItem} (hoff : it.key ∉ sbPath r d) : r.slRR d it = it := by
  have hy : it.key ∉ (r.slParts d).vy.2 := fun hm => hoff (List.mem_append_right _ hm)
  have hx : it.key ∉ (r.slParts d).vx.2 := fun hm => hoff (List.mem_append_left _ hm)
  unfold Record.slRR
  rw [RItem.reroot_of_not_mem hy, RItem.reroot_of_not_mem hx]

section Near

set_option maxHeartbeats 1000000 in
/-- **The near side of every crossing after the merge, but the removed crossings of the hub, stands in an entry of
the faces after the merge**, away from the final digon, when every side of every crossing of the record before the
move is read in it. -/
theorem slPostMerge_nearCov (hI : RunInv K r) (h : SLShape r d) (hFS : SLFaceShape r d)
    (hRR : ∀ x < r.graph.count, r.graph.R x < r.graph.count ∧ r.graph.R (r.graph.R x) = x)
    (hdc : d < r.graph.count) (hRL : r.graph.R (r.graph.L d) = r.graph.F d) (hFF : r.graph.F (r.graph.F d) = d)
    (hfin : r.graph.slFinal d = false)
    (hseg : r.slSegU d = (if r.graph.slSide d then (r.slParts d).vy else (r.slParts d).vx).1.2.ritems)
    (hcovr : ∀ t ∈ r.trees, ∀ c ∈ t.crossT, ∀ s : Bool,
      ∃ f ∈ r.faces, ∃ e ∈ f.2.1, (⟨c.1, some s, c.2.1⟩ : RItem) ∈ e) :
    NearCov ((treesState (r.slPostTrees d) (r.slHubS d)).dropKeys (r.slHubStubKeys d))
      (r.slPostFaces d ops scale N) := by
  intro c hc
  simp only [NState.dropKeys, treesState, List.mem_filter, decide_eq_true_eq] at hc
  obtain ⟨hc, hcS⟩ := hc
  obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp hc
  have hlt := sl_path_lt hI h
  have hpx : ∀ κ ∈ (r.sbParts d).vx.2, κ < r.sbKeyBound := fun κ hκ => hlt κ (List.mem_append_left _ hκ)
  have hpy : ∀ κ ∈ (r.sbParts d).vy.2, κ < r.sbKeyBound := fun κ hκ => hlt κ (List.mem_append_right _ hκ)
  obtain ⟨hnd, -⟩ := sl_old_parts hI h
  -- the leaf: the keys of its white corner
  have hU : ∀ y ∈ r.allItems, y.key ∉ (if r.graph.slSide d then r.sbY d else r.sbX d).keys → y ∉ r.slSegU d := by
    intro y hyI hyk hyU
    rw [hseg] at hyU
    have hk := RTree.ritems_keys _ y hyU
    have hlt' := key_lt_allItems' hyI
    cases hs : r.graph.slSide d
    · simp only [hs, Bool.false_eq_true, ite_false] at hk hyk
      rcases (sl_vx_keys hI h).2 _ hk with h' | ⟨h', -⟩
      · exact hyk h'
      · omega
    · simp only [hs, ite_true] at hk hyk
      rcases (sl_vy_keys hI h).2 _ hk with h' | ⟨h', -⟩
      · exact hyk h'
      · omega
  -- an old item, re-keyed to the near side
  have old : ∀ {y : RItem}, (∃ f ∈ r.faces, ∃ e ∈ f.2.1, y ∈ e) →
      (y.key ∈ sbOtherVKeys r d ∨ y.key ∈ sbOtherSKeys r d ∨ y.key ∈ (r.sbX d).keys ∨ y.key ∈ (r.sbY d).keys) →
      y.key ∉ (if r.graph.slSide d then r.sbY d else r.sbX d).keys →
      r.slRR d y = ⟨c.1, some false, c.2.1⟩ →
      ∃ f ∈ r.slPostFaces d ops scale N, ∃ e ∈ f.2.1, (⟨c.1, some false, c.2.1⟩ : RItem) ∈ e := by
    intro y ⟨f, hf, e, he, hy⟩ hk hku hT
    have hyI : y ∈ r.allItems := List.mem_flatMap.mpr ⟨f, hf, List.mem_flatten.mpr ⟨e, he, hy⟩⟩
    have hns := sl_old_not_JI hI h hk
    have hBA : y ∉ r.slBs d ++ r.slA d := fun hm => by
      rcases sl_BA_key hRL hFF hm with h' | h'
      · exact hns.1 h'
      · exact hns.2 h'
    rw [← hT]
    exact slPost_entry_of_old ops scale N hI h hFS hRR hdc hf he hy hBA (hU y hyI hku) (by rw [hT]; exact hcS)
  -- an item of the graft of the hub
  have graft : (⟨c.1, some false, c.2.1⟩ : RItem) ∈ (r.slGh d).ritems →
      ∃ f ∈ r.slPostFaces d ops scale N, ∃ e ∈ f.2.1, (⟨c.1, some false, c.2.1⟩ : RItem) ∈ e := by
    intro hg
    refine slPost_entry_of_merged ops scale N hI h hFS ?_ hcS
    rw [slReading₀_eq hI hFS]
    rw [← slRR_of_off (slGh_off hI h _ hg)]
    exact List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_right _ hg))
  have hXr : r.sbX d ∈ r.trees := by
    show (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2 ∈ r.trees
    rw [List.getD_eq_getElem _ _ h.ix_lt]
    exact List.mem_append_left _ (List.mem_map_of_mem (List.getElem_mem h.ix_lt))
  have hYr : r.sbY d ∈ r.trees := by
    show (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2 ∈ r.trees
    rw [List.getD_eq_getElem _ _ h.iy_lt]
    exact List.mem_append_left _ (List.mem_map_of_mem (List.getElem_mem h.iy_lt))
  have hXY : ∀ κ ∈ (r.sbX d).keys, κ ∉ (r.sbY d).keys := fun κ hx hy =>
    count_two_false hnd hx hy (by simp only [List.count_append]; omega)
  -- the trees of the record after the merge
  unfold Record.slPostTrees Record.slTreesWithHub at ht
  rcases List.mem_append.mp ht with ht | ht
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
    obtain ⟨i, hi, hil, hvi⟩ := List.mem_eraseIdx_iff_getElem.mp hv
    rw [List.getElem_set] at hvi
    split_ifs at hvi with hih
    · -- the tree of the hub before its normal form
      subst hvi
      simp only at hct
      unfold Record.slHubPre at hct
      cases hs : r.graph.slSide d
      · -- the hub is `y`
        have hcY : r.graph.slClosedY d = false := by simp [DartCode.slClosedY, hs, hfin]
        simp only [hs, Bool.false_eq_true, ite_false, Record.slTy, hcY] at hct
        rcases (RTree.mem_crossT_substCorner _ _ _ c).mp hct with hc' | ⟨-, hc'⟩
        · have hp := slRr_y_cross hI h
          simp only [RTree.crossData_eq_crossT] at hp
          obtain ⟨y, hy, hyc⟩ := List.mem_map.mp (hp.subset hc')
          have hyk : y.1 ∈ (r.sbY d).keys := by
            rw [← RTree.crossData_eq_crossT] at hy; exact RTree.key_mem_of_crossData _ y hy
          have hku : y.1 ∉ (if r.graph.slSide d then r.sbY d else r.sbX d).keys := by
            simp only [hs, Bool.false_eq_true, ite_false]
            exact fun hm => hXY _ hm hyk
          unfold crossFlip at hyc
          split at hyc
          · next hS =>
            subst hyc
            have hS' : y.1 ∈ (r.sbParts d).vy.2 := by
              rcases List.mem_append.mp hS with hS | hS
              · exact absurd hS (sl_Y_off_vx hI h _ hyk)
              · exact hS
            obtain ⟨f, hf, e, he, hm⟩ := hcovr _ hYr y hy true
            refine old (y := ⟨y.1, some true, y.2.1⟩) ⟨f, hf, e, he, hm⟩ (.inr (.inr (.inr hyk))) hku ?_
            show RItem.reroot r.sbKeyBound (r.sbParts d).vx.2 (RItem.reroot r.sbKeyBound (r.sbParts d).vy.2
              ⟨y.1, some true, y.2.1⟩) = _
            rw [RItem.reroot_far hS', RItem.reroot_of_not_mem (it := (⟨r.sbKeyBound + y.1, some false, y.2.1⟩ : RItem))
              (fun hm => by have := hpx _ hm; simp at this)]
          · next hS =>
            subst hyc
            obtain ⟨f, hf, e, he, hm⟩ := hcovr _ hYr y hy false
            exact old (y := ⟨y.1, some false, y.2.1⟩) ⟨f, hf, e, he, hm⟩ (.inr (.inr (.inr hyk))) hku
              (slRR_of_off hS)
        · refine graft ?_
          unfold Record.slGh; simp only [hs, Bool.false_eq_true, ite_false]
          exact RTree.near_mem_ritems _ c hc'
      · -- the hub is `x`
        have hcX : r.graph.slClosedX d = false := by simp [DartCode.slClosedX, hs, hfin]
        simp only [hs, ite_true, Record.slTx, hcX] at hct
        rcases (RTree.mem_crossT_substCorner _ _ _ c).mp hct with hc' | ⟨-, hc'⟩
        · have hp := slRr_x_cross hI h
          simp only [RTree.crossData_eq_crossT] at hp
          obtain ⟨y, hy, hyc⟩ := List.mem_map.mp (hp.subset hc')
          have hyk : y.1 ∈ (r.sbX d).keys := by
            rw [← RTree.crossData_eq_crossT] at hy; exact RTree.key_mem_of_crossData _ y hy
          have hku : y.1 ∉ (if r.graph.slSide d then r.sbY d else r.sbX d).keys := by
            simp only [hs, ite_true]
            exact hXY _ hyk
          unfold crossFlip at hyc
          split at hyc
          · next hS =>
            subst hyc
            have hS' : y.1 ∈ (r.sbParts d).vx.2 := by
              rcases List.mem_append.mp hS with hS | hS
              · exact hS
              · exact absurd hS (sl_X_off_vy hI h _ hyk)
            obtain ⟨f, hf, e, he, hm⟩ := hcovr _ hXr y hy true
            refine old (y := ⟨y.1, some true, y.2.1⟩) ⟨f, hf, e, he, hm⟩ (.inr (.inr (.inl hyk))) hku ?_
            show RItem.reroot r.sbKeyBound (r.sbParts d).vx.2 (RItem.reroot r.sbKeyBound (r.sbParts d).vy.2
              ⟨y.1, some true, y.2.1⟩) = _
            rw [RItem.reroot_of_not_mem (it := (⟨y.1, some true, y.2.1⟩ : RItem)) (sl_X_off_vy hI h _ hyk),
              RItem.reroot_far hS']
          · next hS =>
            subst hyc
            obtain ⟨f, hf, e, he, hm⟩ := hcovr _ hXr y hy false
            exact old (y := ⟨y.1, some false, y.2.1⟩) ⟨f, hf, e, he, hm⟩ (.inr (.inr (.inl hyk))) hku
              (slRR_of_off hS)
        · refine graft ?_
          unfold Record.slGh; simp only [hs, ite_true]
          exact RTree.near_mem_ritems _ c hc'
    · -- another vertex tree
      subst hvi
      have hik : i < r.vertexTrees.length := by simpa using hi
      have hne : i ≠ (r.sbParts d).ix ∧ i ≠ (r.sbParts d).iy := by
        unfold Record.slIh at hih; unfold Record.slIl at hil
        cases hs : r.graph.slSide d <;> simp only [hs, ite_true, Bool.false_eq_true, ite_false] at hih hil <;>
          exact ⟨by omega, by omega⟩
      have hvr : (r.vertexTrees[i]).2 ∈ r.trees :=
        List.mem_append_left _ (List.mem_map_of_mem (List.getElem_mem hik))
      have hct' : c ∈ (r.vertexTrees[i]).2.crossT := by simpa using hct
      have hkey : c.1 ∈ sbOtherVKeys r d := by
        unfold Record.sbOtherVKeys
        refine List.mem_flatMap.mpr ⟨r.vertexTrees.getD i (0, .equality .nil), List.mem_map.mpr ⟨i, ?_, rfl⟩, ?_⟩
        · simp [List.mem_filter, hik, hne.1, hne.2]
        · rw [List.getD_eq_getElem _ _ hik]
          have := hct'
          rw [← RTree.crossData_eq_crossT] at this
          exact RTree.key_mem_of_crossData _ c this
      have hku : c.1 ∉ (if r.graph.slSide d then r.sbY d else r.sbX d).keys := by
        intro hm
        cases hs : r.graph.slSide d
        · simp only [hs, Bool.false_eq_true, ite_false] at hm
          exact count_two_false hnd hkey hm (by simp only [List.count_append]; omega)
        · simp only [hs, ite_true] at hm
          exact count_two_false hnd hkey hm (by simp only [List.count_append]; omega)
      obtain ⟨f, hf, e, he, hm⟩ := hcovr _ hvr c hct' false
      refine old (y := ⟨c.1, some false, c.2.1⟩) ⟨f, hf, e, he, hm⟩ (.inl hkey) hku (slRR_of_off ?_)
      have hoff := sl_other_off hI h hik hne.1 hne.2
      refine hoff c.1 ?_
      rw [List.getD_eq_getElem _ _ hik]
      have := hct'
      rw [← RTree.crossData_eq_crossT] at this
      exact RTree.key_mem_of_crossData _ c this
  · -- a hanging tree away from the bigon
    obtain ⟨s', hs', ht'⟩ := List.mem_flatMap.mp ht
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ht'
    have hgs : g.2 ∈ r.stretches.flatMap fun s => s.2.map Prod.snd :=
      List.mem_flatMap.mpr ⟨s', (List.mem_filter.mp hs').1, List.mem_map_of_mem hg⟩
    have hgr : g.2 ∈ r.trees := List.mem_append_right _ hgs
    have hck : c.1 ∈ g.2.keys := by
      have := hct
      rw [← RTree.crossData_eq_crossT] at this
      exact RTree.key_mem_of_crossData _ c this
    have hkey : c.1 ∈ sbOtherSKeys r d := by
      unfold Record.sbOtherSKeys
      exact List.mem_flatMap.mpr ⟨s', hs', List.mem_flatMap.mpr ⟨g, hg, hck⟩⟩
    have hku : c.1 ∉ (if r.graph.slSide d then r.sbY d else r.sbX d).keys := by
      intro hm
      cases hs : r.graph.slSide d
      · simp only [hs, Bool.false_eq_true, ite_false] at hm
        exact count_two_false hnd hkey hm (by simp only [List.count_append]; omega)
      · simp only [hs, ite_true] at hm
        exact count_two_false hnd hkey hm (by simp only [List.count_append]; omega)
    obtain ⟨f, hf, e, he, hm⟩ := hcovr _ hgr c hct false
    exact old (y := ⟨c.1, some false, c.2.1⟩) ⟨f, hf, e, he, hm⟩ (.inr (.inl hkey)) hku
      (slRR_of_off (sl_stretch_off hI h hgs c.1 hck))

end Near

end Record

end SymPlGH.Paper.Section14Record
