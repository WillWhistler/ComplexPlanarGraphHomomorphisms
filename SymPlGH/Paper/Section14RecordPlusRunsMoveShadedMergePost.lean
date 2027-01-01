module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedMergePreRun
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsPostMerge
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedPreItems
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitSwap

/-!
# The record after the merge against the record before the juxtaposition (proof of Lemma 14.23)

The record after the merge (`Record.sbPostMerge`) has the program and the expressions of the record before the
juxtaposition. Its faces are those of the record after the move: the merged face (`Record.sbMF`) goes to the second
face across the bigon, and the `j`-th other face goes to the `j`-th face of the record before the move away from the
bigon (`Record.sbPhi`). The other faces hold the same contents and read the same items: the re-rooting re-keys the
items as the move does (`Record.sbRr_relabel`). The legs of the expansions are those of the program and the
expressions. No removed crossing is left in the record after the merge (`Record.sbPostMerge_gone`): the state drops
their keys, and they are no keys of readout leaves, the keys of the trees before the normal forms being distinct.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}
  {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- No key of a list of trees with distinct keys is that of a crossing and of a readout leaf. -/
theorem trees_cross_read_disjoint {ts : List RTree} (hk : (ts.flatMap RTree.keys).Nodup) {κ : ℕ}
    (hc : κ ∈ (ts.flatMap RTree.crossT).map Prod.fst) (hr : κ ∈ (ts.flatMap RTree.readoutsKND).map Prod.fst) : False := by
  have hperm : ∀ u : RTree, u.keys.Perm ((u.crossT.map Prod.fst) ++ (u.readoutsKND.map Prod.fst)) := by
    intro u
    refine (RTree.keys_perm u).trans ?_
    rw [RTree.crossData_eq_crossT]
  have hp := (flatMap_perm_of hperm ts).trans (flatMap_append_perm_of _ _ _)
  have hnd := hp.nodup_iff.mp hk
  obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hc
  obtain ⟨z, hz, ez⟩ := List.mem_map.mp hr
  obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp hc'
  obtain ⟨t', ht', hzt⟩ := List.mem_flatMap.mp hz
  exact List.disjoint_of_nodup_append hnd
    (List.mem_flatMap.mpr ⟨t, ht, List.mem_map.mpr ⟨_, hct, rfl⟩⟩)
    (List.mem_flatMap.mpr ⟨t', ht', List.mem_map.mpr ⟨_, hzt, ez⟩⟩)

mutual
theorem RTree.deadCross_crossT : ∀ (t : RTree), ∀ x ∈ t.deadCross, x ∈ t.crossT
  | .equality cs, x, hx => RForest.deadCross_crossT cs x hx
  | .crossing key p inv c, x, hx => by
    simp only [RTree.deadCross, List.mem_append] at hx
    simp only [RTree.crossT, List.mem_cons]
    rcases hx with hx | hx
    · exact .inr (RTree.deadCross_crossT c x hx)
    · split at hx
      · simp only [List.mem_singleton] at hx; exact .inl hx
      · simp at hx
  | .readout _ _ _ _, x, hx => by simp [RTree.deadCross] at hx
  | .corner _, x, hx => by simp [RTree.deadCross] at hx

theorem RForest.deadCross_crossT : ∀ (cs : RForest), ∀ x ∈ cs.deadCross, x ∈ cs.crossT
  | .nil, x, hx => by simp [RForest.deadCross] at hx
  | .cons t rest, x, hx => by
    simp only [RForest.deadCross, List.mem_append] at hx
    simp only [RForest.crossT, List.mem_append]
    rcases hx with hx | hx
    · exact .inl (RTree.deadCross_crossT t x hx)
    · exact .inr (RForest.deadCross_crossT rest x hx)
end

namespace Record

variable (r : Record) (d : ℕ) (ops : KitFormOps K Kt letters bank Gen)

/-- **The faces of the record after the merge among those of the record before the juxtaposition.** -/
def sbPhi (f : ℕ) : ℕ :=
  if f = r.sbMF d then r.sbI₂ d else (r.sbOtherIdx d).getD (if r.sbI₁ d = 0 ∨ r.sbI₂ d = 0 then f - 1 else f) 0

theorem sbOtherIdx_mem {i : ℕ} : i ∈ r.sbOtherIdx d ↔ i < r.faces.length ∧ i ≠ r.sbI₁ d ∧ i ≠ r.sbI₂ d := by
  unfold sbOtherIdx; simp [List.mem_filter, List.mem_range]

theorem sbOtherIdx_nodup : (r.sbOtherIdx d).Nodup := List.Nodup.filter _ List.nodup_range

/-- An other face of the record after the merge is a face away from the bigon. -/
theorem sbPost_other {f : ℕ} (hf : f < (r.sbPostMergeFaces d ops).length) (hm : f ≠ r.sbMF d) :
    ∃ j, ∃ hj : j < (r.sbOtherIdx d).length, (r.sbPostMergeFaces d ops).getD f ([], [], 0) =
      ((r.faces.getD (r.sbOtherIdx d)[j] ([], [], 0)).1,
        (r.faces.getD (r.sbOtherIdx d)[j] ([], [], 0)).2.1.map (List.map (r.sbRR d)),
        (r.faces.getD (r.sbOtherIdx d)[j] ([], [], 0)).2.2) ∧
      r.sbPhi d f = (r.sbOtherIdx d)[j] := by
  rw [sbPostFaces_length, sbPreFaces_length] at hf
  unfold sbPostMergeFaces sbPhi
  rw [if_neg hm]
  unfold sbMF at hm
  split
  · next hA =>
    rw [if_pos hA] at hm
    obtain ⟨j, rfl⟩ : ∃ j, f = j + 1 := ⟨f - 1, by omega⟩
    refine ⟨j, by omega, ?_, ?_⟩
    · rw [List.getD_cons_succ, List.getD_eq_getElem _ _ (by rw [sbPreFaces_length]; omega)]
      simp [sbPreFaces]
    · rw [show j + 1 - 1 = j by omega, List.getD_eq_getElem _ _ (by omega)]
  · next hA =>
    rw [if_neg hA, sbPreFaces_length] at hm
    have hj : f < (r.sbOtherIdx d).length := by omega
    refine ⟨f, hj, ?_, ?_⟩
    · rw [List.getD_eq_getElem _ _ (by simp [sbPreFaces_length]; omega), List.getElem_append_left
        (by rw [sbPreFaces_length]; exact hj)]
      simp [sbPreFaces]
    · rw [List.getD_eq_getElem _ _ hj]

variable {r d}

theorem sbPreMerge_faces_length (hlen : (r.sbRrE d ops).faces.length = r.faces.length) :
    (r.sbPreMerge d ops).faces.length = r.faces.length := by
  show (((r.sbRrE d ops).faces.set (r.sbI₁ d) _).set (r.sbI₂ d) _).length = _
  rw [List.length_set, List.length_set, hlen]

/-- A face away from the bigon of the record before the juxtaposition. -/
theorem sbPreMerge_face_away {i : ℕ} (hi : i < r.faces.length) (h₁ : i ≠ r.sbI₁ d) (h₂ : i ≠ r.sbI₂ d) :
    (r.sbPreMerge d ops).faces.getD i ([], [], 0) =
      ((r.faces.getD i ([], [], 0)).1, (r.faces.getD i ([], [], 0)).2.1.map
        (List.map (relabel r.sbKeyBound (r.sbRrKeys d))), (r.faces.getD i ([], [], 0)).2.2) := by
  show (((r.sbRrE d ops).faces.set (r.sbI₁ d) _).set (r.sbI₂ d) _).getD i _ = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h₂), List.getElem?_set_ne (Ne.symm h₁),
    ← List.getD_eq_getElem?_getD, sbRrE_faces, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
    List.getD_eq_getElem _ _ hi]

/-- **The face maps of the merge.** -/
theorem sbPhi_facts (hFS : SBFaceShape r d) (hlen : (r.sbRrE d ops).faces.length = r.faces.length) :
    (∀ f < (r.sbPostMerge d ops).faces.length, r.sbPhi d f < (r.sbPreMerge d ops).faces.length) ∧
    r.sbPhi d (r.sbMF d) = r.sbI₂ d ∧
    (∀ f < (r.sbPostMerge d ops).faces.length, ∀ f' < (r.sbPostMerge d ops).faces.length,
      r.sbPhi d f = r.sbPhi d f' → f = f') ∧
    (∀ f < (r.sbPostMerge d ops).faces.length, r.sbPhi d f ≠ r.sbI₁ d) ∧
    (∀ g < (r.sbPreMerge d ops).faces.length, g ≠ r.sbI₁ d →
      ∃ f < (r.sbPostMerge d ops).faces.length, r.sbPhi d f = g) := by
  have hX := sbPreMerge_faces_length ops hlen
  rw [sbPostMerge_faces] at *
  have hm : r.sbPhi d (r.sbMF d) = r.sbI₂ d := by unfold sbPhi; rw [if_pos rfl]
  have hne : r.sbI₁ d ≠ r.sbI₂ d := hFS.ne
  have oth : ∀ f < (r.sbPostMergeFaces d ops).length, f ≠ r.sbMF d →
      ∃ j, ∃ hj : j < (r.sbOtherIdx d).length, r.sbPhi d f = (r.sbOtherIdx d)[j] := fun f hf hfm => by
    obtain ⟨j, hj, -, e⟩ := sbPost_other r d ops hf hfm; exact ⟨j, hj, e⟩
  have memO : ∀ j (hj : j < (r.sbOtherIdx d).length), (r.sbOtherIdx d)[j] < r.faces.length ∧
      (r.sbOtherIdx d)[j] ≠ r.sbI₁ d ∧ (r.sbOtherIdx d)[j] ≠ r.sbI₂ d := fun j hj =>
    (sbOtherIdx_mem r d).mp (List.getElem_mem hj)
  refine ⟨fun f hf => ?_, hm, fun f hf f' hf' e => ?_, fun f hf => ?_, fun g hg hg₁ => ?_⟩
  · rw [hX]
    by_cases hfm : f = r.sbMF d
    · rw [hfm, hm]; exact hFS.i₂_lt
    · obtain ⟨j, hj, e⟩ := oth f hf hfm; rw [e]; exact (memO j hj).1
  · by_cases hfm : f = r.sbMF d <;> by_cases hfm' : f' = r.sbMF d
    · rw [hfm, hfm']
    · exfalso; obtain ⟨j, hj, e'⟩ := oth f' hf' hfm'
      rw [hfm, hm, e'] at e; exact (memO j hj).2.2 e.symm
    · exfalso; obtain ⟨j, hj, e'⟩ := oth f hf hfm
      rw [hfm', hm, e'] at e; exact (memO j hj).2.2 e
    · obtain ⟨j, hj, ej⟩ := oth f hf hfm
      obtain ⟨j', hj', ej'⟩ := oth f' hf' hfm'
      rw [ej, ej'] at e
      have hjj := (List.Nodup.getElem_inj_iff (sbOtherIdx_nodup r d)).mp e
      subst hjj
      -- the position determines the face
      rw [sbPostFaces_length, sbPreFaces_length] at hf hf'
      unfold sbPhi at ej ej'
      rw [if_neg hfm] at ej; rw [if_neg hfm'] at ej'
      unfold sbMF at hfm hfm'
      split at ej
      · next hA =>
        rw [if_pos hA] at ej'
        rw [if_pos hA] at hfm hfm'
        rw [List.getD_eq_getElem _ _ (by omega)] at ej ej'
        have := (List.Nodup.getElem_inj_iff (sbOtherIdx_nodup r d)).mp (ej.trans ej'.symm)
        omega
      · next hA =>
        rw [if_neg hA] at ej'
        rw [if_neg hA, sbPreFaces_length] at hfm hfm'
        rw [List.getD_eq_getElem _ _ (by omega)] at ej
        rw [List.getD_eq_getElem _ _ (by omega)] at ej'
        exact (List.Nodup.getElem_inj_iff (sbOtherIdx_nodup r d)).mp (ej.trans ej'.symm)
  · by_cases hfm : f = r.sbMF d
    · rw [hfm, hm]; exact hne.symm
    · obtain ⟨j, hj, e⟩ := oth f hf hfm; rw [e]; exact (memO j hj).2.1
  · rw [hX] at hg
    by_cases hg₂ : g = r.sbI₂ d
    · exact ⟨r.sbMF d, sbMF_lt r d ops, by rw [hm, hg₂]⟩
    · have hgm : g ∈ r.sbOtherIdx d := (sbOtherIdx_mem r d).mpr ⟨hg, hg₁, hg₂⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hgm
      by_cases hA : r.sbI₁ d = 0 ∨ r.sbI₂ d = 0
      · refine ⟨j + 1, by rw [sbPostFaces_length, sbPreFaces_length]; omega, ?_⟩
        unfold sbPhi; rw [if_neg (by unfold sbMF; rw [if_pos hA]; omega), if_pos hA,
          show j + 1 - 1 = j by omega, List.getD_eq_getElem _ _ hj]
      · refine ⟨j, by rw [sbPostFaces_length, sbPreFaces_length]; omega, ?_⟩
        unfold sbPhi; rw [if_neg (by unfold sbMF; rw [if_neg hA]; rw [sbPreFaces_length]; omega), if_neg hA,
          List.getD_eq_getElem _ _ hj]

/-- **The other faces of the record after the merge**: the same contents and the same slots as their faces in the
record before the juxtaposition. -/
theorem sbPost_tag_slots (hI : RunInv K r) (h : SBShape r d) :
    (∀ f < (r.sbPostMerge d ops).faces.length, f ≠ r.sbMF d →
      Record.nodeTagged Cat K (r.sbPostMerge d ops) (Record.faceContent (r.sbPostMerge d ops) f) =
        Record.nodeTagged Cat K (r.sbPreMerge d ops) (Record.faceContent (r.sbPreMerge d ops) (r.sbPhi d f))) ∧
    (∀ f < (r.sbPostMerge d ops).faces.length, f ≠ r.sbMF d →
      Record.readingSlots Cat (r.sbPostMerge d ops) f =
        Record.readingSlots Cat (r.sbPreMerge d ops) (r.sbPhi d f)) := by
  have hT : Record.nodeTagged Cat K (r.sbPostMerge d ops) = Record.nodeTagged Cat K (r.sbPreMerge d ops) :=
    nodeTagged_congr (Cat := Cat) (K := K) rfl rfl
  have away : ∀ f < (r.sbPostMerge d ops).faces.length, f ≠ r.sbMF d →
      ∃ i, i < r.faces.length ∧ i ≠ r.sbI₁ d ∧ i ≠ r.sbI₂ d ∧ r.sbPhi d f = i ∧
      (r.sbPostMerge d ops).faces.getD f ([], [], 0) = ((r.faces.getD i ([], [], 0)).1,
        (r.faces.getD i ([], [], 0)).2.1.map (List.map (r.sbRR d)), (r.faces.getD i ([], [], 0)).2.2) := by
    intro f hf hm
    obtain ⟨j, hj, e, ep⟩ := sbPost_other r d ops hf hm
    obtain ⟨h1, h2, h3⟩ := (sbOtherIdx_mem r d).mp (List.getElem_mem hj)
    exact ⟨_, h1, h2, h3, ep, e⟩
  refine ⟨fun f hf hm => ?_, fun f hf hm => ?_⟩
  · obtain ⟨i, hi, h1, h2, ep, e⟩ := away f hf hm
    rw [hT, ep]
    congr 1
    unfold Record.faceContent
    rw [e, sbPreMerge_face_away ops hi h1 h2]
  · obtain ⟨i, hi, h1, h2, ep, e⟩ := away f hf hm
    rw [ep, readingSlots_eq_itemSlots, readingSlots_eq_itemSlots, e, sbPreMerge_face_away ops hi h1 h2]
    have hmap : ∀ g : List (List RItem), (∀ l ∈ g, ∀ it ∈ l, it ∈ r.allItems) →
        g.map (List.map (r.sbRR d)) = g.map (List.map (relabel r.sbKeyBound (r.sbRrKeys d))) := by
      intro g hg
      refine List.map_congr_left fun l hl => List.map_congr_left fun it hit => ?_
      exact (Record.sbRr_relabel hI h (hg l hl it hit)).symm
    have hall : ∀ l ∈ (r.faces.getD i ([], [], 0)).2.1, ∀ it ∈ l, it ∈ r.allItems := by
      intro l hl it hit
      rw [List.getD_eq_getElem _ _ hi] at hl
      exact List.mem_flatMap.mpr ⟨_, List.getElem_mem hi, List.mem_flatten.mpr ⟨l, hl, hit⟩⟩
    simp only [Record.faceReading]
    rw [hmap _ hall]
    exact itemSlots_congr (Cat := Cat) fun it _ =>
      congrFun (itemLen_of_program Cat (s := r.sbPreMerge d ops) (s' := r.sbPostMerge d ops) rfl) _

/-- **No removed crossing is left after the merge.** -/
theorem sbPostMerge_gone (hI : RunInv K r) (h : SBShape r d) :
    ∀ κ ∈ (NormStep.stubs (r.sbParts d).steps).map Prod.fst,
      (∀ p, (κ, p) ∉ Record.crossingItems (r.sbPostMerge d ops)) ∧
      ∀ p d', (κ, p, d') ∉ Record.readoutItems (r.sbPostMerge d ops) := by
  intro κ hκ
  refine ⟨fun p hp => ?_, fun p d' hp => ?_⟩
  · unfold sbPostMerge at hp
    rw [Record.withState_cross] at hp
    obtain ⟨c, hc, ec⟩ := List.mem_map.mp hp
    simp only [Prod.mk.injEq] at ec
    unfold NState.dropKeys at hc
    have := (List.mem_filter.mp hc).2
    simp only [decide_eq_true_eq] at this
    exact this (by rw [ec.1]; exact hκ)
  · unfold sbPostMerge at hp
    rw [Record.withState_reads] at hp
    have hr : (κ, p, d') ∈ (r.sbPreTrees d).flatMap RTree.readoutsKND := hp
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hκ
    have hc : e ∈ (r.sbPreTrees d).flatMap RTree.crossT := by
      rw [sb_stubs_dead] at he
      rcases List.mem_append.mp he with he | he
      · exact sb_mem_pre (sbTx_mem_pre h) (RTree.deadCross_crossT _ e he)
      · exact sb_mem_pre (sbTy_mem_pre h) (RTree.deadCross_crossT _ e he)
    exact trees_cross_read_disjoint (sbPre_keys h hI).1 (List.mem_map.mpr ⟨e, hc, rfl⟩)
      (List.mem_map.mpr ⟨_, hr, rfl⟩)

/-- **The legs of the expansions after the merge** are those before it. -/
theorem sbPost_legs : ∀ f < (r.sbPreMerge d ops).faces.length,
    ∀ e ∈ markers (Record.nodeTagged Cat K (r.sbPreMerge d ops) (Record.faceContent (r.sbPreMerge d ops) f)),
      Record.markerLeaf Cat (r.sbPostMerge d ops) e = Record.markerLeaf Cat (r.sbPreMerge d ops) e ∧
      Record.markerAux Cat K (r.sbPostMerge d ops) e = Record.markerAux Cat K (r.sbPreMerge d ops) e ∧
      Record.runStarts Cat K (r.sbPostMerge d ops) (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 =
        Record.runStarts Cat K (r.sbPreMerge d ops) (legOfCode e.2.1).1 (legOfCode e.2.1).2.1
          (legOfCode e.2.1).2.2 := by
  intro f _ e _
  refine ⟨congrFun (markerLeaf_congr_sw (Cat := Cat) (s := r.sbPreMerge d ops) (s' := r.sbPostMerge d ops) rfl rfl) e,
    congrFun (markerAux_congr_sw (Cat := Cat) (K := K) (s := r.sbPreMerge d ops) (s' := r.sbPostMerge d ops) rfl rfl) e,
    by rw [runStarts_congr_sw (Cat := Cat) (K := K) (s := r.sbPreMerge d ops) (s' := r.sbPostMerge d ops) rfl rfl]⟩

end Record

end SymPlGH.Paper.Section14Record
