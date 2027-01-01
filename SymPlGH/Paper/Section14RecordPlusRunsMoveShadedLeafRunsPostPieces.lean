module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsPostSteps

/-!
# The runs of the shaded doubled leaf: the faces after the merge are pieces of the contour (Lemma
14.40)

A tree before the normal forms is the closed tree of the leaf or a tree after the merge (`Record.slPre_post_mem`).
So a run of the contour of the trees before the normal forms with no key of the closed tree of the leaf is a run of
the contour of the trees after the merge (`Record.sl_post_runs`). The entries of the faces after the merge, re-keyed,
are concatenations of runs of the trees before the normal forms with no such key; so, with the removed crossings of
the hub taken out, they are concatenations of runs of the contour of the state of the record after the merge
(`Record.sl_postFaces_pieces`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

namespace Record

variable {r : Record} {d : ℕ}

/-- **A tree before the normal forms is the closed tree of the leaf or a tree after the merge.** -/
theorem slPre_post_mem (h : SLShape r d) {t : RTree} (ht : t ∈ r.slPreTrees d) :
    t = r.slTu₀ d ∨ t ∈ r.slPostTrees d := by
  unfold slPreTrees sbTreesWith at ht
  unfold slPostTrees slTreesWithHub
  rcases List.mem_append.mp ht with hv | hs
  swap
  · exact Or.inr (List.mem_append_right _ hs)
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
  have hkV : k < r.vertexTrees.length := by simpa using hk
  have hxy := h.ix_ne
  have hil : r.slIl d = if r.graph.slSide d then (r.sbParts d).iy else (r.sbParts d).ix := rfl
  have hih : r.slIh d = if r.graph.slSide d then (r.sbParts d).ix else (r.sbParts d).iy := rfl
  have hhp : r.slHubPre d = if r.graph.slSide d then r.slTx d else r.slTy d := rfl
  by_cases hkl : k = r.slIl d
  · left
    cases hs : r.graph.slSide d
    · rw [hs] at hil
      simp only [Bool.false_eq_true, ↓reduceIte] at hil
      rw [Record.slTu₀_side_false r d hs]
      simp only [List.getElem_set, hkl, hil, hxy.symm, ↓reduceIte]
    · rw [hs] at hil
      simp only [↓reduceIte] at hil
      rw [Record.slTu₀_side_true r d hs]
      simp only [List.getElem_set, hkl, hil, ↓reduceIte]
  · right
    refine List.mem_append_left _ (List.mem_map.mpr ⟨(r.vertexTrees.set (r.slIh d) (r.slHubRoot d, r.slHubPre d))[k]'
      (by simpa using hkV), List.mem_eraseIdx_iff_getElem.mpr ⟨k, by simpa using hkV, hkl, rfl⟩, ?_⟩)
    cases hs : r.graph.slSide d
    · rw [hs] at hil hih hhp
      simp only [Bool.false_eq_true, ↓reduceIte] at hil hih hhp
      rw [hil] at hkl
      simp only [List.getElem_set, hih, hhp]
      split_ifs <;> simp_all
    · rw [hs] at hil hih hhp
      simp only [↓reduceIte] at hil hih hhp
      rw [hil] at hkl
      simp only [List.getElem_set, hih, hhp]
      split_ifs <;> simp_all

/-- **A run of the contour of the trees before the normal forms with no key of the closed tree of the leaf is a run of
the contour of the trees after the merge.** -/
theorem sl_post_runs (h : SLShape r d) (s s' : WordProgram × ℕ) {g : List RItem}
    (hg : g ∈ contourRuns (treesState (r.slPreTrees d) s).cits) (hk : ∀ it ∈ g, it.key ∉ (r.slTu₀ d).keys) :
    g ∈ contourRuns (treesState (r.slPostTrees d) s').cits := by
  change g ∈ contourRuns ((sepTrees _).flatMap RTree.citems) at hg
  change g ∈ contourRuns ((sepTrees _).flatMap RTree.citems)
  rw [runs_sep] at hg ⊢
  rcases List.mem_append.mp hg with hg | hg
  · obtain ⟨t, ht, hgt⟩ := List.mem_flatMap.mp hg
    rcases slPre_post_mem h ht with rfl | ht'
    · cases g with
      | nil => exact List.mem_append_right _ List.mem_cons_self
      | cons it g' =>
        exact absurd (RTree.citems_key _ it (mem_of_contourRuns _ hgt List.mem_cons_self)) (hk it List.mem_cons_self)
    · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨t, ht', hgt⟩)
  · exact List.mem_append_right _ hg

end Record

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
  {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {x : Input D} {r : Record} {d : ℕ}

/-- **The faces after the merge are pieces of the contour of the state of the record after the merge**, the removed
crossings of the hub taken out, at a record of the run where the move applies outside the final digon. -/
theorem Record.sl_postFaces_pieces {Kt₂ : OpenKit} {letters₂ : List ℕ} {bank : Bool → ℕ → Prop}
    {Gen : NVal → Prop} (ops : KitFormOps K Kt₂ letters₂ bank Gen) (scale : ℕ → ℕ) (N : ℕ)
    (hH : Holds D K Kt letters decs PM x r) (hA : Applies r .shadedLeaf d) (hf : r.graph.slFinal d = false) :
    PiecesOK ((treesState (r.slPostTrees d) (r.slHubS d)).dropKeys (r.slHubStubKeys d)).cits
      (r.slPostFaces d ops scale N) := by
  have hpre := Record.sl_preFaces_pieces hH hA hf
  have hmerged := Record.sl_ments₀_pieces hH hA hf
  have hfree := Record.sl_preFaces_stubFree hH hA hf
  obtain ⟨hrun, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, -, -, -, -⟩ := hH
  obtain ⟨em, hde⟩ := hden.exists_e
  have hS := slShape_of_denotes hde hu hrun hA
  have hFS := slFaceShape_of_denotes hde hu hrun hA hf
  have hcnt := sl_hub_counts hde hu hA
  set S := r.slHubStubKeys d with hSdef
  set σ₀ := treesState (r.slPostTrees d) (r.slHubS d) with hσ₀
  obtain ⟨hnd, -⟩ := Record.slPostTrees_keys hrun hS hcnt
  -- the keys of the removed crossings of the hub are keys of crossings of the state
  have hhub : r.slHubPre d ∈ r.slPostTrees d := by
    obtain ⟨A, Bt, hAB⟩ := Record.slTreesWithHub_split r d
      (by unfold Record.slIh; split <;> [exact hS.ix_lt; exact hS.iy_lt])
      (by unfold Record.slIl; split <;> [exact hS.iy_lt; exact hS.ix_lt])
      (by unfold Record.slIh Record.slIl; split <;> [exact hS.ix_ne; exact hS.ix_ne.symm])
    show r.slHubPre d ∈ r.slTreesWithHub d (r.slHubPre d)
    rw [hAB]; simp
  have hScross : ∀ κ ∈ S, ∃ q, q ∈ σ₀.cross ∧ q.1 = κ := by
    intro κ hκ
    rw [hSdef, Record.slHubStubKeys_eq] at hκ
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hκ
    exact ⟨y, List.mem_flatMap.mpr ⟨_, hhub, RTree.deadCross_crossT _ y hy⟩, rfl⟩
  have hdisj : (σ₀.cross.map Prod.fst ++ σ₀.reads.map Prod.fst).Nodup :=
    (keys_perm_flat (r.slPostTrees d)).nodup_iff.mp hnd
  have hSr : ∀ c ∈ σ₀.reads, c.1 ∉ S := fun c hc hcS => by
    obtain ⟨q, hq, hqk⟩ := hScross _ hcS
    exact (List.nodup_append.mp hdisj).2.2 _ (List.mem_map_of_mem hq) _ (List.mem_map_of_mem hc) hqk
  have hcitems : ∀ it, Sum.inl it ∈ σ₀.cits → it.key ∈ S → it.side.isSome := by
    intro it hit hk
    cases hs : it.side with
    | some b => rfl
    | none =>
      exfalso
      obtain ⟨t, ht, hit⟩ := List.mem_flatMap.mp hit
      obtain ⟨t₀, ht₀, ht'⟩ := List.mem_flatMap.mp ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'
      rcases ht' with rfl | rfl
      · have hr := RTree.citems_none t it hit hs
        obtain ⟨c, hc, hck⟩ := List.mem_map.mp hr
        exact hSr c (List.mem_flatMap.mpr ⟨t, ht₀, hc⟩) (hck ▸ hk)
      · simp [RTree.citems] at hit
  have hruns : contourRuns (σ₀.dropKeys S).cits =
      (contourRuns σ₀.cits).map (List.filter fun it => !(decide (it.key ∈ S) && it.side.isSome)) := by
    show contourRuns (σ₀.cits.filter (keepCit S)) = _
    exact contourRuns_filter _ (keepCit S) (fun _ => rfl) (fun _ => rfl) σ₀.cits
  -- a run of the trees before the normal forms with items before the steps is a run of the state
  have hconv : ∀ g, g ∈ contourRuns (treesState (r.slPreTrees d) (r.sbS₀ d)).cits →
      (∀ it ∈ g, it.key ∉ (r.slTu₀ d).keys) → g ∈ contourRuns σ₀.cits :=
    fun g hg hk => Record.sl_post_runs hS _ _ hg hk
  intro f hfm its hits
  unfold Record.slPostFaces at hfm
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hfm
  split at hits
  · -- the merged face
    simp only [renumberFace, List.mem_singleton] at hits
    subst hits
    have hp : (fun it : RItem => decide (it.key ∉ (r.slStubsH d).map Prod.fst)) =
        fun it => decide (it.key ∉ S) := by
      funext it
      simp only [hSdef, Record.slStubsH_mem hrun hS]
    obtain ⟨ps, hps, hg⟩ := pieces_flatten (R := fun g => g ∈ contourRuns σ₀.cits) (r.slMents₀ d).reverse
      (fun l hl => by
        have hl' := List.mem_reverse.mp hl
        obtain ⟨ps, hps, hg⟩ := hmerged l hl'
        refine ⟨ps, hps, fun g hgm => hconv g (hg g hgm) fun it hit => ?_⟩
        have hitl : it ∈ l := by rw [hps]; exact List.mem_flatten.mpr ⟨g, hgm, hit⟩
        unfold Record.slMents₀ at hl'
        obtain ⟨en, hen, rfl⟩ := List.mem_map.mp hl'
        obtain ⟨it₀, hit₀, rfl⟩ := List.mem_map.mp hitl
        exact (Record.sl_S_keys hde hu hrun hA hf it₀ (Record.mem_slS_W hFS.W_lt hen hit₀)).1)
    refine ⟨ps.map (List.filter fun it => decide (it.key ∉ S)), ?_, fun g hg' => ?_⟩
    · rw [stubsFilter_eq, hp]
      show ((r.slMents₀ d).reverse.flatten).filter _ = _
      rw [hps, List.filter_flatten]
    · obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg'
      rw [hruns]
      refine List.mem_map.mpr ⟨g₀, hg g₀ hg₀, ?_⟩
      refine List.filter_congr fun it hit => ?_
      have hc := mem_of_contourRuns σ₀.cits (hg g₀ hg₀) hit
      by_cases hk : it.key ∈ S
      · simp [hk, hcitems it hc hk]
      · simp [hk]
  · -- a face other than `W`
    rename_i hiW
    simp only [renumberFace] at hits
    obtain ⟨en, hen, rfl⟩ := List.mem_map.mp hits
    have hgi : r.faces.getD i ([], [], 0) = r.faces[i] := List.getD_eq_getElem _ _ hi
    have hen' : en ∈ (r.faces.getD i ([], [], 0)).2.1 := by rw [hgi]; exact hen
    have hmem : ((r.faces.getD i ([], [], 0)).1, (r.faces.getD i ([], [], 0)).2.1.map (List.map (r.slRR d)),
        (r.faces.getD i ([], [], 0)).2.2) ∈ r.slPreFaces d :=
      List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr hi, by simpa using hiW⟩, rfl⟩
    have hits' : en.map (r.slRR d) ∈ ((r.faces.getD i ([], [], 0)).2.1.map (List.map (r.slRR d))) :=
      List.mem_map.mpr ⟨en, hen', rfl⟩
    obtain ⟨ps, hps, hg⟩ := hpre _ hmem _ hits'
    have hitem : ∀ it ∈ en.map (r.slRR d), it.key ∉ (r.slTu₀ d).keys ∧ it.key ∉ S := by
      intro it hit
      refine ⟨?_, fun hS' => hfree _ hmem _ hits' it hit (Record.slHubStub_stubs hrun hS hS')⟩
      obtain ⟨it₀, hit₀, rfl⟩ := List.mem_map.mp hit
      exact (Record.sl_S_keys hde hu hrun hA hf it₀ (Record.mem_slS_other hi hiW hen' hit₀)).1
    refine ⟨ps, hps, fun g hg' => ?_⟩
    have hgm : ∀ it ∈ g, it ∈ en.map (r.slRR d) := fun it hit => by
      rw [hps]; exact List.mem_flatten.mpr ⟨g, hg', hit⟩
    rw [hruns]
    refine List.mem_map.mpr ⟨g, hconv g (hg g hg') fun it hit => (hitem it (hgm it hit)).1, ?_⟩
    refine List.filter_eq_self.mpr fun it hit => ?_
    simp [(hitem it (hgm it hit)).2]

end SymPlGH.Paper.Section14Record
