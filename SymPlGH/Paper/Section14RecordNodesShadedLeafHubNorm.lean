module

public import SymPlGH.Paper.Section14RecordNodesShadedLeafHubNear

/-!
# The normal form of the hub writes every node for consecutive items (Lemma 14.39 (b))

Away from the final digon, from the record after the merge of `W` with the box (`Record.slPostMerge`), the steps of
the normal form of the hub without its removals write every node for items consecutive in a round of that record
(`Record.slPost_nodes`): every item of the faces after the merge stands for a node of the program of the strings
(`Record.slPostFaces_node_lt`), and the near side of every crossing after the merge stands in an entry
(`Record.slPostMerge_nearCov`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

namespace Record

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit}
  {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) {r : Record} {d N : ℕ}

/-- **The items of the graft of the hub stand on nodes written before the normal forms.** -/
theorem slGh_node_lt (hI : RunInv K r) : ∀ it ∈ (r.slGh d).ritems, it.node < (r.sbParts d).sLL.2.length := by
  obtain ⟨⟨mP, hmP⟩, -, ⟨mI, hmI⟩, ⟨mL, hmL⟩⟩ := Record.sb_sLL_spec hI d
  have hP : r.program.length ≤ (r.sbParts d).sLL.2.length := by rw [hmP]; simp
  have hsI : ∀ p, (r.sbParts d).sI.1 = some p → p < (r.sbParts d).sLL.2.length := fun p hp => by
    have := (Record.sb_sI_spec hI d).2.2 p hp
    rw [hmI]; simp only [List.length_append]; omega
  have hsL : ∀ p, some p ∈ (r.sbParts d).sL.1 → p < (r.sbParts d).sLL.2.length := fun p hp => by
    have := (Record.sb_sL_spec hI d).2.2 p hp
    rw [hmL]; simp only [List.length_append]; omega
  have htree : ∀ f ∈ r.sbJI d, ∀ it ∈ f.2.ritems, it.node < (r.sbParts d).sLL.2.length := fun f hf it hit => by
    have := (RTree.mem_ritems f.2 (Record.sb_JI_fine hI d f hf).1 it hit).2; omega
  have hside : ∀ c, ∀ it ∈ r.sbSide2b d c, it.node < (r.sbParts d).sLL.2.length := by
    intro c it hit
    unfold Record.sbSide2b at hit
    cases hp : (r.sbParts d).sI.1 with
    | none => rw [hp] at hit; simp at hit
    | some p =>
      rw [hp] at hit
      simp only [List.mem_singleton] at hit
      subst hit; exact hsI p hp
  intro it hit
  unfold Record.slGh at hit
  cases hs : r.graph.slSide d
  · simp only [hs, Bool.false_eq_true, ite_false] at hit
    have hyg : (r.slParts d).yg = ygR ((r.sbParts d).J ++ (r.sbParts d).I) (r.sbLeftKeys d) (r.sbParts d).sL.1 :=
      rfl
    rw [hyg, ygR_ritems] at hit
    rcases List.mem_append.mp hit with h | h
    · rcases sbStretchNear_mem_ex _ _ _ it h with ⟨f, hf, h'⟩ | h'
      · exact htree f hf it h'
      · exact hsL _ h'
    · exact hsL _ (sbStretchFar_mem_ex _ _ _ it h)
  · have hit' : it ∈ (r.slGh d).ritems := by unfold Record.slGh; simpa [hs] using hit
    rw [slGh_ritems] at hit'
    simp only [hs, ite_true, List.mem_append] at hit'
    rcases hit' with (h | h) | h
    · exact hside false it h
    · unfold Record.sbLeftItems at h
      obtain ⟨f, hf, h'⟩ := List.mem_flatMap.mp h
      exact htree f (List.mem_filter.mp hf).1 it h'
    · exact hside true it h

/-- **Every item of the faces after the merge stands on a node written before the normal forms.** -/
theorem slPostFaces_node_lt (hI : RunInv K r) (hFS : SLFaceShape r d) :
    ∀ f ∈ r.slPostFaces d ops scale N, ∀ e ∈ f.2.1, ∀ it ∈ e, it.node < (r.sbParts d).sLL.2.length := by
  obtain ⟨⟨mP, hmP⟩, -, -, -⟩ := Record.sb_sLL_spec hI d
  have hP : r.program.length ≤ (r.sbParts d).sLL.2.length := by rw [hmP]; simp
  have hnode : ∀ it : RItem, (r.slRR d it).node = it.node := fun it => Record.sbRR_node r d it
  have old : ∀ it ∈ r.allItems, it.node < (r.sbParts d).sLL.2.length := fun it hit => by
    have := Record.item_node_lt hI hit; omega
  intro f hf e he it hit
  unfold Record.slPostFaces at hf
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hf
  split at he
  · simp only [renumberFace, List.mem_singleton] at he
    subst he
    rw [stubsFilter_eq] at hit
    have hit' := (List.mem_filter.mp hit).1
    rw [slReading₀_eq hI hFS] at hit'
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hit'
    rw [hnode]
    simp only [List.mem_append] at hy
    rcases hy with (hy | hy) | hy
    · exact old y (slRho_items hFS y hy)
    · exact slGh_node_lt hI y hy
    · exact old y (slSegR_items hFS y hy)
  · simp only [renumberFace] at he
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hit
    rw [hnode]
    exact old y (List.mem_flatMap.mpr ⟨r.faces[i], List.getElem_mem hi, List.mem_flatten.mpr ⟨e₀, he₀, hy⟩⟩)

set_option maxHeartbeats 1000000 in
/-- **The normal form of the hub writes every node for consecutive items** (Lemma 14.39 (b)): items consecutive in a
round of the record after the merge, away from the final digon, when the near side of every crossing after the merge
stands in an entry. -/
theorem slPost_nodes (hI : RunInv K r) (h : SLShape r d) (hFS : SLFaceShape r d)
    (hcnt : (r.graph.slClosedX d = false →
      (r.sbParts d).vx.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbP d)) = 1) ∧
    (r.graph.slClosedY d = false →
      (r.sbParts d).vy.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbQ d)) = 1))
    (hRB : Backward (r.slCl ops scale d N).1.program)
    (hab : Record.AbsentAbove (Cat := Cat) (K := K) (r.slPostX d ops scale N) (r.slPostFaces d ops scale N)
      (r.slHubS d).1.length ((r.slHubPre d).norm (r.slHubS d)).2.1.1.length)
    (hpc : PiecesOK ((treesState (r.slPostTrees d) (r.slHubS d)).dropKeys (r.slHubStubKeys d)).cits
      (r.slPostFaces d ops scale N))
    (hnear : NearCov ((treesState (r.slPostTrees d) (r.slHubS d)).dropKeys (r.slHubStubKeys d))
      (r.slPostFaces d ops scale N)) :
    NodesFrom (r.slCl ops scale d N).1.program (r.slHubS d).1.length (r.slHubS d).1.length
      ((r.slHubPre d).norm (r.slHubS d)).2.1.1.length (r.slPostMerge d ops scale N).ItemsConsecutive := by
  have hi : r.slIh d < r.vertexTrees.length := by
    unfold Record.slIh; split
    · exact h.ix_lt
    · exact h.iy_lt
  have hk : r.slIl d < r.vertexTrees.length := by
    unfold Record.slIl; split
    · exact h.iy_lt
    · exact h.ix_lt
  have hne : r.slIh d ≠ r.slIl d := by
    unfold Record.slIh Record.slIl; split
    · exact h.ix_ne
    · exact h.ix_ne.symm
  obtain ⟨hnd, hlt⟩ := Record.slPostTrees_keys hI h hcnt
  have hSb := Record.slHub_stub_lt hI h hcnt
  obtain ⟨A, Bt, hAB⟩ := Record.slTreesWithHub_split r d hi hk hne
  set S := r.slHubStubKeys d with hS
  set s₀ := r.slHubS d with hs₀
  set tr := r.slHubT d with htr
  set σ₀ := treesState (r.slPostTrees d) s₀ with hσ₀
  set σe := treesState (A ++ ((r.slHubPre d).norm s₀).1 :: Bt) ((r.slHubPre d).norm s₀).2.1 with hσe
  have hpre : r.slPostTrees d = A ++ r.slHubPre d :: Bt := hAB _
  have hrunD : NRunD tr σ₀ σe := by
    rw [hσ₀, hpre]; rw [hpre] at hnd hlt
    exact norm_runD_mid A Bt (r.slHubPre d) s₀ hnd hlt
  have hstubS : ∀ key p inv, TStep.stub key p inv ∈ tr → key ∈ S := by
    intro key p inv hm
    have hm' : (key, p, inv) ∈ NormStep.stubs (tr.map TStep.step) :=
      List.mem_filterMap.mpr ⟨NormStep.stub key p inv, List.mem_map.mpr ⟨_, hm, rfl⟩, rfl⟩
    exact List.mem_map_of_mem (f := Prod.fst) hm'
  have hSstub : ∀ κ ∈ S, ∃ p inv, TStep.stub κ p inv ∈ tr := by
    intro κ hκ
    obtain ⟨⟨k, p, inv⟩, hm, rfl⟩ := List.mem_map.mp hκ
    obtain ⟨x, hx, hxe⟩ := List.mem_filterMap.mp hm
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    cases y with
    | stub k' p' i' => simp [TStep.step] at hxe; obtain ⟨rfl, rfl, rfl⟩ := hxe; exact ⟨_, _, hy⟩
    | merge => simp [TStep.step] at hxe
    | absorb => simp [TStep.step] at hxe
  have hScross : ∀ κ ∈ S, ∃ q, q ∈ σ₀.cross ∧ q.1 = κ := fun κ hκ => by
    obtain ⟨p, inv, hm⟩ := hSstub κ hκ; exact NRunD.stub_mem tr σ₀ σe hrunD κ p inv hm (hSb κ hκ)
  have hdisj : (σ₀.cross.map Prod.fst ++ σ₀.reads.map Prod.fst).Nodup :=
    (keys_perm_flat (r.slPostTrees d)).nodup_iff.mp hnd
  have hSr : ∀ c ∈ σ₀.reads, c.1 ∉ S := fun c hc hcS => by
    obtain ⟨q, hq, hqk⟩ := hScross _ hcS
    exact (List.nodup_append.mp hdisj).2.2 _ (List.mem_map_of_mem hq) _ (List.mem_map_of_mem hc) hqk
  have hcb : ∀ c ∈ σ₀.cross, c.1 < σ₀.b := fun c hc => hlt c.1 (by
    have := (keys_perm_flat (r.slPostTrees d)).symm.subset
      (List.mem_append_left _ (List.mem_map_of_mem (f := Prod.fst) hc))
    exact this)
  obtain ⟨hrun, -⟩ := NRunD.dropStubs S tr σ₀ σe hrunD hcb hSb hSr (fun κ hκ => .inl (hSstub κ hκ)) hstubS
  have hIB := Record.slPost_stepInvB ops scale hI h hcnt hRB hab (Record.slReading₀_keys hI h hFS)
  obtain ⟨⟨m₁, hm₁⟩, -⟩ := Record.slHubS_prog r d
  have hnode : ∀ f ∈ r.slPostFaces d ops scale N, ∀ e ∈ f.2.1, ∀ it ∈ e, it.node < (r.slHubS d).1.length := by
    intro f hf e he it hit
    have := slPostFaces_node_lt ops scale hI hFS f hf e he it hit
    rw [hm₁, List.length_append]; omega
  have he := normExpands_start (W := (r.slPostX d ops scale N).program) (σ := σ₀.dropKeys S) hnode
  have hD := normFoldB_nodes' (Cat := Cat) (K := K) (R := r.slPostX d ops scale N) (lo' := (r.slHubS d).1.length)
    ((σ₀.dropKeys S).itemPair) (r.slPostFaces d ops scale N) (tr.filter fun x => !x.isStub) (σ₀.dropKeys S) (σe.dropKeys S)
    (r.slPostFaces d ops scale N) hrun (slCl_prog_hub ops scale r d N) (le_refl _) hab hIB (le_refl _) (le_refl _)
    hpc hnear he (NodesFrom.empty le_rfl)
  refine hD.mono fun L hL => ?_
  obtain ⟨f, hf, hL⟩ := hL
  refine ⟨f, hf, ?_⟩
  rw [show (r.slPostMerge d ops scale N).wlpItemPair = (σ₀.dropKeys S).itemPair from
    Record.withState_wlpItemPair _ _ _]
  exact hL

end Record

end SymPlGH.Paper.Section14Record
