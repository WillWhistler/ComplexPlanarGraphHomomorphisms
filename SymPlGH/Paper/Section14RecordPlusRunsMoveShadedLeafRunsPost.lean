module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsPostSame
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsPostRun
public import SymPlGH.Paper.Section14RecordMoveShadedLeafPipeline
public import SymPlGH.Paper.Section14RecordMoveShadedLeafCounts
public import SymPlGH.Paper.Section14RecordMoveShadedLeafInvItems

/-!
# The runs of the shaded doubled leaf: the record after the merge and the normal form of the hub (proof of
Lemma 14.23, Lemma 14.40)

Away from the final digon, after the merge of `W` with the box of the closed tree of the leaf, the record carries the
crossings and readout leaves of the trees of the record after the move with the tree of the hub before its normal form
(`Record.slPostTrees`), the removed crossings of the hub taken out, and the faces of the record after the move with
their entries before the normal form (`Record.slPostFaces`): `Record.slPostMerge`. The normal form of the hub
(`Record.slHubT`) without its removals is a run of steps from its state (`Record.slPost_run`); its faces after the
steps have the readings and contents of the faces after the move (`Record.slPost_faces`); and the runs of the diagram
go over from the record after the merge to the record after the move (`Record.slPost_plusRunInvW`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-! ## The record after the merge -/

namespace Record

variable (r : Record) (d : ℕ)

/-- The program and the next key at the start of the normal form of the hub. -/
def slHubS : WordProgram × ℕ := if r.graph.slSide d then r.sbS₀ d else (r.slParts d).nx.2.1

/-- The root of the vertex tree of the hub. -/
def slHubRoot : ℕ := (if r.graph.slSide d then (r.slParts d).vx else (r.slParts d).vy).1.1

/-- The steps of the normal form of the hub. -/
def slHubT : List TStep := (r.slHubPre d).normT (r.slHubS d)

/-- The keys of the crossings that the normal form of the hub removes. -/
def slHubStubKeys : List ℕ := (NormStep.stubs ((r.slHubT d).map TStep.step)).map Prod.fst

/-- The trees of the record after the move with a given tree of the hub. -/
def slTreesWithHub (t : RTree) : List RTree :=
  (((r.vertexTrees.set (r.slIh d) (r.slHubRoot d, t)).eraseIdx (r.slIl d)).map Prod.snd) ++
    (r.stretches.filter fun s => ubKeep r.graph d s.1).flatMap fun s => s.2.map Prod.snd

/-- The trees of the record after the merge: those after the move with the tree of the hub before its normal form. -/
abbrev slPostTrees : List RTree := r.slTreesWithHub d (r.slHubPre d)

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (N : ℕ)

/-- **The faces after the merge, before the normal form of the hub**: the merged face reads the merged reading
without the removed crossings of the hub, every other face its entries re-keyed. -/
def slPostFaces : List (List ℕ × List (List RItem) × ℕ) :=
  r.faces.mapIdx fun i f => if i = SymPlGH.Paper.Section14Record.faceOf r (r.graph.L d) then
      renumberFace (ubKeep r.graph d) (r.slDarts d, [stubsFilter (r.slStubsH d) (r.slReading₀ d)],
        (r.slCl ops scale d N).2.1.node)
    else renumberFace (ubKeep r.graph d) (f.1, f.2.1.map (List.map (r.slRR d)), f.2.2)

/-- The record with the program and the expressions of the move. -/
abbrev slPostX : Record := { r with program := (r.slCl ops scale d N).1.program, exprs := (r.slCl ops scale d N).1.exprs }

/-- **The record after the merge**: the program and the expressions of the move, the crossings and readout leaves of
the trees after the move with the tree of the hub before its normal form, the removed crossings of the hub taken out,
and the faces after the merge. -/
def slPostMerge : Record :=
  (r.slPostX d ops scale N).withState
    ((treesState (r.slPostTrees d) (r.slHubS d)).dropKeys (r.slHubStubKeys d)) (r.slPostFaces d ops scale N)

end Record

/-! ## The record after the move -/

section Op

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The trees of the record after the shaded doubled leaf away from the final digon.** -/
theorem shadedLeafOpAt_nonfinal_trees (ops : KitFormOps K Kt letters bank Gen)
    (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ) {r r' : Record} {d : ℕ}
    (h : shadedLeafOpAt ops test scale r d = some r') (hf : r.graph.slFinal d = false) :
    r'.vertexTrees = ((r.vertexTrees.set (r.slIh d) (r.slHubRoot d, r.slHubTree d)).eraseIdx (r.slIl d)).map
        (fun v => (rankBelow (ubKeep r.graph d) v.1, v.2)) ∧
      r'.stretches = (r.stretches.filter fun s => ubKeep r.graph d s.1).map
        (fun s => (rankBelow (ubKeep r.graph d) s.1, s.2)) := by
  unfold shadedLeafOpAt at h
  dsimp only at h
  split at h
  · cases h
  · rw [ite_eq_right (by simp [hf])] at h
    cases h
    refine ⟨?_, rfl⟩
    unfold Record.slIh Record.slIl Record.slHubRoot Record.slHubTree
    cases r.graph.slSide d <;> rfl

theorem shadedLeafOpAt_nonfinal_rtrees (ops : KitFormOps K Kt letters bank Gen)
    (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ) {r r' : Record} {d : ℕ}
    (h : shadedLeafOpAt ops test scale r d = some r') (hf : r.graph.slFinal d = false) :
    r'.rtrees = r.slTreesWithHub d (r.slHubTree d) := by
  obtain ⟨hv, hs⟩ := shadedLeafOpAt_nonfinal_trees ops test scale h hf
  unfold Record.rtrees Record.slTreesWithHub
  rw [hv, hs, List.map_map, List.flatMap_map]
  rfl

end Op

/-! ## The tree of the hub among the trees -/

theorem eraseIdx_set_split {α β : Type} (L : List (α × β)) {i k : ℕ} (hi : i < L.length) (hk : k < L.length)
    (hne : i ≠ k) (c : α) : ∃ A B : List β, ∀ y : β, ((L.set i (c, y)).eraseIdx k).map Prod.snd = A ++ y :: B := by
  obtain ⟨j, hj, e⟩ : ∃ j, j < (L.eraseIdx k).length ∧ ∀ a, (L.set i a).eraseIdx k = (L.eraseIdx k).set j a := by
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact ⟨i, by rw [List.length_eraseIdx_of_lt hk]; omega, fun a => List.eraseIdx_set_gt h⟩
    · exact ⟨i - 1, by rw [List.length_eraseIdx_of_lt hk]; omega, fun a => List.eraseIdx_set_lt h⟩
  refine ⟨((L.eraseIdx k).map Prod.snd).take j, ((L.eraseIdx k).map Prod.snd).drop (j + 1), fun y => ?_⟩
  rw [e, List.map_set, List.set_eq_take_append_cons_drop]
  simp [hj]

/-- **The trees with a given tree of the hub** are the other trees with that tree at one place. -/
theorem Record.slTreesWithHub_split (r : Record) (d : ℕ) (hi : r.slIh d < r.vertexTrees.length)
    (hk : r.slIl d < r.vertexTrees.length) (hne : r.slIh d ≠ r.slIl d) :
    ∃ A B : List RTree, ∀ t : RTree, r.slTreesWithHub d t = A ++ t :: B := by
  obtain ⟨A, B, h⟩ := eraseIdx_set_split r.vertexTrees hi hk hne (r.slHubRoot d)
  exact ⟨A, B ++ (r.stretches.filter fun s => ubKeep r.graph d s.1).flatMap fun s => s.2.map Prod.snd, fun t => by
    unfold Record.slTreesWithHub; rw [h t]; simp⟩

/-- The normal form of the hub is the normal form of its tree before. -/
theorem Record.slHubPre_norm (r : Record) (d : ℕ) :
    ((r.slHubPre d).norm (r.slHubS d)).1 = r.slHubTree d := by
  unfold Record.slHubPre Record.slHubS Record.slHubTree
  cases h : r.graph.slSide d
  · rfl
  · rfl

/-! ## The faces after the normal form of the hub -/

section Faces

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- The steps of the normal form of the hub without its removals. -/
abbrev Record.slHubNS (r : Record) (d : ℕ) : List NormStep :=
  ((r.slHubT d).filter fun x => !x.isStub).map TStep.step

/-- **The faces after the merge, after the normal form of the hub without its removals, have the readings and the
contents of the faces after the move**, when the steps of the move act on the entries of the faces as the steps of
the hub without its removals. -/
theorem Record.slPost_faces (ops : KitFormOps K Kt letters bank Gen)
    (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ) {r r' : Record} {d N : ℕ}
    (hop : shadedLeafOpAt ops test scale r d = some r') (hf : r.graph.slFinal d = false)
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N)
    (hstepO : ∀ i < r.faces.length, i ≠ SymPlGH.Paper.Section14Record.faceOf r (r.graph.L d) →
      ∀ e ∈ (r.faces.getD i ([], [], 0)).2.1,
        NormStep.applyAll (r.slParts d).steps (e.map (r.slRR d)) = NormStep.applyAll (r.slHubNS d) (e.map (r.slRR d)))
    (hstepM : ∀ e ∈ r.slE₁ d :: ((r.slEn d).drop 1).dropLast.dropLast,
      (NormStep.applyAll (r.slParts d).steps (e.map (r.slRR d))).filter
          (fun it => decide (it.key ∉ (r.slStubsH d).map Prod.fst)) =
        NormStep.applyAll (r.slHubNS d) ((e.map (r.slRR d)).filter
          (fun it => decide (it.key ∉ (r.slStubsH d).map Prod.fst)))) :
    r'.faces.map Record.faceRC = (facesAfter (r.slHubNS d) (r.slPostFaces d ops scale N)).map Record.faceRC := by
  obtain ⟨N', hN', -, -, -, hfa⟩ := shadedLeafOpAt_nonfinal ops test scale hop hf
  rw [hN] at hN'
  cases hN'
  rw [hfa]
  set p : RItem → Bool := fun it => decide (it.key ∉ (r.slStubsH d).map Prod.fst) with hp
  apply List.ext_getElem (by simp [facesAfter, Record.slPostFaces])
  intro i h₁ h₂
  have hi : i < r.faces.length := by simpa using h₁
  simp only [List.getElem_map, List.getElem_mapIdx, facesAfter, Record.slPostFaces]
  by_cases hiw : i = SymPlGH.Paper.Section14Record.faceOf r (r.graph.L d)
  · simp only [hiw, ite_true]
    unfold Record.slMerged Record.faceRC renumberFace Record.faceReading
    simp only [List.map_cons, List.map_nil, List.reverse_singleton, List.flatten_cons, List.flatten_nil,
      List.append_nil, Prod.mk.injEq, and_true]
    rw [stubsFilter_eq]
    show ((r.slMents d).map fun e => e.filter p).reverse.flatten =
      NormStep.applyAll (r.slHubNS d) ((r.slReading₀ d).filter p)
    unfold Record.slReading₀ Record.faceReading Record.slMents Record.slMents₀
    simp only
    rw [List.filter_flatten, NormStep.applyAll_flatten, List.map_map, List.map_reverse, List.map_reverse,
      List.map_map, List.map_map]
    congr 2
    refine List.map_congr_left fun e he => ?_
    exact hstepM e he
  · simp only [hiw, ite_false]
    unfold Record.slFi Record.faceRC renumberFace Record.faceReading
    simp only [List.map_map, Prod.mk.injEq, and_true]
    congr 2
    refine List.map_congr_left fun e he => ?_
    simp only [Function.comp]
    exact hstepO i hi hiw e (by rw [List.getD_eq_getElem _ _ hi]; exact he)

end Faces

/-! ## The normal form of the hub on the runs -/

section Run

theorem norm_runD_mid (A B : List RTree) (t : RTree) (s : WordProgram × ℕ)
    (hnd : ((A ++ t :: B).flatMap RTree.keys).Nodup) (hlt : ∀ κ ∈ (A ++ t :: B).flatMap RTree.keys, κ < s.2) :
    NRunD (t.normT s) (treesState (A ++ t :: B) s) (treesState (A ++ (t.norm s).1 :: B) (t.norm s).2.1) := by
  have h := (norm_runD_at (A ++ t :: B) A.length (by simp) s hnd hlt).1
  have e₁ : (A ++ t :: B)[A.length]'(by simp) = t := by simp
  simp only [e₁] at h
  rwa [List.set_append_right _ _ (le_refl _), Nat.sub_self, List.set_cons_zero] at h

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The runs of the diagram go over from the record after the merge to the record after the move** away from the
final digon: the normal form of the hub without its removals is a row of operations that keep the runs of the
diagram (`runs_foldB`), ending at a record with the diagram of the record after the move. -/
theorem Record.slPost_plusRunInvW (ops : KitFormOps K Kt letters bank Gen)
    (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ) {r r' : Record} {d N : ℕ}
    (hop : shadedLeafOpAt ops test scale r d = some r') (hf : r.graph.slFinal d = false)
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N)
    (hstepO : ∀ i < r.faces.length, i ≠ SymPlGH.Paper.Section14Record.faceOf r (r.graph.L d) →
      ∀ e ∈ (r.faces.getD i ([], [], 0)).2.1,
        NormStep.applyAll (r.slParts d).steps (e.map (r.slRR d)) = NormStep.applyAll (r.slHubNS d) (e.map (r.slRR d)))
    (hstepM : ∀ e ∈ r.slE₁ d :: ((r.slEn d).drop 1).dropLast.dropLast,
      (NormStep.applyAll (r.slParts d).steps (e.map (r.slRR d))).filter
          (fun it => decide (it.key ∉ (r.slStubsH d).map Prod.fst)) =
        NormStep.applyAll (r.slHubNS d) ((e.map (r.slRR d)).filter
          (fun it => decide (it.key ∉ (r.slStubsH d).map Prod.fst))))
    (hi : r.slIh d < r.vertexTrees.length) (hk : r.slIl d < r.vertexTrees.length) (hne : r.slIh d ≠ r.slIl d)
    (hnd : ((r.slPostTrees d).flatMap RTree.keys).Nodup)
    (hlt : ∀ κ ∈ (r.slPostTrees d).flatMap RTree.keys, κ < (r.slHubS d).2)
    (hSb : ∀ κ ∈ r.slHubStubKeys d, κ < (r.slHubS d).2)
    (hnd' : ((r'.trees.flatMap RTree.crossT).map Prod.fst).Nodup) (hF : Cat.FlatCat) {lo B : ℕ}
    (hRe : ∃ more, (r.slCl ops scale d N).1.program = ((r.slHubPre d).norm (r.slHubS d)).2.1.1 ++ more)
    (hBe : ((r.slHubPre d).norm (r.slHubS d)).2.1.1.length ≤ B)
    (hab : Record.AbsentAbove (Cat := Cat) (K := K) (r.slPostX d ops scale N) (r.slPostFaces d ops scale N) lo B)
    (hIB : Record.StepInvB Cat K (r.slPostX d ops scale N)
      ((treesState (r.slPostTrees d) (r.slHubS d)).dropKeys (r.slHubStubKeys d)) (r.slPostFaces d ops scale N) B)
    (hlo : lo ≤ (r.slHubS d).1.length)
    (hpc : PiecesOK ((treesState (r.slPostTrees d) (r.slHubS d)).dropKeys (r.slHubStubKeys d)).cits
      (r.slPostFaces d ops scale N))
    (hR : PlusRunInvW Cat K (r.slPostMerge d ops scale N)) : PlusRunInvW Cat K r' := by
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
  set X : Record := r.slPostX d ops scale N with hX
  obtain ⟨rs, σ', hEq, -, hch, hl⟩ := runs_foldB (Cat := Cat) (K := K) (R := X) hF _ (σ₀.dropKeys S) (σe.dropKeys S)
    (r.slPostFaces d ops scale N) hrun hRe hBe hab hIB hlo hpc
  have hW := plusRunInvW_of_links (s := X.withState (σ₀.dropKeys S) (r.slPostFaces d ops scale N)) hR hch
  rw [hl] at hW
  -- the record after the move
  obtain ⟨N', hN', hpr, hex, -, -⟩ := shadedLeafOpAt_nonfinal ops test scale hop hf
  rw [hN] at hN'; cases hN'
  have htrees : r'.trees = A ++ ((r.slHubPre d).norm s₀).1 :: Bt := by
    rw [trees_eq_rtrees, shadedLeafOpAt_nonfinal_rtrees ops test scale hop hf, ← Record.slHubPre_norm]
    exact hAB _
  have hgone : ∀ c ∈ σe.cross, c.1 ∉ S := fun c hc hcS => by
    obtain ⟨p, inv, hm⟩ := hSstub _ hcS
    exact NRunD.stub_gone tr σ₀ σe hrunD _ p inv hm (hSb _ hcS) c hc rfl
  have hSD : Record.SameDiagramM Cat K (X.withState σ' (facesAfter (r.slHubNS d) (r.slPostFaces d ops scale N))) r' := by
    refine Record.sameDiagramM_withState hpr hex
      (Record.slPost_faces ops test scale hop hf hN hstepO hstepM) (fun c => ?_) hnd' (fun x => ?_)
    · rw [(hEq.1 c), htrees]
      show c ∈ σe.cross ↔ c ∈ σe.cross.filter _
      rw [List.mem_filter]
      constructor
      · intro hc; exact ⟨hc, by simpa using hgone c hc⟩
      · exact fun h => h.1
    · rw [(hEq.2.1 x)]
      show x ∈ r'.trees.flatMap RTree.readoutsKND ↔ x ∈ σe.reads
      rw [htrees]; rfl
  exact hSD.plusRunInvWM hW

end Run

end SymPlGH.Paper.Section14Record
