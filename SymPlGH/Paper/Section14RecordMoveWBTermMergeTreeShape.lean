module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeDenotesRaw
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeInvCounts

/-!
# The unshaded bigon on records: the shape of the trees the merge reads (Theorem 14.10)

The children of a COPY vertex of a record tree that stands for a cleaned tree of the state with a leaf or a decoder
everywhere have a leaf (`mergedF_live`); so the rest of the vertex of `d` after the chain of the deleted `P`, and the
rest of the vertex of `φ d` after the deleted `Q`, have no leaf only when they are empty. With the facts of the state
before the merge this gives the shape of the trees of the record (`mergeTreeShape_of_state`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Decision.Even (PlaneMaps)
open SymPlGH.Paper.Section14OpenUnmarked

/-- **The children of a matched COPY vertex are live** when the state children are live everywhere. -/
theorem mergedF_live : ∀ {cs CS : CForest}, CForest.MergedF cs CS → CForest.AllLive CS →
    ∀ t ∈ cs.toList, CTree.live t = true
  | _, _, .nil, _, t, ht => by simp [CForest.toList] at ht
  | _, _, .cons t T ts TS hm hms, h, t', ht => by
    simp only [CForest.toList, List.mem_cons] at ht
    rcases ht with rfl | ht
    · rw [hm.live_eq]; exact h.1
    · exact mergedF_live hms h.2.2 t' ht
  | _, _, .splice cs inner rest _ hm, h, t, ht =>
    mergedF_live hm (allLive_forestApp inner rest h.2.1 h.2.2) t ht

/-- **A record forest standing for live children has no leafless rest**: when it has no leaf it is empty. -/
theorem RForest.eq_nil_of_leaves {ws : WordProgram} {nm : Naming} {rest : RForest} {CS : CForest}
    (hm : CForest.MergedF (rest.toCForest ws nm) CS) (hal : CForest.AllLive CS) (hl : rest.leaves = 0) :
    rest = .nil := by
  cases rest with
  | nil => rfl
  | cons t r' =>
    exfalso
    have h := mergedF_live hm hal (t.toCTree ws nm) (by simp [RForest.toCForest, CForest.toList])
    rw [RTree.live_toCTree] at h
    simp only [RForest.leaves] at hl
    simp at h
    omega

/-- **The rest of a COPY vertex after its first child**, in a record tree standing for a cleaned state tree with a
leaf or a decoder everywhere, has no leaf only when it is empty. -/
theorem rest_nil_of_merged {ws : WordProgram} {nm : Naming} {Ar : RTree} {rest : RForest} {A : CTree} {Tg : CForest}
    (hA : ∀ inner, A.clean ≠ .copy inner)
    (h : CTree.Merged ((RTree.equality (.cons Ar rest)).toCTree ws nm) (CTree.copy (.cons A Tg)).clean)
    (hal : CTree.AllLive (CTree.copy (.cons A Tg)).clean) (hl : rest.leaves = 0) : rest = .nil := by
  have hAe : A.clean.isEmptyCopy = false := by
    cases hc : A.clean with
    | copy cs => exact absurd hc (hA cs)
    | _ => rfl
  have hX : (CTree.copy (.cons A Tg)).clean = (CForest.cons A.clean Tg.clean).collapse := by
    rw [CTree.clean_copy]
    simp only [CForest.clean, hAe, Bool.false_eq_true, if_false]
  rw [hX] at h hal
  simp only [RTree.toCTree, RForest.toCForest] at h
  obtain ⟨CS, hCS, hmf⟩ := merged_copy_inv h
  match hT : Tg.clean, hCS, hal with
  | .nil, hCS, _ =>
      simp only [hT, CForest.collapse] at hCS
      exact absurd hCS (hA _)
  | .cons U TS, hCS, hal =>
      simp only [hT, CForest.collapse] at hCS hal
      have hCS' : CS = .cons A.clean (.cons U TS) := (CTree.copy.inj hCS).symm
      subst hCS'
      generalize ha : CForest.cons (Ar.toCTree ws nm) (rest.toCForest ws nm) = cs at hmf
      generalize hb : CForest.cons A.clean (CForest.cons U TS) = CS at hmf
      cases hmf with
      | nil => cases ha
      | cons _ _ _ _ _ h₂ =>
        cases ha; cases hb
        exact RForest.eq_nil_of_leaves h₂ hal.2.2 hl
      | splice _ inner _ _ _ =>
        simp only [CForest.cons.injEq] at hb
        exact absurd hb.1 (hA inner)

theorem allLive_strip_clean {W : Word} {a b : List ℕ} {c : CTree} (h : CTree.AllLive (CTree.strip W a b c).clean) :
    CTree.AllLive c.clean := by
  simp only [CTree.clean] at h
  split at h
  · exact h
  · exact h.2

variable {D : Type} [Fintype D] [DecidableEq D]
variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}

section Rest

variable {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : MergePlan D} (dat : MergeData st pl)

include inv dat in
/-- **The rest of the tree of the vertex of `d` after the chain of `P`** has no leaf only when it is empty. -/
theorem merge_restX_nil {K : RecordKit} {r : Record} {nm : Naming} {e : D ≃ Fin r.graph.count}
    (hD : DenotesE Kt K r nm e (st.strip.canonU Kt)) {ρ : Option (ℕ × ℕ × Bool)}
    (hroot : MergeRootOK r.program nm ρ pl.W pl.a pl.b) :
    ∀ w ∈ r.vertexTrees, w.1 = (e pl.d).val → ∀ (body Ar : RTree) (rest : RForest),
      w.2 = wrapRoot ρ body → body = .equality (.cons Ar rest) → Ar.chainTo (r.mgKzN (e pl.d).val) = true →
      rest.leaves = 0 → rest = .nil := by
  intro w hw hw1 body Ar rest hw2 hbody hAr hl
  obtain ⟨vs, hvp, hvf⟩ := hD.2.1.2.2.2.2.2.1
  obtain ⟨v, hv₀, hve, hM⟩ := forall₂_left_of_mem_mg' hvf hw
  have hv : v ∈ st.verts.map cleanV := by rw [← canonU_strip_verts]; exact hvp.subset hv₀
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
  have hur : u.root = pl.d := by
    apply e.injective; apply Fin.ext
    show (e (cleanV u).root).val = _
    rw [hve, hw1]
  have hux : u = st.mgX pl := by
    have hroots := roots_nodup_mg _ inv.records.vertNodup
    refine List.inj_on_of_nodup_map hroots hu (by rw [dat.verts]; exact List.mem_cons_self) ?_
    rw [hur]; rfl
  subst hux
  -- the cleaned tree has a leaf or a decoder everywhere
  have hpos : 0 < w.2.leaves := by
    rw [hw2, hbody]
    have : 1 ≤ Ar.leaves := by rcases RTree.chainTo_shape hAr with rfl | ⟨κ, p, i, rfl⟩ <;> simp [RTree.leaves]
    cases ρ <;> simp [wrapRoot, RTree.leaves, RForest.leaves] <;> omega
  have hlive : CTree.live (cleanV (st.mgX pl)).tree = true := by
    rw [← CTree.live_clean_norm, ← hM.2.live_eq, RTree.live_toCTree]
    simpa using Nat.ne_of_gt hpos
  have hal := CTree.allLive_clean _ (CTree.allLive_of_noGhost _ hlive (CTree.hasGhost_gclean _))
  have hm := hM.2
  rw [hw2] at hm
  obtain ⟨hk₁, hk₂⟩ := inv.cname_mark _ (dat.black_kz inv)
  obtain ⟨hg, hng⟩ := gclean_stackOn_leaf (st.cname (st.mgKz pl)) pl.ps
  obtain ⟨e₁, -⟩ := cleanTree_copy (stripMarks_stackOn_leaf_of_ne hk₁ hk₂ pl.ps) hg hng pl.Tr
  have hs₁ : (cleanV (st.mgX pl)).tree = .strip pl.W pl.a pl.b (CTree.copy (.cons
      (SymPlGH.Decision.Even.Open.stackOn pl.ps (.leaf (st.cname (st.mgKz pl)))) pl.Tr)).stripMarks.gclean := rfl
  rw [hs₁, stackOn_open, e₁] at hm hal
  have hb := merged_body_of_root hroot (fun e => CTree.clean_strip_ne _ e) hm
  rw [hbody] at hb
  exact rest_nil_of_merged (clean_stackOn_leaf_ne_copy _ pl.ps) hb (allLive_strip_clean hal) hl

include inv dat in
/-- **The rest of the tree of the vertex of `φ d` after the deleted `Q`** has no leaf only when it is empty. -/
theorem merge_restY_nil {K : RecordKit} {r : Record} {nm : Naming} {e : D ≃ Fin r.graph.count}
    (hD : DenotesE Kt K r nm e (st.strip.canonU Kt)) :
    ∀ w ∈ r.vertexTrees, w.1 = (e (facePerm st.S pl.d)).val → ∀ (rest : RForest) (k : ℕ),
      w.2 = .equality (.cons (.corner k) rest) → rest.leaves = 0 → rest = .nil := by
  intro w hw hw1 rest k hw2 hl
  obtain ⟨vs, hvp, hvf⟩ := hD.2.1.2.2.2.2.2.1
  obtain ⟨v, hv₀, hve, hM⟩ := forall₂_left_of_mem_mg' hvf hw
  have hv : v ∈ st.verts.map cleanV := by rw [← canonU_strip_verts]; exact hvp.subset hv₀
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
  have hur : u.root = facePerm st.S pl.d := by
    apply e.injective; apply Fin.ext
    show (e (cleanV u).root).val = _
    rw [hve, hw1]
  have huy : u = st.mgY pl := by
    have hroots := roots_nodup_mg _ inv.records.vertNodup
    refine List.inj_on_of_nodup_map hroots hu (by rw [dat.verts]; exact List.mem_cons_of_mem _ List.mem_cons_self) ?_
    rw [hur]; rfl
  subst huy
  have hpos : 0 < w.2.leaves := by rw [hw2]; simp [RTree.leaves, RForest.leaves]
  have hlive : CTree.live (cleanV (st.mgY pl)).tree = true := by
    rw [← CTree.live_clean_norm, ← hM.2.live_eq, RTree.live_toCTree]
    simpa using Nat.ne_of_gt hpos
  have hal := CTree.allLive_clean _ (CTree.allLive_of_noGhost _ hlive (CTree.hasGhost_gclean _))
  have hm := hM.2
  rw [hw2] at hm
  obtain ⟨hk₁, hk₂⟩ := inv.cname_mark _ (dat.black_kb inv)
  obtain ⟨hg, hng⟩ := gclean_stackOn_leaf (st.cname (st.mgKb pl)) []
  obtain ⟨e₁, -⟩ := cleanTree_copy (stripMarks_stackOn_leaf_of_ne hk₁ hk₂ []) hg hng pl.Ty
  simp only [stackOn] at e₁
  have hs₁ : (cleanV (st.mgY pl)).tree = (CTree.copy (.cons (.leaf (st.cname (st.mgKb pl))) pl.Ty)).stripMarks.gclean :=
    rfl
  rw [hs₁, e₁] at hm hal
  have hA : ∀ inner, (CTree.leaf (st.cname (st.mgKb pl))).clean ≠ .copy inner := fun inner => by simp [CTree.clean]
  exact rest_nil_of_merged (Ar := .corner k) hA hm hal hl

end Rest

section Shape

variable {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : MergePlan D} (dat : MergeData st pl)

include inv dat in
/-- **The shape of the trees of the record before the merge, read off the state.** -/
theorem mergeTreeShape_of_state (hsup : Supply st.ltr) {ds₀ : List D} (hp : st.pieces = [.face ds₀])
    {K : RecordKit} {r : Record} {nm : Naming} {e : D ≃ Fin r.graph.count}
    (hD : DenotesE Kt K r nm e (st.strip.canonU Kt)) (hS : StageInv K letters r) (vis : Bool)
    (hshape : MergeShape r nm (e pl.d).val (r.mgRoot (e pl.d).val vis) pl.W pl.a pl.b) :
    MergeTreeShape r (e pl.d).val vis := by
  set i := (e pl.d).val with hi
  have hL : ∀ x, (e (st.S.left x)).val = r.graph.left.getD (e x) 0 := hD.2.1.1
  have hR : ∀ x, (e (st.S.right x)).val = r.graph.right.getD (e x) 0 := hD.2.1.2.1
  have hu₀ : UInv Kt letters decs PM st.strip := OState.uinv_strip inv hsup hp
  have huc : UInv Kt letters decs PM (st.strip.canonU Kt) := uinv_canonU hu₀ hp
  have hF : r.graph.F i = (e (facePerm st.S pl.d)).val := DartCode.F_enum e hL hR pl.d
  have hne : facePerm st.S pl.d ≠ pl.d := fun h =>
    dat.xy_apart inv (z := pl.d) List.mem_cons_self (by rw [h]; exact List.mem_cons_self)
  have hvx : cleanV (st.mgX pl) ∈ (st.strip.canonU Kt).verts := by
    rw [canonU_strip_verts, dat.verts]; exact List.mem_cons_self
  have hvy : cleanV (st.mgY pl) ∈ (st.strip.canonU Kt).verts := by
    rw [canonU_strip_verts, dat.verts]; exact List.mem_cons_of_mem _ List.mem_cons_self
  -- the colours of the disk and of its edges
  have hdisk : [pl.d, facePerm st.S pl.d] ∈ st.whites.map (·.ds) ++ facePieces st.pieces := by
    refine List.mem_append_left _ ?_
    rw [dat.whites]; exact List.mem_cons_self
  have hdw : st.C.faceColour pl.d = false := (inv.white_face hdisk).2 _ List.mem_cons_self
  have hφw : st.C.faceColour (facePerm st.S pl.d) = false := (inv.white_face hdisk).2 _ (by simp)
  have hRd : st.C.faceColour (st.S.right pl.d) = true := by
    have hb : (st.S.right pl.d :: pl.Fx) ∈ st.blacks := by rw [dat.blacks]; exact List.mem_cons_self
    exact (inv.records.blackCycle _ hb).2 _ List.mem_cons_self
  have hRφ : st.C.faceColour (st.S.right (facePerm st.S pl.d)) = true := by
    have hb : (st.S.right (facePerm st.S pl.d) :: pl.Fy) ∈ st.blacks := by
      rw [dat.blacks]; exact List.mem_cons_of_mem _ List.mem_cons_self
    exact (inv.records.blackCycle _ hb).2 _ List.mem_cons_self
  have hcf : ∀ x, st.fringes x = [] → (st.strip.canonU Kt).fringes x = [] := fun x hx => by
    show (if x ∈ st.blacks.flatten then fringeClean (st.fringes x) else st.fringes x) = []
    rw [hx]; split <;> rfl
  -- the records of the two vertices
  have hxds : (cleanV (st.mgX pl)).ds = st.S.left⁻¹ pl.d :: st.mgKz pl :: pl.dsX := rfl
  have hyds : (cleanV (st.mgY pl)).ds = st.S.right pl.d :: st.mgKb pl :: pl.dsY := rfl
  obtain ⟨hk1, hk2, hl1, hl2, hrest⟩ := mg_roots_kept hD huc pl.d hvx hvy rfl hxds rfl hyds
    (dat.right_phi inv) hne
  have hkzkb : r.graph.mgKz i ≠ r.graph.mgKb i := by
    have hkz : r.graph.mgKz i = (e (st.mgKz pl)).val := by
      show r.graph.Linv (r.graph.Linv (e pl.d).val) = _
      rw [DartCode.Linv_enum e hL, DartCode.Linv_enum e hL]; rfl
    have hkb : r.graph.mgKb i = (e (st.mgKb pl)).val := by
      show r.graph.Linv (r.graph.R (e pl.d).val) = _
      rw [show r.graph.R (e pl.d).val = (e (st.S.right pl.d)).val from (hR pl.d).symm, DartCode.Linv_enum e hL]; rfl
    rw [hkz, hkb]
    intro h
    have h' : st.mgKz pl = st.mgKb pl := e.injective (Fin.ext h)
    have := rec_root_eq_of_mem huc hvx hvy (z := st.mgKz pl) (by simp [cleanV, OState.mgX])
      (by rw [h']; simp [cleanV, OState.mgY])
    exact hne (by simpa [cleanV, OState.mgX, OState.mgY] using this.symm)
  -- the tree of the vertex of `d` is the tree found
  have hTX : ∀ w ∈ r.vertexTrees, w.1 = i → r.mgTreeX i = w.2 := by
    intro w hw hw1
    obtain ⟨w₀, hf₀⟩ : ∃ w₀, r.vertexTrees.find? (fun v => decide (v.1 = i)) = some w₀ :=
      Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨w, hw, by simp [hw1]⟩)
    have hw₀ : w₀ ∈ r.vertexTrees := List.mem_of_find?_eq_some hf₀
    have hw₀1 : w₀.1 = i := by simpa using List.find?_some hf₀
    have := List.inj_on_of_nodup_map (mg_roots_nodup hD huc) hw₀ hw (hw₀1.trans hw1.symm)
    unfold Record.mgTreeX; rw [hf₀, this]; rfl
  refine
    { treeX := hshape.treeX
      treeY := hshape.treeY
      roots_nodup := mg_roots_nodup hD huc
      roots_kept := ⟨hk1, hk2, hkzkb, hl1, hl2, hrest⟩
      mem_i := mg_root_mem hD hvx
      mem_F := by rw [hF]; exact mg_root_mem hD hvy
      F_ne := by rw [hF]; exact fun h => hne (e.injective (Fin.ext h))
      dropped := mg_dropped hD hS pl.d hdw hφw (hcf _ dat.fringe₁) (hcf _ dat.fringe₂)
      kept := mg_kept hD huc hS pl.d hdw hRd hRφ
      vleaf := ?_
      dead := ?_
      vleafF := ?_ }
  · intro w hw hw1
    obtain ⟨body, Ar, rest, hw2, hbody, hAr⟩ := hshape.treeX w hw hw1
    rw [hw2, dropAt_wrapRoot]
    by_cases hpos : 0 < (wrapRoot (r.mgRoot i vis) (body.dropEq (r.mgKzN i))).leaves
    · exact Or.inl hpos
    · cases hρ : r.mgRoot i vis with
      | some x =>
        refine Or.inr (Or.inr ⟨rfl, ?_⟩)
        rw [hρ] at hpos
        rw [show (wrapRoot (some x) body).dropAt true (r.mgKzN i) = wrapRoot (some x) (body.dropEq (r.mgKzN i)) from
          dropAt_wrapRoot (some x) (r.mgKzN i) body]
        omega
      | none =>
        refine Or.inr (Or.inl ?_)
        rw [hρ] at hpos hw2
        simp only [wrapRoot] at hpos ⊢
        rcases hbody with rfl | rfl
        · simp only [RTree.dropEq, hAr, ite_true] at hpos ⊢
          have hrl : rest.leaves = 0 := by rw [RForest.collapseR_leaves'] at hpos; omega
          rw [merge_restX_nil inv dat hD (ρ := none) (by rw [← hρ]; exact hshape.root) w hw hw1 _ Ar rest
            hw2 rfl hAr hrl]
          rfl
        · exact RTree.dropEq_chain hAr
  · intro x hρ hl
    obtain ⟨w, hw, hw1⟩ : ∃ w ∈ r.vertexTrees, w.1 = i := List.mem_map.mp (mg_root_mem hD hvx)
    obtain ⟨body, Ar, rest, hw2, hbody, hAr⟩ := hshape.treeX w hw hw1
    have hT := hTX w hw hw1
    rw [hρ] at hw2
    have hdrop : (r.mgTreeX i).dropAt true (r.mgKzN i) = wrapRoot (some x) (body.dropEq (r.mgKzN i)) := by
      rw [hT, hw2]; exact dropAt_wrapRoot (some x) (r.mgKzN i) body
    have hnil : body.dropEq (r.mgKzN i) = .equality .nil := by
      rcases hbody with rfl | rfl
      · simp only [RTree.dropEq, hAr, ite_true]
        rw [hdrop] at hl
        simp only [wrapRoot, RTree.leaves, RTree.dropEq, hAr, ite_true, RForest.collapseR_leaves'] at hl
        rw [merge_restX_nil inv dat hD (ρ := some x) (by rw [← hρ]; exact hshape.root) w hw hw1 _ Ar rest
          hw2 rfl hAr hl]
        rfl
      · exact RTree.dropEq_chain hAr
    refine ⟨by rw [hdrop, hnil]; rfl, ?_⟩
    obtain ⟨rest', hrest'⟩ := dat.dsX_head inv
    have halt := dat.alt_x inv
    rw [hrest'] at halt
    have hvds : (cleanV (st.mgX pl)).ds = st.S.left⁻¹ pl.d :: st.S.left⁻¹ (st.S.left⁻¹ pl.d) ::
        st.S.left⁻¹ (st.S.left⁻¹ (st.S.left⁻¹ pl.d)) :: rest' := by rw [hxds, hrest']; rfl
    have halt' : st.black (st.mgBeyond pl) = false ∧ ∀ y, rest'.head? = some y → st.black y = true := by
      have h3 := halt.2.2
      cases rest' with
      | nil => exact ⟨h3, fun y hy => by simp at hy⟩
      | cons z zs =>
        have h3' : st.black (st.mgBeyond pl) = false ∧ st.black z = true ∧ AltDarts st.black zs := h3
        refine ⟨h3'.1, fun y hy => ?_⟩
        simp only [List.head?_cons, Option.some.injEq] at hy
        subst hy
        exact h3'.2.1
    have hdsX := halt'.2
    exact mgV_head_of_dead hD huc hS pl.d vis x hρ (dat.black_kz inv) hvx rfl hvds
      (CTree.hasGhost_gclean _) halt.1 halt'.1 hdsX hshape (by rw [← hρ]; exact hshape.root)
      (fun w' hw' hw'1 => by rw [← hTX w' hw' hw'1]; exact hl)
  · intro w hw hw1
    obtain ⟨body, rest, hw2, hbody⟩ := hshape.treeY w hw hw1
    rcases hbody with rfl | rfl
    · simp only [hw2, RTree.dropAt, Bool.false_eq_true, ite_false, RTree.dropEq, RTree.chainTo, ite_true,
        decide_true]
      by_cases hpos : 0 < rest.collapseR.leaves
      · exact Or.inl hpos
      · refine Or.inr ?_
        rw [merge_restY_nil inv dat hD w hw (by rw [hw1, hF]) rest _ hw2 (by rw [RForest.collapseR_leaves'] at hpos; omega)]
        rfl
    · right
      rw [hw2]
      simp [RTree.dropAt, RTree.dropEq, RTree.chainTo]

end Shape

end SymPlGH.Paper.Section14Record
