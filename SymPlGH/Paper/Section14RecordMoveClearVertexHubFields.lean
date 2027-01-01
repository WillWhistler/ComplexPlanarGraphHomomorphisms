module

public import SymPlGH.Paper.Section14RecordMoveClearVertexHubSeg

/-!
# The fields of the vertex cleared with its marks (proof of Theorem 14.10, `Clearing`)

The corners off the vertex (`HubClear.seg_other_hub`), the contour of the vertex with its marks dropped
(`HubClear.old_hub`), the renaming of the legs (`HubClear.ren_ltr_hub`, `HubClear.ren_id_hub`), the legs
(`HubClear.legs_hub`) and the inner faces (`HubClear.whites_canonZ_hub`) of the canonical cleared state.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Decision.Even (PlaneMaps)

theorem count_filter_cv {α : Type} [BEq α] [LawfulBEq α] (p : α → Bool) (a : α) (l : List α) :
    (l.filter p).count a = if p a then l.count a else 0 := by
  by_cases h : p a
  · rw [if_pos h]; exact List.count_filter h
  · rw [if_neg h, List.count_eq_zero]
    intro hm
    exact h (List.mem_filter.mp hm).2

/-- The letters of the legs renamed by lists with the same letters. -/
theorem ltr_renameLegs {α : Type} {L : ℕ → α} {A B : List ℕ} (hl : A.length = B.length) (hm : A.map L = B.map L)
    (n : ℕ) : L (renameLegs A B n) = L n := by
  unfold renameLegs
  split_ifs with h
  · have hi : A.idxOf n < A.length := List.idxOf_lt_length_iff.mpr h
    have hi' : A.idxOf n < B.length := hl ▸ hi
    rw [List.getD_eq_getElem _ _ hi']
    have e := List.getElem_of_eq hm (i := A.idxOf n) (by simpa using hi)
    simp only [List.getElem_map, List.getElem_idxOf] at e
    exact e.symm
  · rfl

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt]

namespace HubClear

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {X : OState Dt} {x : Dt} {ds : List Dt} {T : CTree} {blk : StripStack → List ℕ → List (List ℕ × List ℕ)}
  {gs rest : List CTree} (P : HubClear Kt letters decs PM X x ds T blk gs rest)
include P

theorem T_legs_nodup : T.legs.Nodup := by
  have h := P.treeLegs_nodup
  rw [P.verts, List.flatMap_append, List.flatMap_cons] at h
  exact (List.nodup_append.mp (List.nodup_append.mp h).2.1).1

theorem treeLeg_legs {v : VRec Dt} (hv : v ∈ X.verts) {n : ℕ} (hn : n ∈ v.tree.legs) : n ∈ X.legs := by
  have : n ∈ X.objLegs := by
    unfold OState.objLegs
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨v, hv, hn⟩))
  exact P.inv.legs_obj.mem_iff.mp this

theorem ghostLegs_chain {n : ℕ} (h : n ∈ ghostLegs (gs ++ rest)) : n ∈ (gs ++ rest).flatMap CTree.legs := by
  obtain ⟨c, hc, hn⟩ := List.mem_flatMap.mp h
  exact List.mem_flatMap.mpr ⟨c, (List.mem_filter.mp hc).1, hn⟩

/-- The legs of a corner off the vertex are no legs of the chains. -/
theorem seg_off_legs {y : Dt} (hw : X.black y = false) (hy : y ∉ ds) {n : ℕ} (hn : Sum.inl n ∈ X.seg y) :
    n ∉ (gs ++ rest).flatMap CTree.legs := by
  intro hc
  obtain ⟨p, hp, hyp⟩ := List.mem_flatMap.mp (P.inv.records.vertCover y)
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
  have hyv : y ∈ v.ds := by
    rcases List.mem_cons.mp hyp with h | h
    · exfalso
      have h' : y = v.root := h
      have := P.inv.root_black hv
      rw [← h', hw] at this
      cases this
    · exact h
  have hnv : n ∈ v.tree.legs := by
    rw [CTree.legs_eq_items, P.inv.items v hv]
    refine List.mem_filterMap.mpr ⟨Sum.inl n, List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨y, hyv, rfl⟩, ?_⟩, rfl⟩
    simpa [OState.cornerItems, hw] using hn
  rcases List.mem_append.mp (P.chain_legs_perm.mem_iff.mp hc) with h | h
  · have e : v = ⟨x, ds, T⟩ := Decision.Even.Open.eq_of_mem_flatMap_nodup (fun v : VRec Dt => v.tree.legs)
      P.treeLegs_nodup hv P.mem hnv h
    subst e
    exact hy hyv
  · exact P.data.2.2.1.fresh n (P.treeLeg_legs hv hnv) h

/-- **The corners off the vertex are kept.** -/
theorem seg_other_hub {y : Dt} (hw : X.black y = false) (hy : y ∉ ds) :
    (((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).canon Kt).seg y = (X.canon Kt).seg y := by
  obtain ⟨ds', hds', -, -⟩ := P.graftData.ds_head P.invY
  have hds'' : ds = X.S.left⁻¹ x :: ds' := hds'
  have hne : y ≠ X.S.left⁻¹ x := fun h => hy (by rw [hds'', h]; exact List.mem_cons_self)
  rw [P.canonZ_seg_hub, P.segZ, Function.update_of_ne hne]
  simp only [hw, Bool.false_eq_true, ↓reduceIte]
  rw [show (X.rootBareCorners ds (.copy (CForest.ofList (T.pushNF blk [] []).1))
    (cupPairs (T.pushNF blk [] []).2)).1 y = X.cornerItems y from P.ci_off hy, P.canonX_seg]
  have hcy : X.cornerItems y = X.seg y := by simp [OState.cornerItems, hw]
  rw [hcy]
  refine keepFilter_congr_gl fun n hn => ?_
  have hng : n ∉ ghostLegs (gs ++ rest) := fun h => P.seg_off_legs hw hy hn (P.ghostLegs_chain h)
  rw [P.ghostLegsAll_Z, P.ghostLegsAll_X]
  simp only [List.mem_append]
  tauto

/-- **The contour of the vertex in the canonical state is the tree with its marks dropped.** -/
theorem old_hub : (ds.map (X.canon Kt).cornerItems).flatten = T.dropMarks.items := by
  rw [P.pair.items_dropMarks, P.inv.items _ P.mem, List.filter_flatten, List.map_map]
  congr 1
  refine List.map_congr_left fun y hy => ?_
  show (if X.black y then [Sum.inr (X.cname y)] else (X.canon Kt).seg y) = (X.cornerItems y).filter notMark
  unfold OState.cornerItems
  cases hb : X.black y
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [P.canonX_seg]
    unfold keepFilter
    refine List.filter_eq_self.mpr fun i hi => ?_
    have hi' := (List.mem_filter.mp hi).1
    cases i with
    | inl n =>
      have hnT : n ∈ T.legs := by
        rw [CTree.legs_eq_items, P.inv.items _ P.mem]
        refine List.mem_filterMap.mpr ⟨Sum.inl n, List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨y, hy, rfl⟩, ?_⟩, rfl⟩
        simpa [OState.cornerItems, hb] using hi'
      simpa [ghostKeep] using fun hg => P.ghost_not_T hg hnT
    | inr _ => rfl
  · simp only [↓reduceIte]
    have hc := P.inv.cname_mark y hb
    rw [List.filter_singleton]
    simp [notMark, hc.1, hc.2]

/-- The renaming of the legs keeps their letters. -/
theorem ren_ltr_hub {cu₁ M M' cu₂ : List (Word × List ℕ × List ℕ)} {Ax Bx Bn : List ℕ}
    (hH : HubDropAt P cu₁ M M' cu₂ Ax Bx Bn) (n : ℕ) : X.ltr (renameLegs Ax Bx n) = X.ltr n :=
  ltr_renameLegs hH.val.2.1 hH.val.2.2.1 n

/-- The renaming of the legs moves only legs read by the corners of the vertex. -/
theorem ren_id_hub {cu₁ M M' cu₂ : List (Word × List ℕ × List ℕ)} {Ax Bx Bn : List ℕ}
    (hH : HubDropAt P cu₁ M M' cu₂ Ax Bx Bn) (n : ℕ)
    (h : ∀ y ∈ ds, X.black y = false → n ∉ itemLegs ((X.canon Kt).seg y)) : renameLegs Ax Bx n = n := by
  by_cases hA : n ∈ Ax
  · exfalso
    have hnT := hH.ax n hA
    have hm : Sum.inl n ∈ (ds.map X.cornerItems).flatten := by
      rw [← P.inv.items _ P.mem, ← mem_itemLegs, itemLegs, ← CTree.legs_eq_items]; exact hnT
    obtain ⟨l, hl, hnl⟩ := List.mem_flatten.mp hm
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hl
    cases hb : X.black y
    · refine h y hy hb (mem_itemLegs.mpr ?_)
      rw [P.canonX_seg]
      unfold keepFilter
      have hs : Sum.inl n ∈ X.seg y := by simpa [OState.cornerItems, hb] using hnl
      refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hs, by simp [notMark]⟩, ?_⟩
      simpa [ghostKeep] using fun hg => P.ghost_not_T hg hnT
    · simp [OState.cornerItems, hb] at hnl
  · exact renameLegs_of_not_mem Bx hA

/-- **The legs of the canonical cleared state.** -/
theorem legs_hub : ((((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).canon Kt).legs ++ T.legs).Perm
    ((X.canon Kt).legs ++ ((gs ++ rest).filter fun c => !c.isMarkChain).flatMap CTree.legs) := by
  set Z := (X.bigonRootNext x ds T blk).graftOutNext x ds gs rest with hZ
  have e₃ : (Z.canon Kt).legs = (X.legs ++ cupNames (cupPairs (T.pushNF blk [] []).2)).filter
      fun n => !decide (n ∈ Z.strip.ghostLegsAll) := by
    show (Z.strip.legs).filter _ = _
    congr 1
  have e₁ : (X.canon Kt).legs = X.legs.filter fun n => !decide (n ∈ X.strip.ghostLegsAll) := rfl
  have hp := List.filter_append_perm (fun c : CTree => !c.isMarkChain) (gs ++ rest)
  have hch : ((gs ++ rest).flatMap CTree.legs).Perm
      (((gs ++ rest).filter fun c => !c.isMarkChain).flatMap CTree.legs ++ ghostLegs (gs ++ rest)) := by
    have h2 : ((gs ++ rest).filter fun c : CTree => !!c.isMarkChain) = (gs ++ rest).filter CTree.isMarkChain := by
      simp
    refine (hp.flatMap_right CTree.legs).symm.trans ?_
    rw [List.flatMap_append, h2]
    rfl
  rw [e₃, e₁]
  refine List.perm_iff_count.mpr fun a => ?_
  simp only [List.count_append, count_filter_cv]
  have c₁ := hch.count_eq a
  have c₂ := P.chain_legs_perm.count_eq a
  rw [List.count_append] at c₁ c₂
  have hnd : ((gs ++ rest).flatMap CTree.legs).count a ≤ 1 := List.nodup_iff_count_le_one.mp P.chainLegs_nodup a
  by_cases hX : a ∈ X.strip.ghostLegsAll
  · have hZ : a ∈ Z.strip.ghostLegsAll := by
      rw [P.ghostLegsAll_Z]; rw [P.ghostLegsAll_X] at hX
      simp only [List.mem_append] at hX ⊢; tauto
    have hT0 : T.legs.count a = 0 := List.count_eq_zero.mpr (P.ghost_not_T hX)
    have hc0 : (cupNames (cupPairs (T.pushNF blk [] []).2)).count a = 0 := List.count_eq_zero.mpr (P.ghost_not_cups hX)
    simp only [hX, hZ, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    omega
  · have hXf : (!decide (a ∈ X.strip.ghostLegsAll)) = true := by simpa using hX
    by_cases hg : a ∈ ghostLegs (gs ++ rest)
    · have hZ : a ∈ Z.strip.ghostLegsAll := by
        rw [P.ghostLegsAll_Z]; simp only [List.mem_append]; tauto
      have hg1 : 0 < (ghostLegs (gs ++ rest)).count a := List.count_pos_iff.mpr hg
      have hTX : T.legs.count a = X.legs.count a := by
        by_cases hT : a ∈ T.legs
        · rw [List.count_eq_one_of_mem P.T_legs_nodup hT,
            List.count_eq_one_of_mem P.inv.legs_nodup (P.treeLeg_legs P.mem hT)]
        · have hc : a ∈ cupNames (cupPairs (T.pushNF blk [] []).2) := by
            rcases List.mem_append.mp (P.chain_legs_perm.mem_iff.mp (P.ghostLegs_chain hg)) with h | h
            · exact absurd h hT
            · exact h
          rw [List.count_eq_zero.mpr hT, List.count_eq_zero.mpr fun hx => P.data.2.2.1.fresh a hx hc]
      simp only [hZ, hXf, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      omega
    · have hZ : a ∉ Z.strip.ghostLegsAll := by
        rw [P.ghostLegsAll_Z]; rw [P.ghostLegsAll_X] at hX
        simp only [List.mem_append] at hX ⊢; tauto
      have hZf : (!decide (a ∈ Z.strip.ghostLegsAll)) = true := by simpa using hZ
      have hg0 : (ghostLegs (gs ++ rest)).count a = 0 := List.count_eq_zero.mpr hg
      simp only [hZf, hXf, ↓reduceIte]
      omega

theorem whites_canonZ_hub : (((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).canon Kt).whites =
    (X.whites.map fun w => (⟨w.ds, insertCupsAt (orderCups (itemLegs ((X.vertCups₁ P.pre P.post x ds
        (.copy (CForest.ofList (T.pushNF blk [] []).1)) P.ci (cupPairs (T.pushNF blk [] []).2)).deco.reading w.ds))
        (cupPairs (T.pushNF blk [] []).2))
      (itemLegs ((X.vertCups₁ P.pre P.post x ds (.copy (CForest.ofList (T.pushNF blk [] []).1)) P.ci
        (cupPairs (T.pushNF blk [] []).2)).deco.reading w.ds)) w.R⟩ : WRec Dt)).map fun w =>
      ⟨w.ds, ghostCapMap (fun n => Kt.dim (X.ltr n).1)
        ((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).strip.ghostList
        (itemLegs (((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).strip.deco.reading w.ds))
        (itemLegs (((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).strip.canonBase.deco.reading w.ds))
        w.R⟩ := by
  show ((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).strip.whites.map _ = _
  have e : ((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).strip.whites = X.whites.map fun w =>
      (⟨w.ds, insertCupsAt (orderCups (itemLegs ((X.vertCups₁ P.pre P.post x ds
        (.copy (CForest.ofList (T.pushNF blk [] []).1)) P.ci (cupPairs (T.pushNF blk [] []).2)).deco.reading w.ds))
        (cupPairs (T.pushNF blk [] []).2))
      (itemLegs ((X.vertCups₁ P.pre P.post x ds (.copy (CForest.ofList (T.pushNF blk [] []).1)) P.ci
        (cupPairs (T.pushNF blk [] []).2)).deco.reading w.ds)) w.R⟩ : WRec Dt) := by
    show ((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).whites = _
    rw [P.graftEq, bigonRootNext_eq]; rfl
  have hl : ((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).strip.ltr = X.ltr := P.ltr_canonZ
  rw [e, hl]

/-- The chains not over the marks: the grafts, then the rest not over the marks. -/
theorem chS_eq : ((gs ++ rest).filter fun c => !c.isMarkChain) = gs ++ rest.filter fun c => !c.isMarkChain := by
  rw [List.filter_append, List.filter_eq_self.mpr fun g hg => by simp [P.gs_nonmark g hg]]

theorem chS_restHead : ∀ c ∈ (rest.filter fun c => !c.isMarkChain).head?, c.leaves ≠ [] := by
  intro c hc
  cases hr : rest with
  | nil => rw [hr] at hc; simp at hc
  | cons c₀ r' =>
    have h₀ : c₀.isMarkChain = false := P.restNM c₀ (by rw [hr]; rfl)
    rw [hr, List.filter_cons_of_pos (by simp [h₀])] at hc
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hc
    subst hc
    exact P.restHead c₀ (by rw [hr]; rfl)

end HubClear

end SymPlGH.Paper.Section14Record
