module

public import SymPlGH.Paper.Section14RecordMoveShadedCornersRun
public import SymPlGH.Paper.Section14RecordMoveShadedOtherContent
public import SymPlGH.Paper.Section14RecordMoveShadedFacesCloseBlocks

/-!
# The contents after the shaded bigon from the corners of the bigon (proof of Lemma 14.23, `Boxes`)

From the corners of the black bigon of the state (`SbCorners`), whichever face across the bigon is the outer face:
the new entries are runs of the grafted trees (`SbCorners.x_graft_parts`, `SbCorners.y_graft_parts`), every entry of
the merged face before the normal forms has the right shape (`SbCorners.entries_ok`), the removed crossings stand in
blocks of the merged reading (`SbCorners.closeBlocks_of`), and the contents of the merged face and of the other faces
after the move with its forms read the strings of their readings (`SbCorners.F_merged_content`,
`SbCorners.F_other_content`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked
open Record

section Contents

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {c : D}

/-- **The parts of the new entry of `w₁`, re-keyed, is a run of the grafted tree of `x`** before its normal form: after the
stretch at its head, the run from a corner (or the start) to the end of the contour. -/
theorem SbCorners.x_graft_parts (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r) (hs : StageInv K letters r) {d : ℕ} {e₀ : D} {pl : BBPlan D}
    (C : SbCorners K r nm e st c e₀ pl) (he₀ : (e e₀).val = r.graph.sbE₁ d) (hS : SBShape r d) :
    ∃ (S₁ Le Re : List RItem) (CA : List (RItem ⊕ ℕ)) (c₁ : Option ℕ),
      (r.sbE₁' d).map (r.sbRR d) = S₁ ++ (Le ++ (r.sbParts d).xg.ritems ++ Re) ∧
      (∃ w, S₁ = r.stretchItems (r.graph.R w) ∧ w ∈ (r.sbF₁ d).1 ∧ w ≠ r.graph.sbQ d) ∧
      (r.sbParts d).vx.1.2.citems = CA ++ Le.map Sum.inl ++ .inr (r.graph.sbCname (r.graph.sbP d)) :: Re.map Sum.inl ∧
      (r.sbTx₀ d).citems = CA ++ (Le ++ (r.sbParts d).xg.ritems ++ Re).map Sum.inl ∧ LeftEnd c₁ CA := by
  obtain ⟨S₁, Le, CA, c₁, hhead, ⟨w, hw, hwF, hwQ⟩, hcit, hLE, hkL, hkR⟩ := C.x_graft hd hu hI hs he₀ hS
  set ρ : RItem → RItem := fun it => it.reroot r.sbKeyBound (r.sbParts d).vx.2 with hρ
  set Re := ((r.sbG₂ d).2.1.getLastD []).drop (stretchItemsOf (r.sbParts d).J).length with hRe
  have hdis := sb_xy_keys_disjoint hI hS
  have hrrX : ∀ it : RItem, it.key ∈ (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2.keys →
      r.sbRR d it = ρ it := by
    intro it hit
    unfold Record.sbRR
    rw [RItem.reroot_of_not_mem (keys := (r.sbParts d).vy.2) fun hm => hdis hit (sb_vy_keys _ hm)]
  have hrrG : ∀ it ∈ (r.sbParts d).xg.ritems, r.sbRR d it = it := by
    intro it hit
    have hxg : (r.sbParts d).xg = xgR (2 * r.sbKeyBound) (r.sbParts d).sI.1 ((r.sbParts d).J ++ (r.sbParts d).I) :=
      rfl
    rw [hxg] at hit
    rcases xgR_items_key _ _ _ it hit with h | ⟨f, hf, hk⟩
    · exact Record.sbRR_of_ge hI d (by rw [h]; omega)
    · exact Record.sbRR_hang hI d hf hk
  have hxgc : (r.sbParts d).xg.citems = (r.sbParts d).xg.ritems.map Sum.inl :=
    RTree.citems_of_cornerless (xgR_cornerNames _ _ _ hS.hangFree)
  have hSrr : S₁.map (r.sbRR d) = S₁ := by rw [hw]; exact sbRR_stretchItems hI d _
  refine ⟨S₁, Le.map ρ, Re.map ρ, CA, c₁, ?_, ⟨w, hw, hwF, hwQ⟩, hcit, ?_, hLE⟩
  · show ((r.sbG₁ d).2.1.headD [] ++ (r.sbParts d).xg.ritems ++ Re).map (r.sbRR d) = _
    rw [hhead, List.map_append, List.map_append, List.map_append,
      List.map_congr_left fun it hit => hrrX it (hkL it hit),
      List.map_congr_left hrrG, List.map_id'' (fun _ => rfl),
      List.map_congr_left fun it hit => hrrX it (hkR it hit)]
    rw [hSrr]; simp only [List.append_assoc]
  · have hcnt := hS.cornerP
    rw [← RTree.citems_corners, hcit] at hcnt
    have hCA : Sum.inr (r.graph.sbCname (r.graph.sbP d)) ∉ CA := by
      intro hm
      have : r.graph.sbCname (r.graph.sbP d) ∈ CA.filterMap fun x => x.getRight? := List.mem_filterMap.mpr ⟨_, hm, rfl⟩
      simp only [List.filterMap_append, List.filterMap_cons, Sum.getRight?_inr, List.count_append,
        List.count_cons_self] at hcnt
      have := List.count_pos_iff.mpr this
      omega
    show (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2).citems = _
    rw [RTree.citems_sbSubstCorner, hcit, List.flatMap_append, List.flatMap_append, List.flatMap_cons,
      flatMap_substCitem_of_not_mem _ _ CA hCA, flatMap_substCitem_map_inl, flatMap_substCitem_map_inl]
    simp only [substCitem, ite_true, hxgc, List.map_append, List.append_assoc]

/-- **The new entry of `w₁`, re-keyed, is a run of the grafted tree of `x`**
before its normal form: after the
stretch at its head, the run from a corner (or the start) to the end of the contour. -/
theorem SbCorners.x_graft_run (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r) (hs : StageInv K letters r) {d : ℕ} {e₀ : D} {pl : BBPlan D}
    (C : SbCorners K r nm e st c e₀ pl) (he₀ : (e e₀).val = r.graph.sbE₁ d) (hS : SBShape r d) :
    ∃ (S₁ G : List RItem) (CA : List (RItem ⊕ ℕ)) (c₁ : Option ℕ),
      (r.sbE₁' d).map (r.sbRR d) = S₁ ++ G ∧ (r.sbTx₀ d).citems = CA ++ G.map Sum.inl ∧ LeftEnd c₁ CA := by
  obtain ⟨S, Le, Re, CA, c₁, h₁, -, -, h₃, h₄⟩ := C.x_graft_parts hd hu hI hs he₀ hS
  exact ⟨S, _, CA, c₁, h₁, h₃, h₄⟩

/-- **The parts of the new entry of `w₂`, re-keyed, is a run of the grafted tree of `y`** before its normal form: after the
stretch at its head, the run from a corner (or the start) to the end of the contour. -/
theorem SbCorners.y_graft_parts (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r) (hs : StageInv K letters r) {d : ℕ} {e₀ : D} {pl : BBPlan D}
    (C : SbCorners K r nm e st c e₀ pl) (he₀ : (e e₀).val = r.graph.sbE₁ d) (hS : SBShape r d) :
    ∃ (S₂ Le Re : List RItem) (CA : List (RItem ⊕ ℕ)) (c₁ : Option ℕ),
      (r.sbE₂' d).map (r.sbRR d) = S₂ ++ (Le ++ (r.sbParts d).yg.ritems ++ Re) ∧
      (∃ w, S₂ = r.stretchItems (r.graph.R w) ∧ w ∈ (r.sbF₂ d).1 ∧ w ≠ r.graph.sbP d) ∧
      (r.sbParts d).vy.1.2.citems = CA ++ Le.map Sum.inl ++ .inr (r.graph.sbCname (r.graph.sbQ d)) :: Re.map Sum.inl ∧
      (r.sbTy₀ d).citems = CA ++ (Le ++ (r.sbParts d).yg.ritems ++ Re).map Sum.inl ∧ LeftEnd c₁ CA := by
  obtain ⟨S₂, Le, CA, c₁, hhead, ⟨w, hw, hwF, hwQ⟩, hcit, hLE, hkL, hkR⟩ := C.y_graft hd hu hI hs he₀ hS
  set ρ : RItem → RItem := fun it => it.reroot r.sbKeyBound (r.sbParts d).vy.2 with hρ
  set Re := ((r.sbG₁ d).2.1.getLastD []).drop (stretchItemsOf (r.sbParts d).I).length with hRe
  have hdis := sb_xy_keys_disjoint hI hS
  obtain ⟨hxl, -⟩ := Record.sb_pathKeys_lt hI d
  have hrrY : ∀ it : RItem, it.key ∈ (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2.keys →
      r.sbRR d it = ρ it := by
    intro it hit
    unfold Record.sbRR
    refine RItem.reroot_of_not_mem fun hm => ?_
    rcases RItem.reroot_key_cases r.sbKeyBound (r.sbParts d).vy.2 it with h | h
    · rw [h] at hm
      exact hdis (sb_vx_keys _ hm) hit
    · rw [h] at hm
      have := hxl _ hm
      omega
  have hrrG : (r.sbParts d).yg.ritems.map (r.sbRR d) = (r.sbParts d).yg.ritems := by
    conv_rhs => rw [← List.map_id (r.sbParts d).yg.ritems]
    refine List.map_congr_left fun it hit => ?_
    have hlen : (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1).length ≤
        ((List.range (r.sbParts d).sL.1.length).map fun i => 2 * r.sbKeyBound + 1 + i).length := by
      have h := (leftNodes_length (r.sbParts d).sI.2 ((r.sbParts d).J ++ (r.sbParts d).I)).2
      have h' : (r.sbParts d).sL.1.length = (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1).length := h
      rw [List.length_map, List.length_range, h']
    rcases ygR_items_key' _ _ _ hlen it hit with h | ⟨f, hf, hk⟩
    · obtain ⟨i, -, hi⟩ := List.mem_map.mp h
      exact Record.sbRR_of_ge hI d (by omega)
    · exact Record.sbRR_hang hI d hf hk
  have hygc : (r.sbParts d).yg.citems = (r.sbParts d).yg.ritems.map Sum.inl :=
    RTree.citems_of_cornerless (ygR_cornerNames _ _ _ hS.hangFree)
  have hSrr : S₂.map (r.sbRR d) = S₂ := by rw [hw]; exact sbRR_stretchItems hI d _
  refine ⟨S₂, Le.map ρ, Re.map ρ, CA, c₁, ?_, ⟨w, hw, hwF, hwQ⟩, hcit, ?_, hLE⟩
  · show ((r.sbG₂ d).2.1.headD [] ++ (r.sbParts d).yg.ritems ++ Re).map (r.sbRR d) = _
    rw [hhead, List.map_append, List.map_append, List.map_append,
      List.map_congr_left fun it hit => hrrY it (hkL it hit), hrrG,
      List.map_congr_left fun it hit => hrrY it (hkR it hit)]
    rw [hSrr]; simp only [List.append_assoc]
  · have hcnt := hS.cornerQ
    rw [← RTree.citems_corners, hcit] at hcnt
    have hCA : Sum.inr (r.graph.sbCname (r.graph.sbQ d)) ∉ CA := by
      intro hm
      have : r.graph.sbCname (r.graph.sbQ d) ∈ CA.filterMap fun x => x.getRight? := List.mem_filterMap.mpr ⟨_, hm, rfl⟩
      simp only [List.filterMap_append, List.filterMap_cons, Sum.getRight?_inr, List.count_append,
        List.count_cons_self] at hcnt
      have := List.count_pos_iff.mpr this
      omega
    show (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2).citems = _
    rw [RTree.citems_sbSubstCorner, hcit, List.flatMap_append, List.flatMap_append, List.flatMap_cons,
      flatMap_substCitem_of_not_mem _ _ CA hCA, flatMap_substCitem_map_inl, flatMap_substCitem_map_inl]
    simp only [substCitem, ite_true, hygc, List.map_append, List.append_assoc]

/-- **The new entry of `w₂`, re-keyed, is a run of the grafted tree of `y`**
before its normal form: after the
stretch at its head, the run from a corner (or the start) to the end of the contour. -/
theorem SbCorners.y_graft_run (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r) (hs : StageInv K letters r) {d : ℕ} {e₀ : D} {pl : BBPlan D}
    (C : SbCorners K r nm e st c e₀ pl) (he₀ : (e e₀).val = r.graph.sbE₁ d) (hS : SBShape r d) :
    ∃ (S₂ G : List RItem) (CA : List (RItem ⊕ ℕ)) (c₁ : Option ℕ),
      (r.sbE₂' d).map (r.sbRR d) = S₂ ++ G ∧ (r.sbTy₀ d).citems = CA ++ G.map Sum.inl ∧ LeftEnd c₁ CA := by
  obtain ⟨S, Le, Re, CA, c₁, h₁, -, -, h₃, h₄⟩ := C.y_graft_parts hd hu hI hs he₀ hS
  exact ⟨S, _, CA, c₁, h₁, h₃, h₄⟩

/-- **The face of `Q_y` is the face of a white region of the state.** -/
theorem SbCorners.face₁_match (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r) (hs : StageInv K letters r) {d : ℕ} {e₀ : D} {pl : BBPlan D}
    (C : SbCorners K r nm e st c e₀ pl) (he₀ : (e e₀).val = r.graph.sbE₁ d) :
    ∃ (fds : List D) (R : List ℕ → ℂ) (reading : List (ℕ ⊕ ℕ)),
      FaceMatch K r nm e st.frame.dc.entry st.ltr (r.sbF₁ d) fds R reading ∧ ∀ w ∈ fds, st.C.faceColour w = false := by
  have he := C.he
  set S₀ := (st.liftAt c).bbNorm e₀ with hS₀
  obtain ⟨w₁ds, ⟨j₁, hW₁⟩, ⟨f, hf, Rw₁, rdw₁, hm⟩, hwwhite, -⟩ := C.face₁
  have hx₁ : S₀.bbRe₁ pl = st.S.right e₀ := by show S₀.S.right pl.e₁ = _; rw [he]; rfl
  have hRx : ∀ z, (e (st.S.right z)).val = r.graph.R (e z).val := fun z => hd.2.1.2.1 z
  have hQ : (e (S₀.bbRe₁ pl)).val = r.graph.sbQ d := by rw [hx₁, hRx, he₀]; rfl
  have hxw₁ : S₀.bbRe₁ pl ∈ w₁ds :=
    List.mem_rotate.mp (hW₁ ▸ List.mem_append_right _ (List.mem_singleton_self _))
  have hm₀ := hm
  obtain ⟨-, j, t, hds, -, -⟩ := hm
  have hQf : r.graph.sbQ d ∈ f.1 := by
    rw [← hQ]; rw [hds, List.mem_rotate] at hxw₁; exact mem_face_of_dartsOf e hxw₁
  have hff : r.sbF₁ d = f := (faceOf_getD hI.facesNodup.1 hf hQf).1
  rw [hff]
  exact ⟨_, _, _, hm₀, hwwhite⟩

/-- **The face of `P_x` is the face of a white region of the state.** -/
theorem SbCorners.face₂_match (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r) (hs : StageInv K letters r) {d : ℕ} {e₀ : D} {pl : BBPlan D}
    (C : SbCorners K r nm e st c e₀ pl) (he₀ : (e e₀).val = r.graph.sbE₁ d) :
    ∃ (fds : List D) (R : List ℕ → ℂ) (reading : List (ℕ ⊕ ℕ)),
      FaceMatch K r nm e st.frame.dc.entry st.ltr (r.sbF₂ d) fds R reading ∧ ∀ w ∈ fds, st.C.faceColour w = false := by
  have he := C.he
  set S₀ := (st.liftAt c).bbNorm e₀ with hS₀
  obtain ⟨w₂ds, ⟨j₂, hW₂⟩, ⟨f, hf, Rw₂, rdw₂, hm⟩, hwwhite, -⟩ := C.face₂
  have hx₂ : S₀.bbRe₂ pl = st.S.right (SymPlGH.Decision.Even.Open.facePerm st.S e₀) := by
    show S₀.S.right (SymPlGH.Decision.Even.Open.facePerm S₀.S pl.e₁) = _; rw [he]; rfl
  have hRx : ∀ z, (e (st.S.right z)).val = r.graph.R (e z).val := fun z => hd.2.1.2.1 z
  have hFx : ∀ z, (e (SymPlGH.Decision.Even.Open.facePerm st.S z)).val = r.graph.F (e z).val := sb_enum_face hd.2.1.1 hd.2.1.2.1
  have hP : (e (S₀.bbRe₂ pl)).val = r.graph.sbP d := by rw [hx₂, hRx, hFx, he₀]; rfl
  have hxw₂ : S₀.bbRe₂ pl ∈ w₂ds :=
    List.mem_rotate.mp (hW₂ ▸ List.mem_append_right _ (List.mem_singleton_self _))
  have hm₀ := hm
  obtain ⟨-, j, t, hds, -, -⟩ := hm
  have hPf : r.graph.sbP d ∈ f.1 := by
    rw [← hP]; rw [hds, List.mem_rotate] at hxw₂; exact mem_face_of_dartsOf e hxw₂
  have hff : r.sbF₂ d = f := (faceOf_getD hI.facesNodup.1 hf hPf).1
  rw [hff]
  exact ⟨_, _, _, hm₀, hwwhite⟩

/-- **An entry of a face across the bigon has the right shape** (proof of Lemma 14.23, `Boxes`): at a dart other
than `Q_y` and `P_x`, when none of its items, re-keyed, stands in the two new entries. -/
theorem SbCorners.entry_ok (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r) (hs : StageInv K letters r) {d : ℕ} {e₀ : D} {pl : BBPlan D}
    (C : SbCorners K r nm e st c e₀ pl) (he₀ : (e e₀).val = r.graph.sbE₁ d) (hS : SBShape r d) (hFS : SBFaceShape r d)
    (hdc : d < r.graph.count) (hFd : r.graph.F d < r.graph.count)
    (hRR : ∀ x < r.graph.count, r.graph.R x < r.graph.count ∧ r.graph.R (r.graph.R x) = x)
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {fds : List D} {R : List ℕ → ℂ}
    {reading : List (ℕ ⊕ ℕ)} (hm : FaceMatch K r nm e st.frame.dc.entry st.ltr f fds R reading)
    (hwhite : ∀ w ∈ fds, st.C.faceColour w = false) {k : ℕ} (hk : k < f.2.1.length)
    (hQ : f.1[k]'(by rw [← hI.facesNodup.2.2 f hf]; exact hk) ≠ r.graph.sbQ d)
    (hP : f.1[k]'(by rw [← hI.facesNodup.2.2 f hf]; exact hk) ≠ r.graph.sbP d)
    (havoid : ∀ a ∈ f.2.1[k], r.sbRR d a ∉ (r.sbE₁' d).map (r.sbRR d) ∧ r.sbRR d a ∉ (r.sbE₂' d).map (r.sbRR d)) :
    r.SbEntryOK d ((f.2.1[k]).map (r.sbRR d)) := by
  have hlen := hI.facesNodup.2.2 f hf
  have hlt : ∀ i ∈ f.1, i < r.graph.count := fun i hi => hI.facesNodup.2.1 f hf i hi
  have hval := dartsOf_val_norm e f.1 hlt
  have hlenD : (dartsOf e f.1).length = f.1.length := by
    have := congrArg List.length hval; simpa using this
  obtain ⟨u, A, B, hu', -, tr, htr, G, hent, hDl⟩ := entry_delim hd hu hs hf hm hwhite k hk (by omega)
  have hw : (e (st.S.right ((dartsOf e f.1)[k]'(by omega)))).val = r.graph.R (f.1[k]'(by omega)) := by
    rw [hd.2.1.2.1]
    congr 1
    have h1 := List.getElem_of_eq hval (i := k) (by simp; omega)
    simpa using h1
  have hkeep := sb_keep_R hI d hFS hdc hFd hRR hf (List.getElem_mem _) hQ hP
  have hS' := sb_stretch_alone hI d hS hkeep
  have hav : ∀ a ∈ G, r.sbRR d a ∉ (r.sbE₁' d).map (r.sbRR d) ∧ r.sbRR d a ∉ (r.sbE₂' d).map (r.sbRR d) :=
    fun a ha => havoid a (by rw [hent]; exact List.mem_append_right _ ha)
  rw [hent, List.map_append, hw]
  refine ⟨_, G.map (r.sbRR d), rfl, fun it hit => ?_, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hit
    rw [(hS' a ha).2]; exact (hS' a ha).1
  obtain ⟨i, hi, hti⟩ := List.getElem_of_mem htr
  have hGi : ∀ a ∈ G, a ∈ tr.ritems := mem_ritems_of_delim hDl
  by_cases hix : i = (r.sbParts d).ix
  · by_cases hG0 : G = []
    · exact .inl (by simp [hG0])
    · refine .inr (.inl ?_)
      obtain ⟨S₁, Le, Re, CA, c₁, heq, -, hparts, -, hLE⟩ :=
        C.x_graft_parts hd hu hI hs he₀ hS
      have htrX : (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2 = tr := by
        subst hix; rw [List.getD_eq_getElem _ _ hi, hti]
      rw [← htrX] at hDl
      have hcn := vertex_cornerNames_nodup hd hu (w := r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil))
        (by subst hix; rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
      refine sb_x_old_run hI d hS hDl hcn hparts hLE hG0 fun a ha => ⟨fun hm => (hav a ha).1 ?_,
        fun hm => (hav a ha).1 ?_⟩
      · rw [heq]; simp [hm]
      · rw [heq]; simp [hm]
  · by_cases hiy : i = (r.sbParts d).iy
    · by_cases hG0 : G = []
      · exact .inl (by simp [hG0])
      · refine .inr (.inr ?_)
        obtain ⟨S₂, Le, Re, CA, c₁, heq, -, hparts, -, hLE⟩ :=
          C.y_graft_parts hd hu hI hs he₀ hS
        have htrY : (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2 = tr := by
          subst hiy; rw [List.getD_eq_getElem _ _ hi, hti]
        rw [← htrY] at hDl
        have hcn := vertex_cornerNames_nodup hd hu (w := r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil))
          (by subst hiy; rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
        refine sb_y_old_run hI d hS hDl hcn hparts hLE hG0 fun a ha => ⟨fun hm => (hav a ha).2 ?_,
          fun hm => (hav a ha).2 ?_⟩
        · rw [heq]; simp [hm]
        · rw [heq]; simp [hm]
    · refine .inl fun it hit => ?_
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hit
      have hat : a ∈ (r.vertexTrees[i]).2.ritems := by rw [hti]; exact hGi a ha
      have := sb_vertex_alone hI d hS hi hix hiy a hat
      rw [this.2]; exact this.1

/-- **Every entry of the merged face before the normal forms has the right shape** (proof of Lemma 14.23, `Boxes`). -/
theorem SbCorners.entries_ok (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r) (hs : StageInv K letters r) {d : ℕ} {e₀ : D} {pl : BBPlan D}
    (C : SbCorners K r nm e st c e₀ pl) (he₀ : (e e₀).val = r.graph.sbE₁ d) (hS : SBShape r d) (hFS : SBFaceShape r d)
    (hdc : d < r.graph.count) (hFd : r.graph.F d < r.graph.count)
    (hRR : ∀ x < r.graph.count, r.graph.R x < r.graph.count ∧ r.graph.R (r.graph.R x) = x) :
    ∀ l ∈ (r.sbE₁' d :: ((r.sbG₁ d).2.1.drop 1).dropLast) ++ (r.sbE₂' d :: ((r.sbG₂ d).2.1.drop 1).dropLast),
      r.SbEntryOK d (l.map (r.sbRR d)) := by
  have h₁ : r.sbF₁ d ∈ r.faces := by
    unfold Record.sbF₁; rw [List.getD_eq_getElem _ _ hFS.i₁_lt]; exact List.getElem_mem _
  have h₂ : r.sbF₂ d ∈ r.faces := by
    unfold Record.sbF₂; rw [List.getD_eq_getElem _ _ hFS.i₂_lt]; exact List.getElem_mem _
  have hPn : r.graph.sbP d ∉ (r.sbF₁ d).1 := fun hm =>
    hFS.ne (sb_face_idx_unique hI.facesNodup.1 ([], [], 0) hFS.i₁_lt hFS.i₂_lt hm hFS.p_mem)
  have hQn : r.graph.sbQ d ∉ (r.sbF₂ d).1 := fun hm =>
    hFS.ne (sb_face_idx_unique hI.facesNodup.1 ([], [], 0) hFS.i₁_lt hFS.i₂_lt hFS.q_mem hm)
  -- the items at distinct places, re-keyed, are distinct
  have hn := sb_rr_nodup hI hS hFS hdc hFd hRR
  rw [List.map_append, List.map_append] at hn
  have hB : ((sbB r d).map (RItem.keySide ∘ r.sbRR d)).Nodup := by
    rw [← List.map_map]; exact (List.nodup_append.mp hn).2.1
  unfold sbB at hB
  simp only [List.flatten_append, List.flatten_cons] at hB
  set E₁ := r.sbE₁' d
  set E₂ := r.sbE₂' d
  set M₁ := ((r.sbG₁ d).2.1.drop 1).dropLast
  set M₂ := ((r.sbG₂ d).2.1.drop 1).dropLast
  have notin : ∀ {a : RItem} {E : List RItem}, (∀ b ∈ E, (RItem.keySide ∘ r.sbRR d) a ≠ (RItem.keySide ∘ r.sbRR d) b) →
      r.sbRR d a ∉ E.map (r.sbRR d) := fun h hm => by
    obtain ⟨b, hb, e⟩ := List.mem_map.mp hm
    exact h b hb (by simp [Function.comp_def, e])
  have av₁ : ∀ l ∈ M₁, ∀ a ∈ l, r.sbRR d a ∉ E₁.map (r.sbRR d) ∧ r.sbRR d a ∉ E₂.map (r.sbRR d) := by
    intro l hl a ha
    have haM : a ∈ M₁.flatten := List.mem_flatten.mpr ⟨l, hl, ha⟩
    refine ⟨notin fun b hb => ?_, notin fun b hb => ?_⟩
    · have := map_nodup_apart (A := E₁) (B := M₁.flatten ++ (E₂ ++ M₂.flatten)) (by simpa [List.append_assoc] using hB) hb
        (List.mem_append_left _ haM)
      exact fun e => this e.symm
    · exact map_nodup_apart (A := E₁ ++ M₁.flatten) (B := E₂ ++ M₂.flatten) (by simpa [List.append_assoc] using hB)
        (List.mem_append_right _ haM) (List.mem_append_left _ hb)
  have av₂ : ∀ l ∈ M₂, ∀ a ∈ l, r.sbRR d a ∉ E₁.map (r.sbRR d) ∧ r.sbRR d a ∉ E₂.map (r.sbRR d) := by
    intro l hl a ha
    have haM : a ∈ M₂.flatten := List.mem_flatten.mpr ⟨l, hl, ha⟩
    refine ⟨notin fun b hb => ?_, notin fun b hb => ?_⟩
    · have := map_nodup_apart (A := E₁) (B := M₁.flatten ++ (E₂ ++ M₂.flatten)) (by simpa [List.append_assoc] using hB) hb
        (List.mem_append_right _ (List.mem_append_right _ haM))
      exact fun e => this e.symm
    · have := map_nodup_apart (A := E₁ ++ M₁.flatten ++ E₂) (B := M₂.flatten)
        (by simpa [List.append_assoc] using hB) (List.mem_append_right _ hb) haM
      exact fun e => this e.symm
  -- an entry of a face across the bigon
  have mid : ∀ {f : List ℕ × List (List RItem) × ℕ} {X₀ : ℕ}, f ∈ r.faces → X₀ ∈ f.1 →
      (∃ (fds : List D) (R : List ℕ → ℂ) (reading : List (ℕ ⊕ ℕ)),
        FaceMatch K r nm e st.frame.dc.entry st.ltr f fds R reading ∧ ∀ w ∈ fds, st.C.faceColour w = false) →
      (∀ w ∈ f.1, w ≠ X₀ → w ≠ r.graph.sbQ d ∧ w ≠ r.graph.sbP d) →
      ∀ l ∈ ((f.2.1.rotate (f.1.idxOf X₀ + 1)).drop 1).dropLast,
        (∀ a ∈ l, r.sbRR d a ∉ E₁.map (r.sbRR d) ∧ r.sbRR d a ∉ E₂.map (r.sbRR d)) → r.SbEntryOK d (l.map (r.sbRR d)) := by
    intro f X₀ hf hX ⟨fds, R, reading, hm, hwhite⟩ hne l hl hav
    have hlen := hI.facesNodup.2.2 f hf
    have hq : f.1.idxOf X₀ < f.2.1.length := by rw [hlen]; exact List.idxOf_lt_length_of_mem hX
    obtain ⟨k, hk, hkq, rfl⟩ := rotate_middle_index f.2.1 _ hq hl
    have hndf : f.1.Nodup := (List.nodup_flatMap.mp hI.facesNodup.1).1 f hf
    have hX' : f.1[k]'(by omega) ≠ X₀ := fun e' => by
      have hq' : f.1.idxOf X₀ < f.1.length := List.idxOf_lt_length_of_mem hX
      have e2 : f.1[f.1.idxOf X₀] = X₀ := List.getElem_idxOf hq'
      exact hkq ((List.Nodup.getElem_inj_iff hndf).mp (e'.trans e2.symm))
    obtain ⟨hQ, hP⟩ := hne _ (List.getElem_mem _) hX'
    exact C.entry_ok hd hu hI hs he₀ hS hFS hdc hFd hRR hf hm hwhite hk hQ hP hav
  intro l hl
  simp only [List.mem_append, List.mem_cons] at hl
  rcases hl with (rfl | hl) | (rfl | hl)
  · -- the new entry of `w₁`
    obtain ⟨S₁, Le, Re, CA, c₁, heq, ⟨w, hw, hwF, hwQ⟩, -, htx, hLE⟩ :=
      C.x_graft_parts hd hu hI hs he₀ hS
    have hk := sb_keep_R hI d hFS hdc hFd hRR h₁ hwF hwQ (fun e' => hPn (e' ▸ hwF))
    refine ⟨S₁, Le ++ (r.sbParts d).xg.ritems ++ Re, heq, fun it hit => ?_, .inr (.inl ⟨c₁, none, CA, [], ?_, hLE,
      rfl⟩)⟩
    · rw [hw] at hit; exact (sb_stretch_alone hI d hS hk it hit).1
    · rw [htx]; simp
  · exact mid h₁ hFS.q_mem (C.face₁_match hd hu hI hs he₀)
      (fun w hw hne => ⟨hne, fun e' => hPn (e' ▸ hw)⟩) l hl (av₁ l hl)
  · obtain ⟨S₂, Le, Re, CA, c₁, heq, ⟨w, hw, hwF, hwP⟩, -, htx, hLE⟩ :=
      C.y_graft_parts hd hu hI hs he₀ hS
    have hk := sb_keep_R hI d hFS hdc hFd hRR h₂ hwF (fun e' => hQn (e' ▸ hwF)) hwP
    refine ⟨S₂, Le ++ (r.sbParts d).yg.ritems ++ Re, heq, fun it hit => ?_, .inr (.inr ⟨c₁, none, CA, [], ?_, hLE,
      rfl⟩)⟩
    · rw [hw] at hit; exact (sb_stretch_alone hI d hS hk it hit).1
    · rw [htx]; simp
  · exact mid h₂ hFS.p_mem (C.face₂_match hd hu hI hs he₀)
      (fun w hw hne => ⟨fun e' => hQn (e' ▸ hw), hne⟩) l hl (av₂ l hl)

/-- **The merged face after the normal forms reads the merged reading** (proof of Lemma 14.23, `Boxes`): the strings
of the items of the merged reading before the normal forms, without the removed crossings, are the strings after the
move of the reading of the merged face. -/
theorem SbCorners.merged_words (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r) (hs : StageInv K letters r) {d : ℕ} {e₀ : D} {pl : BBPlan D}
    (C : SbCorners K r nm e st c e₀ pl) (he₀ : (e e₀).val = r.graph.sbE₁ d) (hS : SBShape r d) (hFS : SBFaceShape r d)
    (hdc : d < r.graph.count) (hFd : r.graph.F d < r.graph.count)
    (hRR : ∀ x < r.graph.count, r.graph.R x < r.graph.count ∧ r.graph.R (r.graph.R x) = x) :
    (stubsFilter (NormStep.stubs (r.sbParts d).steps) (r.sbReading₀ d)).flatMap (r.sbV d) =
      (Record.faceReading (r.sbMerged d)).flatMap (r.sb d).itemWord :=
  sb_merged_words_of_entries hI d hS (C.entries_ok hd hu hI hs he₀ hS hFS hdc hFd hRR)

/-- **No item of the merged reading before the normal forms that is not a side has the key of a removed crossing**
(proof of Lemma 14.23). -/
theorem SbCorners.reading₀_stub_sides (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r) (hs : StageInv K letters r) {d : ℕ} {e₀ : D} {pl : BBPlan D}
    (C : SbCorners K r nm e st c e₀ pl) (he₀ : (e e₀).val = r.graph.sbE₁ d) (hS : SBShape r d) (hFS : SBFaceShape r d)
    (hdc : d < r.graph.count) (hFd : r.graph.F d < r.graph.count)
    (hRR : ∀ x < r.graph.count, r.graph.R x < r.graph.count ∧ r.graph.R (r.graph.R x) = x) :
    ∀ x ∈ NormStep.stubs (r.sbParts d).steps, ∀ it ∈ r.sbReading₀ d, it.key = x.1 → it.side.isSome = true := by
  have hE := C.entries_ok hd hu hI hs he₀ hS hFS hdc hFd hRR
  have hknd := List.nodup_append.mp (sb_pre_keys_nodup hI d hS)
  intro x hx it hit hkey
  rw [sb_stubs_dead] at hx
  have hxk : x.1 ∈ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2).keys ∨
      x.1 ∈ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2).keys := by
    rcases List.mem_append.mp hx with h | h
    · exact .inl (RTree.mem_deadCross_keys (List.mem_map_of_mem h))
    · exact .inr (RTree.mem_deadCross_keys (List.mem_map_of_mem h))
  unfold Record.sbReading₀ Record.faceReading at hit
  simp only [List.mem_flatten, List.mem_reverse, List.mem_map] at hit
  obtain ⟨_, ⟨l, hl, rfl⟩, hit⟩ := hit
  obtain ⟨S, G, heq, hS', hG⟩ := hE l hl
  have untouched : ∀ it, r.SbUntouched d it → it.key = x.1 → False := by
    intro it hu' e'
    obtain ⟨t, -, -, -, h₁, h₂⟩ := hu'
    rcases hxk with h | h
    · exact h₁ (e' ▸ h)
    · exact h₂ (e' ▸ h)
  rw [heq] at hit
  rcases List.mem_append.mp hit with h | h
  · exact absurd hkey (untouched it (hS' it h))
  rcases hG with hG | ⟨c₁, c₂, hG⟩ | ⟨c₁, c₂, hG⟩
  · exact absurd hkey (untouched it (hG it h))
  · have hr := mem_ritems_of_delim hG it h
    rcases List.mem_append.mp hx with hx' | hx'
    · exact RTree.dead_side _ hknd.1 x hx' it hr hkey
    · exact absurd (hkey ▸ RTree.key_mem_of_ritems_norm _ it hr) fun hm =>
        hknd.2.2 _ hm _ (RTree.mem_deadCross_keys (List.mem_map_of_mem hx')) rfl
  · have hr := mem_ritems_of_delim hG it h
    rcases List.mem_append.mp hx with hx' | hx'
    · exact absurd (hkey ▸ RTree.key_mem_of_ritems_norm _ it hr) fun hm =>
        hknd.2.2 _ (RTree.mem_deadCross_keys (List.mem_map_of_mem hx')) _ hm rfl
    · exact RTree.dead_side _ hknd.2.1 x hx' it hr hkey

/-- **The merged face of the move with its forms reads the merged reading** (proof of Lemma 14.23, `Boxes`): as
`Record.sb_merged_words`, the strings after the move with its forms. -/
theorem SbCorners.F_merged_words (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r) (hs : StageInv K letters r) {d : ℕ} {e₀ : D} {pl : BBPlan D}
    (C : SbCorners K r nm e st c e₀ pl) (he₀ : (e e₀).val = r.graph.sbE₁ d) (hS : SBShape r d) (hFS : SBFaceShape r d)
    (hdc : d < r.graph.count) (hFd : r.graph.F d < r.graph.count)
    (hRR : ∀ x < r.graph.count, r.graph.R x < r.graph.count ∧ r.graph.R (r.graph.R x) = x)
    {Kt₂ : OpenKit} {letters₂ : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt₂ letters₂ bank Gen) :
    (stubsFilter (NormStep.stubs (r.sbParts d).steps) (r.sbReading₀ d)).flatMap (r.sbV d) =
      (Record.faceReading (r.sbMerged d)).flatMap (r.sbF d ops).itemWord := by
  rw [C.merged_words hd hu hI hs he₀ hS hFS hdc hFd hRR]
  refine List.flatMap_congr fun it hit => ?_
  have hmem : it ∈ (r.sb d).allItems :=
    List.mem_flatMap.mpr ⟨r.sbMerged d, sb_merged_mem r d, by simpa [Record.faceReading] using hit⟩
  obtain ⟨t, ht, hit'⟩ := List.mem_flatMap.mp (sb_itemsOfTrees hI hS it hmem)
  have hn := (RTree.mem_ritems t (sb_trees_fine hI d t ht).1 it hit').2
  rw [Record.itemWord_eq, Record.itemWord_eq]
  obtain ⟨more, hm, -⟩ := sbF_program r d ops
  show _ = wordOf (r.sbF d ops).program _ it
  rw [hm, wordOf_append _ hn]
  rfl

/-- **The removed crossings stand in blocks of the merged reading before the normal forms**, given that the items of
the reading have distinct keys and sides and that no item without a side has the key of a removed crossing. -/
theorem SbCorners.closeBlocks_of (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r) (hs : StageInv K letters r) {d : ℕ}
    {e₀ : D} {pl : BBPlan D} (C : SbCorners K r nm e st c e₀ pl) (he₀ : (e e₀).val = r.graph.sbE₁ d) (hS : SBShape r d)
    (hK₁ : ((r.sbReading₀ d).map RItem.keySide).Nodup)
    (hK₂ : ∀ x ∈ NormStep.stubs (r.sbParts d).steps, ∀ it ∈ r.sbReading₀ d, it.key = x.1 → it.side.isSome = true) :
    ∀ i (hi : i < (NormStep.stubs (r.sbParts d).steps).length),
      CloseBlock (NormStep.stubs (r.sbParts d).steps)[i]
        (((NormStep.stubs (r.sbParts d).steps).take i).map Prod.fst) (r.sbReading₀ d) := by
  intro i hi
  set l := NormStep.stubs (r.sbParts d).steps with hldef
  have hl : l = (r.sbTx₀ d).deadCross ++ (r.sbTy₀ d).deadCross := Record.sb_stubs r d
  have hnd := Record.sb_stub_keys_nodup hI d hS
  obtain ⟨hsfx, hsfy⟩ := sb_vx_stubFree hI d
  obtain ⟨S₁, Lx, Rx, CAx, c₁x, hE₁, -, hvx, -, hLEx⟩ := C.x_graft_parts hd hu hI hs he₀ hS
  obtain ⟨S₂, Ly, Ry, CAy, c₁y, hE₂, -, hvy, -, hLEy⟩ := C.y_graft_parts hd hu hI hs he₀ hS
  have hread := sbReading₀_eq r d
  rw [hE₁, hE₂] at hread
  set M₂ := (((r.sbG₂ d).2.1.drop 1).dropLast.reverse.map fun e => e.map (r.sbRR d)).flatten
  set M₁ := (((r.sbG₁ d).2.1.drop 1).dropLast.reverse.map fun e => e.map (r.sbRR d)).flatten
  have hxg : (r.sbParts d).xg.citems = (r.sbParts d).xg.ritems.map Sum.inl :=
    RTree.citems_of_cornerless (xgR_cornerNames _ _ _ hS.hangFree)
  have hyg : (r.sbParts d).yg.citems = (r.sbParts d).yg.ritems.map Sum.inl :=
    RTree.citems_of_cornerless (ygR_cornerNames _ _ _ hS.hangFree)
  have hcx : ((r.sbParts d).vx.1.2.citems.filterMap fun x => x.getRight?).count
      (r.graph.sbCname (r.graph.sbP d)) = 1 := by
    rw [RTree.citems_corners]; exact hS.cornerP
  have hcy : ((r.sbParts d).vy.1.2.citems.filterMap fun x => x.getRight?).count
      (r.graph.sbCname (r.graph.sbQ d)) = 1 := by
    rw [RTree.citems_corners]; exact hS.cornerQ
  have hmem : l[i] ∈ (r.sbTx₀ d).deadCross ++ (r.sbTy₀ d).deadCross := hl ▸ List.getElem_mem hi
  have hfin : ∀ (W₁ B W₂ : List RItem) (Cs : List (ℕ × ℕ × Bool)),
      r.sbReading₀ d = W₁ ++ nearI l[i] :: (B ++ farI l[i] :: W₂) →
      (∀ it ∈ B, it.key ∈ Cs.map Prod.fst) → (∀ κ ∈ Cs.map Prod.fst, κ ∈ (l.take i).map Prod.fst) →
      CloseBlock l[i] ((l.take i).map Prod.fst) (r.sbReading₀ d) := by
    intro W₁ B W₂ Cs hR hB hC
    exact ⟨W₁, B, W₂, hR, no_other_key hR hK₁ (hK₂ _ (List.getElem_mem hi)), fun it hit => hC _ (hB it hit)⟩
  rcases List.mem_append.mp hmem with hx | hx
  · obtain ⟨A, Z, Cs, e, hD⟩ := RTree.dead_subst _ _ _ hsfx (by rw [hS.cornerP]) hx
    obtain ⟨W₁, B, W₂, hb, hBk⟩ := block_of_case hD hxg hvx hLEx hcx
    have hl' : l = A ++ Cs ++ l[i] :: (Z ++ (r.sbTy₀ d).deadCross) :=
      hl.trans (by rw [show (r.sbTx₀ d).deadCross = _ from e]; simp)
    have ht := take_of_keys_nodup hnd hl' hi rfl
    refine hfin (M₂ ++ (S₂ ++ (Ly ++ (r.sbParts d).yg.ritems ++ Ry)) ++ M₁ ++ S₁ ++ W₁) B W₂ Cs ?_ hBk ?_
    · rw [hread, hb]; simp
    · intro κ hκ; rw [ht]; simp only [List.map_append, List.mem_append]; exact .inr hκ
  · obtain ⟨A, Z, Cs, e, hD⟩ := RTree.dead_subst _ _ _ hsfy (by rw [hS.cornerQ]) hx
    obtain ⟨W₁, B, W₂, hb, hBk⟩ := block_of_case hD hyg hvy hLEy hcy
    have hl' : l = ((r.sbTx₀ d).deadCross ++ A) ++ Cs ++ l[i] :: Z :=
      hl.trans (by rw [show (r.sbTy₀ d).deadCross = _ from e]; simp)
    have ht := take_of_keys_nodup hnd hl' hi rfl
    refine hfin (M₂ ++ S₂ ++ W₁) B (W₂ ++ (M₁ ++ (S₁ ++ (Lx ++ (r.sbParts d).xg.ritems ++ Rx)))) Cs ?_ hBk ?_
    · rw [hread, hb]; simp
    · intro κ hκ; rw [ht]; simp only [List.map_append, List.mem_append]; exact .inr hκ

/-- **An entry of a face other than the two across the bigon, after the move, merges its old strings in neighbouring
blocks** (proof of Lemma 14.23, `Boxes`). -/
theorem SbCorners.other_entry_coarse (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r) (hs : StageInv K letters r) {d : ℕ} {e₀ : D} {pl : BBPlan D}
    (C : SbCorners K r nm e st c e₀ pl) (he₀ : (e e₀).val = r.graph.sbE₁ d) (hS : SBShape r d) (hFS : SBFaceShape r d)
    (hdc : d < r.graph.count) (hFd : r.graph.F d < r.graph.count)
    (hRR : ∀ x < r.graph.count, r.graph.R x < r.graph.count ∧ r.graph.R (r.graph.R x) = x)
    (hblk : ∀ i (hi : i < (NormStep.stubs (r.sbParts d).steps).length),
      CloseBlock (NormStep.stubs (r.sbParts d).steps)[i]
        (((NormStep.stubs (r.sbParts d).steps).take i).map Prod.fst) (r.sbReading₀ d))
    {i : ℕ} (hi : i < r.faces.length) (hi₁ : i ≠ Section14Record.faceOf r (r.graph.sbQ d)) (hi₂ : i ≠ Section14Record.faceOf r (r.graph.sbP d))
    {l : List RItem} (hl : l ∈ (r.faces[i]).2.1) :
    Coarsens (l.map r.itemWord) ((NormStep.applyAll (r.sbParts d).steps (l.map (r.sbRR d))).map (r.sb d).itemWord) := by
  set f := r.faces[i] with hfdef
  have hf : f ∈ r.faces := List.getElem_mem hi
  have hlen := hI.facesNodup.2.2 f hf
  obtain ⟨fds, R, reading, hm, hwhite⟩ := face_match_of_mem hd hu f hf
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl
  have hfi : r.faces.getD i ([], [], 0) = f := by rw [List.getD_eq_getElem _ _ hi]
  have hQ : f.1[k]'(by omega) ≠ r.graph.sbQ d := fun e' => hi₁ (sb_face_idx_unique hI.facesNodup.1 ([], [], 0)
    hi hFS.i₁_lt (by rw [hfi, ← e']; exact List.getElem_mem _) hFS.q_mem)
  have hP : f.1[k]'(by omega) ≠ r.graph.sbP d := fun e' => hi₂ (sb_face_idx_unique hI.facesNodup.1 ([], [], 0)
    hi hFS.i₂_lt (by rw [hfi, ← e']; exact List.getElem_mem _) hFS.p_mem)
  -- the items of the face among the old items of the other faces
  have hO : ∀ a ∈ f.2.1[k], a ∈ sbO r d := by
    intro a ha
    unfold sbO
    refine List.mem_flatMap.mpr ⟨r.faces.getD i ([], [], 0), List.mem_map.mpr ⟨i, ?_, rfl⟩, ?_⟩
    · simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]; exact ⟨hi, hi₁, hi₂⟩
    · rw [hfi]; exact List.mem_flatten.mpr ⟨_, List.getElem_mem _, ha⟩
  have hn := sb_rr_nodup hI hS hFS hdc hFd hRR
  rw [List.map_map] at hn
  have apart : ∀ a ∈ f.2.1[k], ∀ b ∈ sbB r d, (r.sbRR d a).keySide ≠ (r.sbRR d b).keySide := fun a ha b hb =>
    map_nodup_apart (g := RItem.keySide ∘ r.sbRR d) hn (hO a ha) hb
  have hB₁ : ∀ b ∈ r.sbE₁' d, b ∈ sbB r d := fun b hb => List.mem_flatten.mpr ⟨_, by simp, hb⟩
  have hB₂ : ∀ b ∈ r.sbE₂' d, b ∈ sbB r d := fun b hb => List.mem_flatten.mpr ⟨_, by simp, hb⟩
  have hav : ∀ a ∈ f.2.1[k], r.sbRR d a ∉ (r.sbE₁' d).map (r.sbRR d) ∧
      r.sbRR d a ∉ (r.sbE₂' d).map (r.sbRR d) := by
    intro a ha
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · obtain ⟨b, hb, e'⟩ := List.mem_map.mp hm
      exact apart a ha b (hB₁ b hb) (by rw [e'])
    · obtain ⟨b, hb, e'⟩ := List.mem_map.mp hm
      exact apart a ha b (hB₂ b hb) (by rw [e'])
  have hOK := C.entry_ok hd hu hI hs he₀ hS hFS hdc hFd hRR hf hm hwhite (by omega) hQ hP hav
  have hco := sb_entry_coarse hI d hS hOK
  rw [sb_entry_clean hI d hS hOK] at hco
  -- no side of a removed crossing among the items of the face
  have hfil : ((f.2.1[k]).map (r.sbRR d)).filter (fun it => decide (it.key ∉ r.sbStubKeys d)) =
      (f.2.1[k]).map (r.sbRR d) := by
    refine List.filter_eq_self.mpr fun it hit => ?_
    simp only [decide_eq_true_eq]
    intro hmem
    obtain ⟨x, hx, hxk⟩ := List.mem_map.mp hmem
    have hside := sb_entry_stub_side hI d hS hOK x hx it hit hxk.symm
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hit
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨A, B', C, hrd, -, -⟩ := hblk j hj
    -- the side in the merged reading
    obtain ⟨y, hy, hyks⟩ : ∃ y ∈ r.sbReading₀ d, y.keySide = (r.sbRR d a).keySide := by
      rcases hs : (r.sbRR d a).side with _ | s
      · rw [hs] at hside; simp at hside
      · cases s
        · refine ⟨nearI (NormStep.stubs (r.sbParts d).steps)[j], by rw [hrd]; simp, ?_⟩
          simp [RItem.keySide, nearI, hs, hxk]
        · refine ⟨farI (NormStep.stubs (r.sbParts d).steps)[j], by rw [hrd]; simp, ?_⟩
          simp [RItem.keySide, farI, hs, hxk]
    unfold Record.sbReading₀ Record.faceReading at hy
    simp only [List.mem_flatten, List.mem_reverse, List.mem_map] at hy
    obtain ⟨_, ⟨l', hl', rfl⟩, hy⟩ := hy
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
    exact apart a ha b (List.mem_flatten.mpr ⟨l', hl', hb⟩) hyks.symm
  rw [hfil] at hco
  refine hco.of_eq ?_ rfl
  rw [List.map_map]
  exact List.map_congr_left fun a ha => Record.sbV_rr hI d
    (List.mem_flatMap.mpr ⟨f, hf, List.mem_flatten.mpr ⟨_, List.getElem_mem _, ha⟩⟩)

/-- **The content of a face other than the two across the bigon, after the shaded bigon with its forms** (proof of
Lemma 14.23, `Boxes`): its old items, regrouped as the normal forms merge them, have the letters of the items of the
face after the move, and it reads their strings. -/
theorem SbCorners.F_other_content (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r) (hs : StageInv K letters r) {d : ℕ} {e₀ : D} {pl : BBPlan D}
    (C : SbCorners K r nm e st c e₀ pl) (he₀ : (e e₀).val = r.graph.sbE₁ d) (hS : SBShape r d) (hFS : SBFaceShape r d)
    (hdc : d < r.graph.count) (hFd : r.graph.F d < r.graph.count)
    (hRR : ∀ x < r.graph.count, r.graph.R x < r.graph.count ∧ r.graph.R (r.graph.R x) = x)
    (hblk : ∀ i (hi : i < (NormStep.stubs (r.sbParts d).steps).length),
      CloseBlock (NormStep.stubs (r.sbParts d).steps)[i]
        (((NormStep.stubs (r.sbParts d).steps).take i).map Prod.fst) (r.sbReading₀ d))
    (hK : K.DetachedLocal) {Kt₂ : OpenKit} {letters₂ : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt₂ letters₂ bank Gen)
    {i : ℕ} (hi : i < r.faces.length) (hi₁ : i ≠ Section14Record.faceOf r (r.graph.sbQ d))
    (hi₂ : i ≠ Section14Record.faceOf r (r.graph.sbP d)) :
    (∃ its : List (List Item), (r.sbF d ops).exprLegs K (r.faces[i]).2.2 = some ([], its.flatten) ∧
      List.Forall₂ (fun (it : RItem) (l : List Item) => (itemsWord (r.sbF d ops).program l).length =
        ((r.sbF d ops).program.word it.node).length)
        (Record.faceReading (renumberFace (ubKeep r.graph d) ((r.faces[i]).1,
          (r.faces[i]).2.1.map fun e => NormStep.applyAll (r.sbParts d).steps (e.map (r.sbRR d)), (r.faces[i]).2.2)))
        its) ∧
    (nodeValue K (r.sbF d ops) (r.faces[i]).2.2).tgt =
      (Record.faceReading (renumberFace (ubKeep r.graph d) ((r.faces[i]).1,
        (r.faces[i]).2.1.map fun e => NormStep.applyAll (r.sbParts d).steps (e.map (r.sbRR d)), (r.faces[i]).2.2))).flatMap
        (r.sbF d ops).itemWord := by
  set f := r.faces[i] with hfdef
  have hf : f ∈ r.faces := List.getElem_mem hi
  set f' := renumberFace (ubKeep r.graph d) (f.1, f.2.1.map fun e => NormStep.applyAll (r.sbParts d).steps
    (e.map (r.sbRR d)), f.2.2) with hf'
  have hread : Record.faceReading f' = (f.2.1.map fun e => NormStep.applyAll (r.sbParts d).steps
      (e.map (r.sbRR d))).reverse.flatten := rfl
  -- the face after the move
  have hf'mem : f' ∈ (r.sb d).faces := by
    have : f' ∈ r.sbOthers d := by
      unfold Record.sbOthers
      refine List.mem_map.mpr ⟨i, ?_, ?_⟩
      · simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]; exact ⟨hi, hi₁, hi₂⟩
      · simp only [List.getD_eq_getElem _ _ hi]; rfl
    rw [sb_faces]
    split
    · exact List.mem_cons_of_mem _ this
    · exact List.mem_append_left _ this
  have hall : ∀ it ∈ Record.faceReading f', it ∈ (r.sb d).allItems := fun it hit =>
    List.mem_flatMap.mpr ⟨f', hf'mem, by simpa [Record.faceReading] using hit⟩
  have hiw := sbF_itemWord_sb hI hS ops
  -- the strings, merged
  have hco : Coarsens ((Record.faceReading f).map r.itemWord) ((Record.faceReading f').map (r.sb d).itemWord) := by
    rw [hread]
    exact coarsens_reverse _ _ fun l hl => C.other_entry_coarse hd hu hI hs he₀ hS hFS hdc hFd
      hRR hblk hi hi₁ hi₂ hl
  have hmapF : (Record.faceReading f').map (r.sbF d ops).itemWord = (Record.faceReading f').map (r.sb d).itemWord :=
    List.map_congr_left fun it hit => hiw it (hall it hit)
  -- the record after the move extends the record
  have hext : r.Extends (r.sbF d ops) := by
    obtain ⟨m₁, h₁⟩ := (Record.sb_extends hI d).program
    obtain ⟨m₂, h₂, -⟩ := sbF_program r d ops
    obtain ⟨n, hn, -⟩ := sbF_exprs r d ops
    exact ⟨⟨m₁ ++ m₂, by rw [h₂, h₁, List.append_assoc]⟩, ⟨n, hn⟩⟩
  have hlt := content_lt hI hf
  obtain ⟨B, hB₁, hB₂⟩ := hco
  refine ⟨?_, ?_⟩
  · obtain ⟨its, hl, hF⟩ := hI.contentItems f hf
    have hon := itemsOn_of_wellTyped hI.typed _ _ hl
    obtain ⟨more, hmore⟩ := hext.program
    have hF' : List.Forall₂ (fun (it : RItem) (l : List Item) => (itemsWord (r.sbF d ops).program l).length =
        (r.itemWord it).length) (Record.faceReading f) its := by
      refine forall₂_imp_mem_sb hF fun it l hlm h' => ?_
      rw [hmore, itemsWord_append_prog _ _ _ fun x hx => hon x (by simp [List.mem_flatten.mpr ⟨l, hlm, hx⟩]), h',
        itemWord_length]
    obtain ⟨its', e₁, h₁⟩ := regroup_letters _ B _ its hB₁ hF'
    refine ⟨its', ?_, ?_⟩
    · rw [exprLegs_extend hK hext hI.backward hI.exprsBelow (itemsOn_of_wellTyped hI.typed) _ hlt, hl, e₁]
    · rw [← hB₂, ← hmapF] at h₁
      exact (forall₂_of_map_left_sb h₁).imp fun it _ h' => by rw [h', itemWord_length]
  · rw [nodeValue_extend hK hext hI.backward hI.exprsBelow _ hlt, hI.contentWord f hf, List.flatMap_def, hB₁,
      List.flatten_flatten, ← hB₂, ← hmapF, ← List.flatMap_def]

/-- **The content of the merged face after the shaded bigon with its forms** (proof of Lemma 14.23, `Boxes`): its
items, regrouped as the normal forms merge the items of the merged reading, have the letters of the items of the
merged face, and it reads their strings. -/
theorem SbCorners.F_merged_content (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r) (hs : StageInv K letters r) {d : ℕ}
    {e₀ : D} {pl : BBPlan D} (C : SbCorners K r nm e st c e₀ pl)
    (he₀ : (e e₀).val = r.graph.sbE₁ d) (hS : SBShape r d) (hFS : SBFaceShape r d)
    (hdc : d < r.graph.count) (hFd : r.graph.F d < r.graph.count)
    (hRR : ∀ x < r.graph.count, r.graph.R x < r.graph.count ∧ r.graph.R (r.graph.R x) = x)
    (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (kbank K) (kgen K)) (hrot : ops.rotInv = true)
    (M : MapClosure K.A.dim letters (kgen K)) (hbl : ∀ σ b, kbank K σ b → (K.wire b).1 ∈ letters)
    (hfs : r.FormsSound K Kt) (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p))
    (hR₁ : r.graph.R (r.graph.sbQ d) = r.graph.sbE₁ d) (hR₂ : r.graph.R (r.graph.sbP d) = r.graph.sbE₂ d)
    (hblk : ∀ i (hi : i < (NormStep.stubs (r.sbParts d).steps).length),
      CloseBlock (NormStep.stubs (r.sbParts d).steps)[i]
        (((NormStep.stubs (r.sbParts d).steps).take i).map Prod.fst) (r.sbReading₀ d)) :
    (∃ its : List (List Item), (r.sbF d ops).exprLegs K ((r.sbPipe d ops).contentOf 0) = some ([], its.flatten) ∧
      List.Forall₂ (fun (it : RItem) (l : List Item) => (itemsWord (r.sbF d ops).program l).length =
        ((r.sbF d ops).program.word it.node).length) (Record.faceReading (r.sbMerged d)) its) ∧
    (nodeValue K (r.sbF d ops) ((r.sbPipe d ops).contentOf 0)).tgt =
      (Record.faceReading (r.sbMerged d)).flatMap (r.sbF d ops).itemWord := by
  have he := C.he
  obtain ⟨hG, hFW, -, -⟩ := sbPipe_words_blocks hK hdim PL ops hrot M hbl hI hfs hon hFS hS hR₁ hR₂ hblk
  obtain ⟨fm, hfo, S, G, hc, -, hW, -⟩ := hFW
  obtain ⟨hfm, hnode⟩ := Record.formOfNode_mem_node hfo
  rw [hnode] at hc
  have hE := C.entries_ok hd hu hI hs he₀ hS hFS hdc hFd hRR
  obtain ⟨B, hB₁, hB₂⟩ := sb_merged_coarse_of_entries hI d hS hE
  have hGB : G.map (itemsWord (r.sbPipe d ops).program) = B.flatten := by rw [← hW, hB₁]
  obtain ⟨its', h₁, h₂⟩ := regroup_exists _ B G hGB
  have hiw := sbF_itemWord_merged hI hS ops
  have hmapF : (Record.faceReading (r.sbMerged d)).map (r.sbF d ops).itemWord = B.map List.flatten := by
    rw [← hB₂]; exact List.map_congr_left hiw
  refine ⟨⟨its'.map List.flatten, ?_, ?_⟩, ?_⟩
  · show (r.sbPipe d ops).exprLegs K _ = _
    rw [hc, ← List.flatten_flatten, h₁]
  · have e1 : ∀ l : List (List Item), itemsWord (r.sbF d ops).program l.flatten =
        (l.map (itemsWord (r.sbPipe d ops).program)).flatten := fun l => itemsWord_flatten_map _ l
    have k1 : (its'.map List.flatten).map (fun l => (itemsWord (r.sbF d ops).program l).length) =
        (B.map List.flatten).map List.length := by
      rw [← h₂, List.map_map, List.map_map]
      exact List.map_congr_left fun l _ => by simp only [Function.comp_apply]; rw [e1]
    have key : (Record.faceReading (r.sbMerged d)).map (fun it => ((r.sbF d ops).program.word it.node).length) =
        (its'.map List.flatten).map (fun l => (itemsWord (r.sbF d ops).program l).length) := by
      rw [k1, ← hmapF, List.map_map]
      exact List.map_congr_left fun it _ => (itemWord_length (r.sbF d ops) it).symm
    exact (forall₂_of_map_eq key).imp fun _ _ h => h.symm
  · obtain ⟨src, tgt, he', -, ht, -⟩ := hG.old.typed fm.node (hG.sound fm hfm).1
    rw [hnode, hc] at he'
    simp only [Option.some.injEq, Prod.mk.injEq] at he'
    obtain ⟨-, rfl⟩ := he'
    show (nodeValue K (r.sbPipe d ops) _).tgt = _
    rw [← hnode, ← ht, itemsWord_flatten_map, ← hW, ← List.flatMap_def,
      C.F_merged_words hd hu hI hs he₀ hS hFS hdc hFd hRR ops]


end Contents

end SymPlGH.Paper.Section14Record
