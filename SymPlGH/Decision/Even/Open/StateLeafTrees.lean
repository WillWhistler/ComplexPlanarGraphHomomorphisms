module

public import SymPlGH.Decision.Even.Open.StateLeafRecords

/-!
# The trees and the legs after the move of a folded white petal

Lemma 14.11 and Theorem 42.1, on the open state: after the move
(`OState.lpNext`) the root tree of the hub is one COPY vertex holding the decoder of the term (none without a current)
and the other children, rooted at the merged corner at `P_i`; it reads the corners of the hub after `P_i`, and the
corner after the stem of `P_i` reads the legs of the decoder where it read the second sides of the stack
(`LeafData.lp_items`). The trees stay well formed and read their letters (`LeafData.lp_tree_ok`), their leaves stay
distinct (`LeafData.lp_leaves_nodup`), the renamed interval is a fringe interval of the edge before the merged corner
(`LeafData.lp_fringe_ok`), and the legs of the trees are the summed legs: the sides of the stack and the legs of the
interval leave, the new names of the interval and the legs of the decoder enter (`LeafData.lp_legs_obj`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

/-- The contents of the corners after the move, read at the original addresses. -/
def OState.lpCornerItems (st : OState D) (pl : LeafPlan D) (x : D) : List Item :=
  if st.black x then [Sum.inr (st.lpCname pl x)] else st.lpSeg pl x

/-- Off `P_i` and the corner after its stem, the contents of the corners are kept. -/
theorem OState.lpCornerItems_off (st : OState D) (pl : LeafPlan D) {x : D} (h₁ : x ≠ st.lpKi pl)
    (h₂ : x ≠ st.lpKb pl) : st.lpCornerItems pl x = st.cornerItems x := by
  unfold OState.lpCornerItems OState.cornerItems OState.lpSeg
  rw [st.lpCname_off pl h₁, Function.update_of_ne h₂]

section Trees

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : LeafPlan D} (dat : LeafData Kt decs st pl)
  (move : LeafAt st.S st.OuterP st.markedP pl.d)

include move in
/-- The corner items after a folded white petal are the planned corner items at the original dart. -/
theorem OState.lpNext_cornerItems (e : (move.cut st.C).Dart) :
    (st.lpNext Kt move).cornerItems e = st.lpCornerItems pl ((move.cut st.C).flag e) := by
  rw [OState.lpNext, OState.onCut_cornerItems]
  rfl

include dat in
/-- **The decoder child of the hub after the move**: none, or the decoder of the term on the legs `n`, well formed,
reading its letters and listed for the shore of the hub. -/
theorem LeafData.tdec_facts : pl.Tdec.flatMap CTree.items = pl.n.map Sum.inl ∧ pl.Tdec.flatMap CTree.legs = pl.n ∧
    pl.Tdec.flatMap CTree.leaves = [] ∧ ∀ t ∈ pl.Tdec, t.WF (Kt.strand (st.lpS pl)) letters ∧
      t.DecsIn (decs (st.lpS pl)) ∧ t.NodesRead (Kt.strand (st.lpS pl)) st.ltr := by
  rcases dat.dec with ⟨hT, hn, -⟩ | ⟨dd, hdd, hT, hw, -⟩
  · rw [hT, hn]
    simp
  · rw [hT]
    refine ⟨by simp [CTree.items], by simp [CTree.legs], by simp [CTree.leaves], fun t ht => ?_⟩
    rw [List.mem_singleton] at ht
    subst ht
    refine ⟨?_, hdd, ?_⟩
    · show pl.n.length = (Kt.decWord (st.lpS pl) dd).length
      rw [show Kt.decWord (st.lpS pl) dd = st.legWord pl.n from hw]
      simp [OState.legWord]
    · show pl.n.map st.ltr = Kt.decWord (st.lpS pl) dd
      exact hw.symm

include inv dat in
/-- **The other children of the hub read the corners after the stem of `P_i`**: the white corner after the stem
without the second sides of the stack, then the corners after it. -/
theorem LeafData.th_items : ∃ rest S, pl.dsH = st.lpKb pl :: rest ∧
    st.seg (st.lpKb pl) = (stackSecond pl.ps).map Sum.inl ++ S ∧
    (CForest.ofList pl.Th).items = S ++ (rest.map st.cornerItems).flatten := by
  obtain ⟨rest, hrest⟩ := dat.dsH_head inv
  obtain ⟨S, hS⟩ := dat.seg_kb inv
  refine ⟨rest, S, hrest, hS, ?_⟩
  have h := inv.items _ dat.mem_h
  change (CTree.copy (CForest.ofList (stackOn pl.ps (.leaf (st.cname (st.lpKi pl))) :: pl.Th))).items =
    ((st.lpR₁ pl :: st.lpKi pl :: pl.dsH).map st.cornerItems).flatten at h
  have c₁ : st.cornerItems (st.lpR₁ pl) = (stackFirst pl.ps).map Sum.inl := by
    unfold OState.cornerItems
    rw [ite_eq_right (by rw [dat.white_r₁ inv]; decide), dat.seg_r₁ inv]
  have c₂ : st.cornerItems (st.lpKi pl) = [Sum.inr (st.cname (st.lpKi pl))] := by
    unfold OState.cornerItems
    rw [ite_eq_left (dat.black_ki inv)]
  have c₃ : st.cornerItems (st.lpKb pl) = (stackSecond pl.ps).map Sum.inl ++ S := by
    unfold OState.cornerItems
    rw [ite_eq_right (by rw [dat.white_kb inv]; decide), hS]
  rw [hrest, List.map_cons, List.map_cons, List.map_cons, List.flatten_cons, List.flatten_cons, List.flatten_cons,
    c₁, c₂, c₃] at h
  simp only [CTree.items, CForest.ofList, CForest.items, items_stackOn, stackA_eq, stackB_eq,
    List.append_assoc] at h
  have h₁ := List.append_cancel_left h
  simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at h₁
  exact List.append_cancel_left h₁

include inv dat move in
/-- **The records after the move**, read at the original addresses. -/
theorem LeafData.lp_vert_cases {v : VRec (move.cut st.C).Dart} (hv : v ∈ (st.lpNext Kt move).verts) :
    ((move.cut st.C).flag v.root = st.lpKi pl ∧ v.ds.map (move.cut st.C).flag = pl.dsH ∧
        v.tree = .copy (CForest.ofList (pl.Tdec ++ pl.Th))) ∨
      ∃ u ∈ pl.restV, (move.cut st.C).flag v.root = u.root ∧ v.ds.map (move.cut st.C).flag = u.ds ∧
        v.tree = u.tree := by
  have h := dat.frameD_verts inv move (Kt := Kt)
  have hv' : (⟨(move.cut st.C).flag v.root, v.ds.map (move.cut st.C).flag, v.tree⟩ : VRec D) ∈
      (st.frameD (move.cut st.C) (st.lpData Kt move)).verts := List.mem_map_of_mem hv
  rw [h] at hv'
  rcases List.mem_cons.mp hv' with e | hv'
  · simp only [OState.lpH', VRec.mk.injEq] at e
    exact .inl ⟨e.1, e.2.1, e.2.2⟩
  · exact .inr ⟨_, hv', rfl, rfl, rfl⟩

include inv dat move in
/-- **The trees after the move read their corners.** -/
theorem LeafData.lp_items : ∀ v ∈ (st.lpNext Kt move).verts,
    v.tree.items = (v.ds.map (st.lpNext Kt move).cornerItems).flatten := by
  intro v hv
  have hmap : v.ds.map (st.lpNext Kt move).cornerItems =
      (v.ds.map (move.cut st.C).flag).map (st.lpCornerItems pl) := by
    rw [List.map_map]
    exact List.map_congr_left fun e _ => OState.lpNext_cornerItems move e
  rw [hmap]
  rcases dat.lp_vert_cases inv move hv with ⟨-, hds, htr⟩ | ⟨u, hu, -, hds, htr⟩
  · -- the hub: the corner after the stem of `P_i` reads the legs of the decoder
    obtain ⟨rest, S, hrest, hS, hTh⟩ := dat.th_items inv
    have ndH := (dat.cyc_h inv).nodup
    rw [hrest] at ndH
    simp only [List.nodup_cons, List.mem_cons, not_or] at ndH
    have off : ∀ y ∈ rest, st.lpCornerItems pl y = st.cornerItems y := fun y hy =>
      st.lpCornerItems_off pl (fun e => ndH.2.2.1.2 (e ▸ hy)) (fun e => ndH.2.2.2.1 (e ▸ hy))
    have hb : st.lpCornerItems pl (st.lpKb pl) = pl.n.map Sum.inl ++ S := by
      unfold OState.lpCornerItems OState.lpSeg
      rw [ite_eq_right (by rw [dat.white_kb inv]; decide), Function.update_self, hS, List.drop_left' (by simp)]
    rw [hds, htr, hrest, List.map_cons, List.flatten_cons, hb, List.map_congr_left off]
    simp only [CTree.items, CForest.items_ofList, List.flatMap_append]
    rw [(dat.tdec_facts (letters := letters)).1, ← CForest.items_ofList pl.Th, hTh, List.append_assoc]
  · -- the other records are kept
    have huv := dat.memRest hu
    obtain ⟨n₁, n₂⟩ := dat.rest_apart inv hu
    have hkb : st.lpKb pl ∉ u.root :: u.ds := fun h => by
      obtain ⟨rest, hrest⟩ := dat.dsH_head inv
      have hH : recordHas (st.lpKb pl) (st.lpH pl) = true := by
        simp [recordHas, OState.lpH, hrest]
      have := inv.record_unique u huv _ dat.mem_h (by simpa [recordHas] using h) hH
      exact (dat.records_ne inv).1 (this ▸ hu)
    have off : ∀ y ∈ u.ds, st.lpCornerItems pl y = st.cornerItems y := fun y hy =>
      st.lpCornerItems_off pl (fun e => n₁ (by rw [← e]; exact List.mem_cons_of_mem _ hy))
        (fun e => hkb (by rw [← e]; exact List.mem_cons_of_mem _ hy))
    rw [hds, htr, List.map_congr_left off]
    exact inv.items u huv

include inv dat move in
/-- The white corners after the move hold legs and marks only. -/
theorem LeafData.lp_seg_items : ∀ e, (st.lpNext Kt move).black e = false → ∀ x ∈ (st.lpNext Kt move).seg e,
    (∃ n, x = Sum.inl n) ∨ x = Sum.inr markOne ∨ x = Sum.inr markTwo := by
  intro e he x hx
  rw [OState.lpNext, OState.onCut_black] at he
  change x ∈ st.lpSeg pl ((move.cut st.C).flag e) at hx
  unfold OState.lpSeg at hx
  by_cases hb : (move.cut st.C).flag e = st.lpKb pl
  · rw [hb, Function.update_self] at hx
    rcases List.mem_append.mp hx with h | h
    · obtain ⟨n, -, rfl⟩ := List.mem_map.mp h
      exact .inl ⟨n, rfl⟩
    · exact inv.seg_items _ (dat.white_kb inv) x (List.mem_of_mem_drop h)
  · rw [Function.update_of_ne hb] at hx
    exact inv.seg_items _ he x hx

include inv dat in
/-- **The tree of the hub after the move is well formed**, reads the letters of its legs and lists its decoders. -/
theorem LeafData.treeH'_ok :
    (CTree.copy (CForest.ofList (pl.Tdec ++ pl.Th))).WF (Kt.strand (st.lpS pl)) letters ∧
      (CTree.copy (CForest.ofList (pl.Tdec ++ pl.Th))).word (Kt.strand (st.lpS pl)) =
        st.legWord (CTree.copy (CForest.ofList (pl.Tdec ++ pl.Th))).legs ∧
      (CTree.copy (CForest.ofList (pl.Tdec ++ pl.Th))).DecsIn (decs (st.lpS pl)) := by
  obtain ⟨hwf, hword, hdec⟩ := inv.tree_ok _ dat.mem_h
  change (CForest.ofList (stackOn pl.ps (.leaf (st.cname (st.lpKi pl))) :: pl.Th)).WF
    (Kt.strand (st.lpS pl)) letters at hwf
  change (CTree.copy (CForest.ofList (stackOn pl.ps (.leaf (st.cname (st.lpKi pl))) :: pl.Th))).word
    (Kt.strand (st.lpS pl)) = st.legWord (CTree.copy (CForest.ofList (stackOn pl.ps (.leaf (st.cname (st.lpKi pl))) ::
      pl.Th))).legs at hword
  change (CForest.ofList (stackOn pl.ps (.leaf (st.cname (st.lpKi pl))) :: pl.Th)).DecsIn (decs (st.lpS pl)) at hdec
  have hnr := (CTree.nodesRead_iff st.ltr (CTree.copy (CForest.ofList (stackOn pl.ps
    (.leaf (st.cname (st.lpKi pl))) :: pl.Th))) hwf).mp hword.symm
  have wfAll := (CForest.WF_ofList _ _).mp hwf
  have nrAll := (CForest.nodesRead_ofList st.ltr _).mp hnr
  have decAll := (CForest.DecsIn_ofList _ _).mp hdec
  obtain ⟨-, -, -, tdec⟩ := dat.tdec_facts (letters := letters)
  have wfNew : (CTree.copy (CForest.ofList (pl.Tdec ++ pl.Th))).WF (Kt.strand (st.lpS pl)) letters :=
    (CForest.WF_ofList _ _).mpr fun t ht => by
      rcases List.mem_append.mp ht with h | h
      · exact (tdec t h).1
      · exact wfAll t (List.mem_cons_of_mem _ h)
  refine ⟨wfNew, ((CTree.nodesRead_iff st.ltr _ wfNew).mpr ((CForest.nodesRead_ofList st.ltr _).mpr
    fun t ht => ?_)).symm, (CForest.DecsIn_ofList _ _).mpr fun t ht => ?_⟩
  · rcases List.mem_append.mp ht with h | h
    · exact (tdec t h).2.2
    · exact nrAll t (List.mem_cons_of_mem _ h)
  · rcases List.mem_append.mp ht with h | h
    · exact (tdec t h).2.1
    · exact decAll t (List.mem_cons_of_mem _ h)

include inv dat move in
/-- **The trees after the move are well formed and read their letters.** -/
theorem LeafData.lp_tree_ok : ∀ v ∈ (st.lpNext Kt move).verts,
    v.tree.WF (Kt.strand ((st.lpNext Kt move).C.shore v.root)) letters ∧
      v.tree.word (Kt.strand ((st.lpNext Kt move).C.shore v.root)) = (st.lpNext Kt move).legWord v.tree.legs ∧
      v.tree.DecsIn (decs ((st.lpNext Kt move).C.shore v.root)) := by
  intro v hv
  have hshore : (st.lpNext Kt move).C.shore v.root = st.C.shore ((move.cut st.C).flag v.root) := rfl
  have hlw : (st.lpNext Kt move).legWord = st.legWord := rfl
  rw [hshore, hlw]
  rcases dat.lp_vert_cases inv move hv with ⟨hr, -, htr⟩ | ⟨u, hu, hr, -, htr⟩
  · rw [hr, htr, dat.shore_ki inv]
    exact dat.treeH'_ok inv
  · rw [hr, htr]
    exact inv.tree_ok u (dat.memRest hu)

include inv dat move in
/-- The trees after the move, read at the original addresses, are those of the frame after the move. -/
theorem LeafData.lp_trees {β : Type} (g : CTree → List β) :
    (st.lpNext Kt move).verts.flatMap (fun v => g v.tree) =
      g (.copy (CForest.ofList (pl.Tdec ++ pl.Th))) ++ pl.restV.flatMap fun v => g v.tree := by
  have h := dat.frameD_verts inv move (Kt := Kt)
  have e : (st.frameD (move.cut st.C) (st.lpData Kt move)).verts.flatMap (fun v => g v.tree) =
      (st.lpNext Kt move).verts.flatMap (fun v => g v.tree) := by
    show ((st.lpNext Kt move).verts.map fun v => (⟨(move.cut st.C).flag v.root, v.ds.map (move.cut st.C).flag,
      v.tree⟩ : VRec D)).flatMap (fun v => g v.tree) = _
    rw [List.flatMap_map]
  rw [← e, h, List.flatMap_cons]
  rfl

include inv dat move in
/-- **The leaves of the trees after the move are distinct.** -/
theorem LeafData.lp_leaves_nodup : ((st.lpNext Kt move).verts.flatMap fun v => v.tree.leaves).Nodup := by
  rw [dat.lp_trees inv move CTree.leaves]
  have h := inv.leaves_nodup
  rw [dat.verts, List.flatMap_cons, List.flatMap_cons] at h
  have eH : (st.lpH pl).tree.leaves = st.cname (st.lpKi pl) :: pl.Th.flatMap CTree.leaves := by
    simp only [OState.lpH, CTree.leaves, CForest.ofList, CForest.leaves, leaves_stackOn, CForest.leaves_ofList,
      List.singleton_append]
  have eH' : (CTree.copy (CForest.ofList (pl.Tdec ++ pl.Th))).leaves = pl.Th.flatMap CTree.leaves := by
    simp only [CTree.leaves, CForest.leaves_ofList, List.flatMap_append, (dat.tdec_facts (letters := letters)).2.2.1,
      List.nil_append]
  rw [eH] at h
  rw [eH']
  exact h.sublist ((List.sublist_cons_self _ _).append (List.sublist_append_right _ _))

include inv dat move in
/-- The trees after the move carrying a mark lie on the shore `L`. -/
theorem LeafData.lp_marks_left : ∀ v ∈ (st.lpNext Kt move).verts,
    (Sum.inr markOne ∈ v.tree.items ∨ Sum.inr markTwo ∈ v.tree.items) →
      (st.lpNext Kt move).C.shore v.root = false := by
  intro v hv hm
  change st.C.shore ((move.cut st.C).flag v.root) = false
  rcases dat.lp_vert_cases inv move hv with ⟨hr, -, htr⟩ | ⟨u, hu, hr, -, htr⟩
  · rw [hr, dat.shore_ki inv]
    have hmk : ∀ m, Sum.inr m ∈ (CTree.copy (CForest.ofList (pl.Tdec ++ pl.Th))).items →
        Sum.inr m ∈ (st.lpH pl).tree.items := by
      intro m h
      simp only [CTree.items, CForest.items_ofList, List.flatMap_append, (dat.tdec_facts (letters := letters)).1,
        List.mem_append] at h
      rcases h with h | h
      · exact absurd h (inr_not_mem_map_inl _ _)
      · simp only [OState.lpH, CTree.items, CForest.items_ofList, List.flatMap_cons, List.mem_append]
        exact .inr h
    rw [htr] at hm
    exact inv.marks_left _ dat.mem_h (hm.imp (hmk _) (hmk _))
  · rw [hr]
    rw [htr] at hm
    exact inv.marks_left u (dat.memRest hu) hm

include inv dat move in
/-- **The fringes after the move**: the old fringes, and the renamed interval on the edge before the merged corner. -/
theorem LeafData.lp_fringe_ok : ∀ e, ∀ f ∈ (st.lpNext Kt move).fringes e, f.2.leaves = [] ∧
    f.2.WF (Kt.strand f.1) letters ∧ f.2.word (Kt.strand f.1) = (st.lpNext Kt move).legWord f.2.legs ∧
      f.2.DecsIn (decs f.1) := by
  intro e f hf
  change f ∈ st.lpFringes pl ((move.cut st.C).flag e) at hf
  change f.2.leaves = [] ∧ f.2.WF (Kt.strand f.1) letters ∧ f.2.word (Kt.strand f.1) = st.legWord f.2.legs ∧
    f.2.DecsIn (decs f.1)
  by_cases ha : (move.cut st.C).flag e = st.S.right (st.lpKi pl)
  · rw [ha] at hf
    unfold OState.lpFringes at hf
    rw [Function.update_self] at hf
    rcases List.mem_append.mp hf with h | h
    · exact inv.fringe_ok _ f h
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h
      dsimp only
      obtain ⟨lv, wf, word, dec⟩ := dat.interval_ok inv g hg
      have hf' : pl.y'.map st.ltr = (intervalLegs (st.lpInterval pl)).map st.ltr :=
        dat.letters_y.trans (dat.intervalWord_eq inv)
      have nd := (List.nodup_append.mp (List.nodup_append.mp (dat.del_nodup inv)).2.1).2.1
      have keep := ltr_renameTo nd (dat.len_y' inv).symm hf'
      refine ⟨by rw [CTree.leaves_mapLegs]; exact lv, (CTree.WF_mapLegs letters _ _).mpr wf, ?_,
        (CTree.DecsIn_mapLegs _ _ _).mpr dec⟩
      rw [CTree.word_mapLegs, word, CTree.legs_mapLegs, OState.legWord, OState.legWord, List.map_map]
      refine List.map_congr_left fun n hn => (keep n ?_).symm
      exact List.mem_flatMap.mpr ⟨g, hg, hn⟩
  · rw [st.lpFringes_off pl ha] at hf
    exact inv.fringe_ok _ f hf

include inv move in
/-- The detached trees after the move are kept. -/
theorem StateInv.lpNext_piece_ok : ∀ m t, Piece.tree m t ∈ (st.lpNext Kt move).pieces →
    (m = markOne ∨ m = markTwo) ∧ (∀ k ∈ t.leaves, k = markOne ∨ k = markTwo) ∧ t.WF (Kt.strand false) letters ∧
      t.word (Kt.strand false) = (st.lpNext Kt move).legWord t.legs ∧ t.DecsIn (decs false) := fun m t ht =>
  inv.piece_ok m t (mem_pullTo_tree (move.cut st.C).flag ht)

include inv dat move in
/-- **The legs of the trees after the move are the summed legs**: the sides of the stack and the legs of the interval
leave, the new names of the interval and the legs of the decoder enter. -/
theorem LeafData.lp_legs_obj : (st.lpNext Kt move).objLegs.Perm (st.lpNext Kt move).legs := by
  obtain ⟨Fr', hFr⟩ := dat.shapeF inv
  have inv' : Function.Involutive st.S.right := st.C.pairInvolutive
  set M := pl.Fr ++ pl.restB.flatten with hM
  have survM : ∀ x ∈ M, ∃ e, (move.cut st.C).flag e = x := fun x hx => by
    rcases List.mem_append.mp hx with h | h
    · exact dat.surv_Fr inv move h
    · obtain ⟨L, hL, hxL⟩ := List.mem_flatten.mp h
      exact dat.surv_restB inv move hL hxL
  have ndF := (inv.records.blackCycle _ dat.memF).1.nodup
  rw [hFr] at ndF
  have nd₃ := List.nodup_append.mp (List.nodup_cons.mp (List.nodup_cons.mp ndF).2).2
  have offF : ∀ x ∈ Fr', x ≠ st.S.right (st.lpKi pl) := fun x hx h =>
    nd₃.2.2 x hx _ (List.mem_singleton_self _) h
  have offB : ∀ x ∈ pl.restB.flatten, x ≠ st.S.right (st.lpKi pl) := fun x hx h => by
    obtain ⟨L, hL, hxL⟩ := List.mem_flatten.mp hx
    exact dat.restB_notF inv hL hxL (by rw [hFr, h]; simp)
  -- the fringe legs after the move
  have hnewF : (st.lpNext Kt move).blacks.flatten.flatMap (st.lpNext Kt move).deco.fringeLegs =
      Fr'.flatMap st.deco.fringeLegs ++ (st.deco.fringeLegs (st.S.right (st.lpKi pl)) ++ pl.y') ++
        pl.restB.flatten.flatMap st.deco.fringeLegs := by
    have e1 : (st.lpNext Kt move).blacks.flatten = pullList (move.cut st.C).flag M := by
      change ((pl.Fr :: pl.restB).map (pullList (move.cut st.C).flag)).flatten = _
      rw [flatten_map_pullList, List.flatten_cons]
    have e2 : (pullList (move.cut st.C).flag M).flatMap (st.lpNext Kt move).deco.fringeLegs =
        M.flatMap (st.lpDeco pl).fringeLegs :=
      flatMap_pullList_of_surv (move.cut st.C).flag (st.lpDeco pl).fringeLegs survM
    rw [e1, e2, hM, hFr, List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, st.lpDeco_fringeLegs_ki pl, dat.renamed inv,
      List.flatMap_congr fun x hx => st.lpDeco_fringeLegs_off pl (offF x hx),
      List.flatMap_congr (l := pl.restB.flatten) fun x hx => st.lpDeco_fringeLegs_off pl (offB x hx)]
  have hp : treePieces (st.lpNext Kt move).pieces = treePieces st.pieces := by
    change treePieces (st.pieces.map (Piece.pullTo (move.cut st.C).flag)) = _
    rw [treePieces_map_pullTo]
  -- the legs of the trees before and after the move, with the removed and the new legs
  have hperm : (st.objLegs ++ (pl.y' ++ pl.n)).Perm
      ((stackSecond pl.ps ++ (stackFirst pl.ps ++ intervalLegs (st.lpInterval pl))) ++
        (st.lpNext Kt move).objLegs) := by
    rw [List.perm_iff_count]
    intro m
    have eN : (st.lpNext Kt move).objLegs =
        (pl.Tdec.flatMap CTree.legs ++ pl.Th.flatMap CTree.legs ++ pl.restV.flatMap fun v => v.tree.legs) ++
          (Fr'.flatMap st.deco.fringeLegs ++ (st.deco.fringeLegs (st.S.right (st.lpKi pl)) ++ pl.y') ++
            pl.restB.flatten.flatMap st.deco.fringeLegs) ++ (treePieces st.pieces).flatMap CTree.legs := by
      unfold OState.objLegs
      rw [dat.lp_trees inv move CTree.legs, hnewF, hp]
      simp only [CTree.legs, CForest.legs_ofList, List.flatMap_append]
    have eO : st.objLegs =
        ((stackFirst pl.ps ++ stackSecond pl.ps) ++ pl.Th.flatMap CTree.legs) ++
          (pl.Tu.legs ++ pl.restV.flatMap fun v => v.tree.legs) ++
          (st.deco.fringeLegs (st.S.right pl.d) ++ (st.deco.fringeLegs (st.S.left pl.d) ++
            (Fr'.flatMap st.deco.fringeLegs ++ st.deco.fringeLegs (st.S.right (st.lpKi pl))) ++
              pl.restB.flatten.flatMap st.deco.fringeLegs)) ++ (treePieces st.pieces).flatMap CTree.legs := by
      unfold OState.objLegs
      rw [dat.verts, dat.blacks, hFr]
      simp only [List.flatMap_cons, List.flatten_cons, List.cons_append, List.flatMap_append, OState.lpH_legs,
        OState.lpU, CForest.legs_ofList, List.flatMap_nil, List.append_assoc]
      rfl
    rw [eN, eO, OState.lpInterval_legs, (dat.tdec_facts (letters := letters)).2.1]
    simp only [List.count_append]
    omega
  have ndOld : (st.objLegs ++ (pl.y' ++ pl.n)).Nodup :=
    List.nodup_append.mpr ⟨inv.objLegs_nodup, dat.nodup, fun x hx y hy e =>
      dat.fresh y hy (by rw [← e]; exact inv.legs_obj.mem_iff.mp hx)⟩
  have nd := hperm.nodup_iff.mp ndOld
  have hdel : ∀ m, m ∈ stackFirst pl.ps ++ stackSecond pl.ps ++ intervalLegs (st.lpInterval pl) ↔
      m ∈ stackSecond pl.ps ++ (stackFirst pl.ps ++ intervalLegs (st.lpInterval pl)) := fun m => by
    simp only [List.mem_append]
    tauto
  have hmem : ∀ m, m ∈ (st.lpNext Kt move).legs ↔ (m ∈ st.legs ∧
      m ∉ stackFirst pl.ps ++ stackSecond pl.ps ++ intervalLegs (st.lpInterval pl)) ∨ m ∈ pl.y' ++ pl.n :=
    fun m => by
      change m ∈ st.lpOthers pl ++ (pl.y' ++ pl.n) ↔ _
      unfold OState.lpOthers
      rw [List.mem_append, List.mem_filter, decide_eq_true_eq]
  refine (List.perm_ext_iff_of_nodup (List.nodup_append.mp nd).2.1 (dat.legs'_nodup inv)).mpr fun m => ?_
  constructor
  · intro h
    have h' := hperm.mem_iff.mpr (List.mem_append_right _ h)
    have hd : m ∉ stackSecond pl.ps ++ (stackFirst pl.ps ++ intervalLegs (st.lpInterval pl)) := fun hd =>
      (List.nodup_append.mp nd).2.2 m hd m h rfl
    refine (hmem m).mpr ?_
    rcases List.mem_append.mp h' with h' | h'
    · exact .inl ⟨inv.legs_obj.mem_iff.mp h', fun h'' => hd ((hdel m).mp h'')⟩
    · exact .inr h'
  · intro h
    rcases (hmem m).mp h with ⟨h₁, h₂⟩ | h₁
    · rcases List.mem_append.mp (hperm.mem_iff.mp (List.mem_append_left _ (inv.legs_obj.mem_iff.mpr h₁))) with
        h₃ | h₃
      · exact absurd ((hdel m).mpr h₃) h₂
      · exact h₃
    · rcases List.mem_append.mp (hperm.mem_iff.mp (List.mem_append_right _ h₁)) with h₃ | h₃
      · exact absurd (dat.del_legs inv m h₃) (dat.fresh m h₁)
      · exact h₃

end Trees

end SymPlGH.Decision.Even.Open
