module

public import SymPlGH.Decision.Even.Open.StateBDRegion

/-!
# An outer black bigon with a detached end: the invariant and the value

Lemmas 14.5 and 14.9 (the separating bigon; a detached marked tree is retained, and the entire scalar of
the state is kept) and Theorem 42.1, on the open state with the data `BDData`. The detached tree is a
tree of the shore `L` with its mark as root and no leaves (`BDData.bd_piece_ok`), the legs of the trees after the move
are the old legs and the new ones (`BDData.bd_legs_obj`), so the state after the move has the invariant
(`StateInv.bdNext`), reads each mark once (`OState.MarksOnce.bdNext`) and keeps the trees at `markTwo` without leaves
(`OState.RootsFirst.bdNext`). The frame of the state and the frame after the move form the step `BODetach`
(`BDData.stepD`), so at mark colours below `q` the move divides the value by `q` (`OState.value_bdNext`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

/-- A mark is no summed name: the summed names are the names of black corners. -/
theorem StateInv.mark_not_corner {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
    {PM : PlaneMaps Kt.dim ℂ} {st : OState D} (inv : StateInv Kt letters decs PM st) {k : ℕ}
    (hk : k = markOne ∨ k = markTwo) : k ∉ st.corners := fun h => by
  obtain ⟨e, he, hek⟩ := List.mem_map.mp (inv.corners.mem_iff.mp h)
  obtain ⟨L, hL, heL⟩ := List.mem_flatten.mp he
  have hb := inv.right_black ⟨L, hL, heL⟩
  rcases hk with rfl | rfl
  · exact (inv.cname_mark _ hb).1 hek
  · exact (inv.cname_mark _ hb).2 hek

section Next

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : BDData st pl)
  (move : OuterBigonAt st.S st.C st.OuterP st.markedP pl.e₁)

include inv dat move in
/-- **The detached tree is a piece of the outer region**: rooted at a mark, without leaves, well formed on the shore
`L`, reading the letters of its legs, with listed decoders. -/
theorem BDData.bd_piece_ok (laws : KitLaws Kt letters decs) (hmo : st.MarksOnce) (fresh : BBFresh Kt st pl)
    {om : List ℕ → ℂ} :
    ∀ m t, Piece.tree m t ∈ (st.bbNextG pl Kt (move.cut st.C) st.whites (st.bdPieces pl Kt) om).pieces →
      (m = markOne ∨ m = markTwo) ∧ (∀ k ∈ t.leaves, k = markOne ∨ k = markTwo) ∧
        t.WF (Kt.strand false) letters ∧
        t.word (Kt.strand false) = (st.bbNextG pl Kt (move.cut st.C) st.whites (st.bdPieces pl Kt) om).legWord t.legs ∧
        t.DecsIn (decs false) := by
  intro m t ht
  have hp := dat.pieces_eq inv move hmo
  have hmem : Piece.tree m t ∈ st.bdSides pl Kt := by
    have h := mem_pullTo_tree (move.cut st.C).flag ht
    change Piece.tree m t ∈ st.bdPieces pl Kt at h
    rw [OState.bdPieces, hp, List.flatMap_cons, List.flatMap_nil, List.append_nil] at h
    simpa only [Piece.splitFace, ite_true] using h
  have ht' : t = st.bdTree pl Kt ∧ (m = markOne ∨ m = markTwo) := by
    unfold OState.bdSides at hmem
    split_ifs at hmem <;> simp at hmem
    · exact ⟨hmem.2, .inl hmem.1⟩
    · exact ⟨hmem.2, .inr hmem.1⟩
  obtain ⟨rfl, hm⟩ := ht'
  obtain ⟨hwf, hword, hdec⟩ := inv.tree_ok _ dat.memX
  change pl.Tx.WF (Kt.strand (st.C.shore (st.bbRe₂ pl))) letters at hwf
  change pl.Tx.word (Kt.strand (st.C.shore (st.bbRe₂ pl))) = st.legWord pl.Tx.legs at hword
  change pl.Tx.DecsIn (decs (st.C.shore (st.bbRe₂ pl))) at hdec
  rw [dat.shore_re₂ inv] at hwf hword hdec
  obtain ⟨xw, xd, xr⟩ := fresh.xg_ok inv laws
  obtain ⟨hmx, -, -, -⟩ := dat.leaves_x inv move (Kt := Kt) hmo
  obtain ⟨dw, dword, ddec⟩ := CTree.detach_ok st.ltr (decs false) hwf hword hdec hmx xw xr xd
  refine ⟨hm, fun k hk => ?_, dw, dword, ddec⟩
  rw [dat.bdTree_leaves inv move hmo] at hk
  exact absurd hk List.not_mem_nil

include inv dat move in
/-- **The legs of the trees after the move are the summed legs**: the old legs and the new legs. -/
theorem BDData.bd_legs_obj (hmo : st.MarksOnce) (fresh : BBFresh Kt st pl) {om : List ℕ → ℂ} :
    (st.bbNextG pl Kt (move.cut st.C) st.whites (st.bdPieces pl Kt) om).objLegs.Perm
      (st.bbNextG pl Kt (move.cut st.C) st.whites (st.bdPieces pl Kt) om).legs := by
  have hp := dat.pieces_eq inv move hmo
  have survB : ∀ x ∈ pl.restB.flatten, ∃ e, (move.cut st.C).flag e = x := fun x hx => by
    obtain ⟨L, hL, hxL⟩ := List.mem_flatten.mp hx
    exact dat.surv_restB inv move.bbCut hL hxL
  obtain ⟨-, hnd, hnx, -⟩ := dat.leaves_x inv move (Kt := Kt) hmo
  obtain ⟨P, Q, hPQ⟩ := List.append_of_mem (dat.mark_mem inv move)
  have hT : pl.Tx.items = P ++ Sum.inr (st.bdMark pl) :: Q := by rw [dat.itemsX inv, hPQ]
  have hnew : (st.bbNextG pl Kt (move.cut st.C) st.whites (st.bdPieces pl Kt) om).objLegs =
      ((pl.Ty.substAt (st.cname (st.bbRe₁ pl)) (st.bbYg pl Kt)).legs ++ pl.restV.flatMap fun v => v.tree.legs) ++
        pl.restB.flatten.flatMap (fun e => st.deco.fringeLegs e) ++ (st.bdTree pl Kt).legs := by
    unfold OState.objLegs
    rw [dat.bd_trees inv move.bbCut CTree.legs]
    have hf : (st.bbNextG pl Kt (move.cut st.C) st.whites (st.bdPieces pl Kt) om).blacks.flatten.flatMap
        (fun e => (st.bbNextG pl Kt (move.cut st.C) st.whites (st.bdPieces pl Kt) om).deco.fringeLegs e) =
        pl.restB.flatten.flatMap (fun e => st.deco.fringeLegs e) := by
      change ((pl.restB.map (pullList (move.cut st.C).flag)).flatten.flatMap
        (fun e => st.deco.fringeLegs ((move.cut st.C).flag e))) = _
      rw [flatten_map_pullList]
      conv_rhs => rw [← pullList_map_of_surv (move.cut st.C).flag survB]
      rw [List.flatMap_map]
    have hpc : (treePieces (st.bbNextG pl Kt (move.cut st.C) st.whites (st.bdPieces pl Kt) om).pieces).flatMap
        CTree.legs = (st.bdTree pl Kt).legs := by
      change (treePieces ((st.bdPieces pl Kt).map (Piece.pullTo (move.cut st.C).flag))).flatMap CTree.legs = _
      rw [treePieces_map_pullTo, OState.bdPieces, hp, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      simp only [Piece.splitFace, ite_true, OState.bdSides_trees, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
    rw [hf, hpc]
    rfl
  have hold : st.objLegs = (pl.Tx.legs ++ (pl.Ty.legs ++ pl.restV.flatMap fun v => v.tree.legs)) ++
      (intervalLegs (st.bbI pl) ++ (intervalLegs (st.bbJ pl) ++
        pl.restB.flatten.flatMap fun e => st.deco.fringeLegs e)) := by
    unfold OState.objLegs
    rw [dat.verts, dat.blacks, hp]
    simp only [List.flatMap_cons, List.flatten_cons, List.cons_append, List.nil_append, treePieces,
      List.flatMap_nil, List.append_nil]
    rfl
  have il : ∀ t : CTree, t.legs = itemLegs t.items := CTree.legs_eq_items
  have hk : ∀ k, itemLegs [Sum.inr k] = [] := fun _ => rfl
  have tx : pl.Tx.legs = itemLegs P ++ itemLegs Q := by
    rw [il, hT, show P ++ Sum.inr (st.bdMark pl) :: Q = P ++ [Sum.inr (st.bdMark pl)] ++ Q by simp]
    simp only [itemLegs_append, hk, List.append_nil]
  have tD : (st.bdTree pl Kt).legs = itemLegs Q ++ (st.bbXg pl Kt).legs ++ itemLegs P := by
    rw [il, OState.bdTree, CTree.items_detach hT hnd hnx, itemLegs_append, itemLegs_append, ← il]
  have hY := dat.toYBig
  have ty : pl.Ty.legs = itemLegs (pl.dsY.map st.cornerItems).flatten ++ itemLegs (st.seg (st.bbE₂ pl)) ++
      itemLegs (st.seg (st.bbH₁ pl)) := by
    rw [il, hY.itemsY inv]
    simp only [itemLegs_append, hk, List.append_nil]
  have ly : (pl.Ty.substAt (st.cname (st.bbRe₁ pl)) (st.bbYg pl Kt)).legs =
      itemLegs (pl.dsY.map st.cornerItems).flatten ++ itemLegs (st.seg (st.bbE₂ pl)) ++ (st.bbYg pl Kt).legs ++
        itemLegs (st.seg (st.bbH₁ pl)) := by
    rw [il, hY.itemsY' inv, itemLegs_append, itemLegs_append, itemLegs_append, ← il]
  have hperm : (st.bbNextG pl Kt (move.cut st.C) st.whites (st.bdPieces pl Kt) om).objLegs.Perm
      (st.objLegs ++ pl.fresh) := by
    rw [hnew, hold, ly, ty, tx, tD, fresh.xg_legs, dat.yg_legs inv fresh]
    refine List.perm_iff_count.mpr fun n => ?_
    simp only [List.count_append, List.count_reverse, BBPlan.fresh]
    omega
  exact hperm.trans (inv.legs_obj.append_right _)

include inv dat move in
/-- **The invariant after BO with `x` detached** (Lemmas 14.5 and 14.9 and Theorem 42.1). -/
theorem StateInv.bdNext (laws : KitLaws Kt letters decs) (hmo : st.MarksOnce) (fresh : BBFresh Kt st pl)
    {U₁ U₂ V₁ V₂ : List Item}
    (ho : st.frame.outerReading = U₂ ++ V₁ ++ [Sum.inr markTwo] ++ V₂ ++ U₁ ++ [Sum.inr markOne])
    (ho' : (st.frameD (move.cut st.C) (st.bbDataG pl Kt (move.cut st.C) st.whites (st.bdPieces pl Kt)
      (st.bdMap pl (itemLegs U₂).length (itemLegs U₁).length (itemLegs V₂).length))).outerReading =
        (U₂ ++ (pl.cupC₁ (st.bdFirst pl) ++ (pl.cupC₂ (st.bdFirst pl)).reverse).map Sum.inl ++ U₁ ++
            [Sum.inr markOne]) ++
          (V₂ ++ (pl.cupD₁ (st.bdFirst pl) ++ (pl.cupD₂ (st.bdFirst pl)).reverse).map Sum.inl ++ V₁ ++
            [Sum.inr markTwo])) :
    StateInv Kt letters decs PM (st.bbNextG pl Kt (move.cut st.C) st.whites (st.bdPieces pl Kt)
      (st.bdMap pl (itemLegs U₂).length (itemLegs U₁).length (itemLegs V₂).length)) where
  records := dat.bd_records inv move (om := st.bdMap pl (itemLegs U₂).length (itemLegs U₁).length (itemLegs V₂).length)
  cname_inj := BBCore.bb_cname_inj inv
  cname_mark := BBCore.bb_cname_mark inv
  corners := dat.bb_corners inv move.bbCut
  items := dat.bd_items inv move.bbCut
  seg_items := dat.bb_seg_items inv
  tree_ok := dat.bd_tree_ok inv move.bbCut laws fresh
  leaves_nodup := dat.bd_leaves_nodup inv move.bbCut
  marks_left := dat.bd_marks_left inv move.bbCut
  fringe_ok := fun e f hf => inv.fringe_ok ((move.cut st.C).flag e) f hf
  piece_ok := dat.bd_piece_ok inv move laws hmo fresh
  legs_nodup := fresh.legs_nodup inv
  legs_obj := dat.bd_legs_obj inv move hmo fresh
  region_mem := dat.toFace.bo_region_mem inv move
  inner_marks := dat.toFace.bo_inner_marks inv move
  pieces_shape := dat.bd_pieces_shape inv move hmo
  outer_ok := dat.outer_ok inv move hmo fresh ho ho'
  sel := dat.bd_sel inv move

include move in
/-- **The marks are read once after BO with `x` detached**: the outer reading keeps its two marks. -/
theorem OState.MarksOnce.bdNext (h : st.MarksOnce) {U₁ U₂ V₁ V₂ : List Item} {om : List ℕ → ℂ}
    (ho : st.frame.outerReading = U₂ ++ V₁ ++ [Sum.inr markTwo] ++ V₂ ++ U₁ ++ [Sum.inr markOne])
    (ho' : (st.frameD (move.cut st.C) (st.bbDataG pl Kt (move.cut st.C) st.whites (st.bdPieces pl Kt)
      om)).outerReading =
        (U₂ ++ (pl.cupC₁ (st.bdFirst pl) ++ (pl.cupC₂ (st.bdFirst pl)).reverse).map Sum.inl ++ U₁ ++
            [Sum.inr markOne]) ++
          (V₂ ++ (pl.cupD₁ (st.bdFirst pl) ++ (pl.cupD₂ (st.bdFirst pl)).reverse).map Sum.inl ++ V₁ ++
            [Sum.inr markTwo])) :
    (st.bbNextG pl Kt (move.cut st.C) st.whites (st.bdPieces pl Kt) om).MarksOnce := by
  unfold OState.MarksOnce at h ⊢
  rw [OState.bbNext_outerReading, ho']
  rw [ho] at h
  exact (itemRights_bo_split _ _ _ _ _ _ _ _ _ _).trans h

include inv dat move in
/-- **The tree pieces at `markTwo` after the move have no leaves**: the detached tree has none. -/
theorem OState.RootsFirst.bdNext (hmo : st.MarksOnce) {om : List ℕ → ℂ} :
    (st.bbNextG pl Kt (move.cut st.C) st.whites (st.bdPieces pl Kt) om).RootsFirst := by
  intro t ht
  have hp := dat.pieces_eq inv move hmo
  have h := mem_pullTo_tree (move.cut st.C).flag ht
  change Piece.tree markTwo t ∈ st.bdPieces pl Kt at h
  rw [OState.bdPieces, hp, List.flatMap_cons, List.flatMap_nil, List.append_nil] at h
  simp only [Piece.splitFace, ite_true] at h
  have ht' : t = st.bdTree pl Kt := by
    unfold OState.bdSides at h
    split_ifs at h <;> simp at h <;> first | exact h | exact h.2
  rw [ht']
  exact dat.bdTree_leaves inv move hmo

end Next

/-! ### The step between the frames and the value -/

section Step

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : BDData st pl)
  (move : OuterBigonAt st.S st.C st.OuterP st.markedP pl.e₁)

include inv dat move in
/-- **BO with `x` detached as a step between the frame of the state and the frame after the move**
(for Theorem 42.1). -/
def BDData.stepD (hmo : st.MarksOnce) (fresh : BBFresh Kt st pl) {U₁ U₂ V₁ V₂ : List Item}
    (ho : st.frame.outerReading = U₂ ++ V₁ ++ [Sum.inr markTwo] ++ V₂ ++ U₁ ++ [Sum.inr markOne])
    (ho' : (st.frameD (move.cut st.C) (st.bbDataG pl Kt (move.cut st.C) st.whites (st.bdPieces pl Kt)
      (st.bdMap pl (itemLegs U₂).length (itemLegs U₁).length (itemLegs V₂).length))).outerReading =
        (U₂ ++ (pl.cupC₁ (st.bdFirst pl) ++ (pl.cupC₂ (st.bdFirst pl)).reverse).map Sum.inl ++ U₁ ++
            [Sum.inr markOne]) ++
          (V₂ ++ (pl.cupD₁ (st.bdFirst pl) ++ (pl.cupD₂ (st.bdFirst pl)).reverse).map Sum.inl ++ V₁ ++
            [Sum.inr markTwo])) :
    BODetach Kt st.frame (st.frameD (move.cut st.C) (st.bbDataG pl Kt (move.cut st.C) st.whites (st.bdPieces pl Kt)
      (st.bdMap pl (itemLegs U₂).length (itemLegs U₁).length (itemLegs V₂).length))) where
  e₁ := pl.e₁
  e₂ := st.bbE₂ pl
  re₁ := st.bbRe₁ pl
  re₂ := st.bbRe₂ pl
  ry := st.bbRy pl
  m := st.bdMark pl
  restB := pl.restB
  restV := pl.restV
  dsx := [pl.e₁]
  dsy := pl.dsY ++ [st.bbE₂ pl, st.bbRe₁ pl, st.bbH₁ pl]
  dsy' := pl.dsY ++ [st.bbH₁ pl]
  Tx := pl.Tx
  Ty := pl.Ty
  nm := fresh.names
  verts := dat.verts
  verts' := dat.frameD_verts inv move.bbCut
  blacks := dat.blacks
  blacks' := dat.frameD_blacks inv move.bbCut
  right_e₁ := rfl
  right_e₂ := rfl
  shore_re₁ := dat.shore_re₁
  shore_re₂ := dat.shore_re₂ inv
  shore_ry := dat.shore_ry
  right' := rfl
  shore' := rfl
  cname' := rfl
  fringes_rest := fun _ _ => rfl
  corners := dat.step_corners inv
  cornersNodup := inv.corners_nodup
  legs' := rfl
  ltr_old := fun _ _ => rfl
  zI_legs := inv.fringe_legs dat.bigon_flat.1
  zJ_legs := inv.fringe_legs dat.bigon_flat.2
  zI_dims := inv.interval_dims pl.e₁
  zJ_dims := inv.interval_dims (st.bbE₂ pl)
  mark_x := dat.leaves_x inv move hmo
  mark_is := st.bdMark_is pl
  mark_free := fun h => inv.mark_not_corner (st.bdMark_is pl)
    (List.mem_of_mem_erase (List.mem_of_mem_erase h))
  leaf_y := dat.toYBig.leaf_y inv
  root_y := dat.toYBig.names_y inv
  ry_corner := dat.toYBig.ry_corner inv
  fringe_leaves := fun e f hf => (inv.fringe_ok e f hf).1
  rest_verts := dat.toEnds.rest_verts inv fresh
  rest_host := dat.rest_host inv fresh
  legs_x := fun n hn => fresh.fresh n (inv.tree_legs dat.memX n hn)
  legs_y := dat.toYBig.legs_y inv fresh
  outer_colours := fun κ ℓ c c' => inv.outerVal_update (dat.black_re₂ inv) (dat.black_re₁ inv) κ ℓ c c'
  region := fun κ ℓ ℓ' hℓ => dat.region inv move hmo fresh ho ho' κ ℓ ℓ' hℓ

include inv dat move in
/-- **BO with `x` detached divides the value by `q`** at mark colours below `q` (Lemma 14.9; the entire scalar
of the state is kept). -/
theorem OState.value_bdNext (laws : KitLaws Kt letters decs) (hmo : st.MarksOnce) (fresh : BBFresh Kt st pl)
    {U₁ U₂ V₁ V₂ : List Item}
    (ho : st.frame.outerReading = U₂ ++ V₁ ++ [Sum.inr markTwo] ++ V₂ ++ U₁ ++ [Sum.inr markOne])
    (ho' : (st.frameD (move.cut st.C) (st.bbDataG pl Kt (move.cut st.C) st.whites (st.bdPieces pl Kt)
      (st.bdMap pl (itemLegs U₂).length (itemLegs U₁).length (itemLegs V₂).length))).outerReading =
        (U₂ ++ (pl.cupC₁ (st.bdFirst pl) ++ (pl.cupC₂ (st.bdFirst pl)).reverse).map Sum.inl ++ U₁ ++
            [Sum.inr markOne]) ++
          (V₂ ++ (pl.cupD₁ (st.bdFirst pl) ++ (pl.cupD₂ (st.bdFirst pl)).reverse).map Sum.inl ++ V₁ ++
            [Sum.inr markTwo]))
    {m₁ m₂ : ℕ} (hm₁ : m₁ < Kt.q) (hm₂ : m₂ < Kt.q) :
    st.value Kt m₁ m₂ = (Kt.q : ℂ)⁻¹ * (st.bbNextG pl Kt (move.cut st.C) st.whites (st.bdPieces pl Kt)
      (st.bdMap pl (itemLegs U₂).length (itemLegs U₁).length (itemLegs V₂).length)).value Kt m₁ m₂ := by
  obtain ⟨gI, gJ, hI, hJI, hmateR, hmateL⟩ := inv.bb_fringe_laws (pl := pl) laws
  obtain ⟨hwf, -, -⟩ := inv.tree_ok _ dat.memX
  change pl.Tx.WF (Kt.strand (st.C.shore (st.bbRe₂ pl))) letters at hwf
  rw [dat.shore_re₂ inv] at hwf
  rw [OState.bbNextG, OState.onCut_value _ _ _ Kt rfl rfl]
  exact (dat.stepD inv move hmo fresh ho ho').value_eq laws.hadamard laws.q_ne hwf (laws.mate false) gI gJ hI hJI
    (fun f hf _ => dat.fringe_nodup inv f hf) hmateR hmateL hm₁ hm₂

end Step

end SymPlGH.Decision.Even.Open
