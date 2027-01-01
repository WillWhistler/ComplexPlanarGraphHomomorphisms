module

public import SymPlGH.Decision.Even.Open.StateLYStep
public import SymPlGH.Decision.Even.Open.StateBLInv
public import SymPlGH.Decision.Even.Open.MoveTransitions

/-!
# The invariant after a black leaf petal at `y`, `W` inner

Lemma 14.5, Theorem 42.1 and Lemma 14.9 (the shaded leaf): the state
after a black leaf petal at the end `y` of degree two with `W` inner (`OState.lyNext`) keeps the invariant of the open
state (`StateInv.lyNext`), the marks read once by the outer region and the tree pieces, and so the invariant of the
open induction (`OpenInv.lyNext`). The legs of its trees are the summed legs: the old legs and the new legs without
the summed legs of the closed tree of `y` (`LYCore.ly_legs_obj`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

section Legs

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : LYCore st pl)
  {K : OpenCut st.S st.C} (hK : st.BBCut pl K)

include inv dat hK in
/-- **The legs of the trees after the move are the summed legs**: the old legs and the new legs, without the summed
legs of the closed tree of `y`. -/
theorem LYCore.ly_legs_obj (fresh : BBFresh Kt st pl) {ws : List (WRec D)} {om : List ℕ → ℂ} :
    (st.blNext pl Kt true K ws st.pieces om).objLegs.Perm (st.blNext pl Kt true K ws st.pieces om).legs := by
  have survB : ∀ x ∈ pl.restB.flatten, ∃ e, K.flag e = x := fun x hx => by
    obtain ⟨L, hL, hxL⟩ := List.mem_flatten.mp hx
    exact dat.surv_restB inv hK hL hxL
  have ev : (st.blNext pl Kt true K ws st.pieces om).verts = (st.bbNextG pl Kt K ws st.pieces om).verts := rfl
  have hnew : (st.blNext pl Kt true K ws st.pieces om).objLegs =
      ((pl.Tx.substAt (st.cname (st.bbRe₂ pl)) (st.bbXg pl Kt)).legs ++ pl.restV.flatMap fun v => v.tree.legs) ++
        pl.restB.flatten.flatMap (fun e => st.deco.fringeLegs e) ++ (treePieces st.pieces).flatMap CTree.legs := by
    unfold OState.objLegs
    rw [ev, dat.ly_trees inv hK CTree.legs]
    have hf : (st.blNext pl Kt true K ws st.pieces om).blacks.flatten.flatMap
        (fun e => (st.blNext pl Kt true K ws st.pieces om).deco.fringeLegs e) =
        pl.restB.flatten.flatMap (fun e => st.deco.fringeLegs e) := by
      change ((pl.restB.map (pullList K.flag)).flatten.flatMap
        (fun e => st.deco.fringeLegs (K.flag e))) = _
      rw [flatten_map_pullList]
      conv_rhs => rw [← pullList_map_of_surv K.flag survB]
      rw [List.flatMap_map]
    have hp : (treePieces (st.blNext pl Kt true K ws st.pieces om).pieces).flatMap CTree.legs =
        (treePieces st.pieces).flatMap CTree.legs := by
      change (treePieces (st.pieces.map (Piece.pullTo K.flag))).flatMap CTree.legs = _
      rw [treePieces_map_pullTo]
    rw [hf, hp]
    rfl
  have hold : st.objLegs = (pl.Tx.legs ++ (pl.Ty.legs ++ pl.restV.flatMap fun v => v.tree.legs)) ++
      (intervalLegs (st.bbI pl) ++ (intervalLegs (st.bbJ pl) ++
        pl.restB.flatten.flatMap fun e => st.deco.fringeLegs e)) ++ (treePieces st.pieces).flatMap CTree.legs := by
    unfold OState.objLegs
    rw [dat.verts, dat.blacks]
    simp only [List.flatMap_cons, List.flatten_cons, List.cons_append, List.nil_append]
    rfl
  have il : ∀ t : CTree, t.legs = itemLegs t.items := CTree.legs_eq_items
  have hk : ∀ k, itemLegs [Sum.inr k] = [] := fun _ => rfl
  have hX := dat.toXBig
  have tx : pl.Tx.legs = itemLegs (pl.dsX.map st.cornerItems).flatten ++ itemLegs (st.seg pl.e₁) ++
      itemLegs (st.seg (st.bbH₂ pl)) := by
    rw [il, hX.itemsX inv]
    simp only [itemLegs_append, hk, List.append_nil]
  have ty : pl.Ty.legs = itemLegs (st.seg (st.bbE₂ pl)) := by
    rw [il, dat.itemsY inv]
  have lx : (pl.Tx.substAt (st.cname (st.bbRe₂ pl)) (st.bbXg pl Kt)).legs =
      itemLegs (pl.dsX.map st.cornerItems).flatten ++ itemLegs (st.seg pl.e₁) ++ (st.bbXg pl Kt).legs ++
        itemLegs (st.seg (st.bbH₂ pl)) := by
    rw [il, hX.itemsX' inv, itemLegs_append, itemLegs_append, itemLegs_append, ← il]
  have hKc : st.blKc pl true = itemLegs (st.seg (st.bbE₂ pl)) ++ intervalLegs (st.bbJ pl) ++ pl.zLy ++ pl.zpy := rfl
  have hperm : ((st.blNext pl Kt true K ws st.pieces om).objLegs ++ st.blKc pl true).Perm (st.objLegs ++ pl.fresh) := by
    rw [hnew, hold, lx, tx, ty, fresh.xg_legs, hKc]
    refine List.perm_iff_count.mpr fun n => ?_
    simp only [List.count_append, List.count_reverse, BBPlan.fresh]
    omega
  have h₂ := (hperm.trans (inv.legs_obj.append_right _)).trans (dat.toBL.bl_legs inv fresh)
  exact List.perm_append_right_iff _ |>.mp h₂

end Legs

section Inv

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : LYData st pl)
  (move : LeafAt st.S st.OuterP st.markedP (st.blU pl true))

include inv dat move in
/-- The vertex records after the move are the records of the cut. -/
theorem LYData.ly_verts : (st.lyNext Kt move).verts.map (fun v => (v.root, v.ds)) =
    (move.cut st.C).rootVerts (restrictLists (move.cut st.C).flag (vertLists (st.verts.map fun v => (v.root, v.ds)))) :=
  dat.toLYCore.ly_verts_eq inv (dat.toLYCore.toBL.leafCut inv move) (ws := st.lyWs pl Kt) (ps := st.pieces)
    (om := st.outerMap)

include inv dat move in
/-- The inner white faces after the move are those of the cut. -/
theorem LYData.ly_whites : (st.lyNext Kt move).whites.map (·.ds) =
    restrictLists (move.cut st.C).flag (st.whites.map (·.ds)) :=
  bl_whites_eq (by rw [dat.whites]; rfl) (dat.toLYCore.toBL.surv_whites_inner inv dat.whitesBL
    (dat.toLYCore.toBL.leafCut inv move))

include inv dat move in
/-- The outer faces after the move are those of the cut. -/
theorem LYData.ly_outers : facePieces (st.lyNext Kt move).pieces =
    restrictLists (move.cut st.C).flag (facePieces st.pieces) :=
  bl_outers_eq (dat.toLYCore.toBL.surv_outers_inner inv dat.whitesBL (dat.toLYCore.toBL.leafCut inv move))

include inv dat move in
/-- A record after the move carries a mark exactly when one of its darts is an old marked dart. -/
theorem LYData.ly_rec : ∀ v ∈ (st.lyNext Kt move).verts,
    (Sum.inr markOne ∈ v.tree.items ∨ Sum.inr markTwo ∈ v.tree.items) ↔
      ∃ f ∈ v.root :: v.ds, st.markedP ((move.cut st.C).flag f) :=
  fun _ hv => dat.toLYCore.ly_marked_rec inv (dat.toLYCore.toBL.leafCut inv move) (ws := st.lyWs pl Kt)
    (ps := st.pieces) (om := st.outerMap) hv

include inv dat move in
/-- **The invariant after a black leaf petal at `y`**, `W` inner (Lemmas 14.5 and 14.9 and Theorem 42.1): the closed
tree of
`y` retired into `W` keeps every region plane when closed trees are. -/
theorem StateInv.lyNext (laws : KitLaws Kt letters decs) (hcl : ClosedPlane Kt letters decs PM)
    (fresh : BBFresh Kt st pl) (hm : ¬ st.markedP (st.blU pl true)) :
    StateInv Kt letters decs PM (st.lyNext Kt move) where
  records := dat.toLYCore.toBL.bl_records inv move (dat.ly_verts inv move) (dat.ly_whites inv move)
    (dat.ly_outers inv move)
  cname_inj := bl_cname_inj inv
  cname_mark := bl_cname_mark inv
  corners := dat.toLYCore.toBL.bl_corners inv (dat.toLYCore.toBL.leafCut inv move)
  items := dat.toLYCore.ly_items inv (dat.toLYCore.toBL.leafCut inv move) (ws := st.lyWs pl Kt) (ps := st.pieces)
    (om := st.outerMap)
  seg_items := dat.toLYCore.toBL.bl_seg_items inv
  tree_ok := dat.toLYCore.ly_tree_ok inv (dat.toLYCore.toBL.leafCut inv move) laws fresh (ws := st.lyWs pl Kt)
    (ps := st.pieces) (om := st.outerMap)
  leaves_nodup := dat.toLYCore.ly_leaves_nodup inv (dat.toLYCore.toBL.leafCut inv move) (ws := st.lyWs pl Kt)
    (ps := st.pieces) (om := st.outerMap)
  marks_left := dat.toLYCore.ly_marks_left inv (dat.toLYCore.toBL.leafCut inv move) (ws := st.lyWs pl Kt)
    (ps := st.pieces) (om := st.outerMap)
  fringe_ok := bl_fringe_ok inv
  piece_ok := bl_piece_ok inv fun _ _ h => h
  legs_nodup := BLBase.bl_legs_nodup inv fresh
  legs_obj := dat.toLYCore.ly_legs_obj inv (dat.toLYCore.toBL.leafCut inv move) fresh
  region_mem := dat.toLYCore.toBL.bl_region_mem_inner inv dat.whitesBL (dat.toLYCore.toBL.leafCut inv move) laws hcl
    fresh hm
  inner_marks := dat.toLYCore.toBL.bl_inner_marks_inner inv dat.whitesBL (dat.toLYCore.toBL.leafCut inv move)
    (by rw [dat.whites]; rfl)
  pieces_shape := dat.toLYCore.toBL.bl_pieces_shape_inner inv dat.whitesBL (dat.toLYCore.toBL.leafCut inv move)
  outer_ok := dat.toLYCore.toBL.bl_outer_ok_inner inv dat.whitesBL (dat.toLYCore.toBL.leafCut inv move)
  sel := bl_sel inv move (dat.ly_verts inv move) (dat.ly_rec inv move) (dat.ly_outers inv move)

include inv dat move in
/-- A black leaf petal at `y` with `W` inner keeps each mark read once by the outer region. -/
theorem OState.MarksOnce.lyNext (h : st.MarksOnce) : (st.lyNext Kt move).MarksOnce :=
  h.of_eq (dat.toLYCore.toBL.bl_outerReading_inner inv dat.whitesBL (dat.toLYCore.toBL.leafCut inv move))

/-- A black leaf petal with `W` inner keeps the tree pieces. -/
theorem OState.RootsFirst.lyNext {st : OState D} {pl : BBPlan D} {Kt : OpenKit}
    (move : LeafAt st.S st.OuterP st.markedP (st.blU pl true)) (h : st.RootsFirst) :
    (st.lyNext Kt move).RootsFirst :=
  h.of_subset fun _ ht => mem_pullTo_tree (move.cut st.C).flag ht

end Inv

/-- **The invariant of the open induction after a black leaf petal at `y`**, `W` inner. -/
theorem OpenInv.lyNext {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
    {st : OState D} (hst : OpenInv Kt letters decs PM st) {pl : BBPlan D} (dat : LYData st pl)
    (move : LeafAt st.S st.OuterP st.markedP (st.blU pl true)) (laws : KitLaws Kt letters decs)
    (hcl : ClosedPlane Kt letters decs PM) (fresh : BBFresh Kt st pl) :
    OpenInv Kt letters decs PM (st.lyNext Kt move) where
  inv := hst.inv.lyNext dat move laws hcl fresh move.2.1
  marks := hst.marks.lyNext hst.inv dat move
  roots := hst.roots.lyNext move
  supply := hst.supply

end SymPlGH.Decision.Even.Open
