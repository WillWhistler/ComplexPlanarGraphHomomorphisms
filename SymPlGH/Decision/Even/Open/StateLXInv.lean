module

public import SymPlGH.Decision.Even.Open.StateLX
public import SymPlGH.Decision.Even.Open.StateBLInv
public import SymPlGH.Decision.Even.Open.MoveTransitions

/-!
# The invariant after a black leaf petal at `x`

Lemma 14.5, Theorem 42.1 and Lemma 14.9 (the shaded leaf): after a
black leaf petal at the end `x` of degree two, the legs of the trees are the summed legs (the old legs and the new
legs
without the summed legs of the closed tree of `x`, `BDCore.lx_legs_obj`), the vertex records are those of the cut and
carry a mark exactly when one of their darts is an old marked dart (`BDCore.lx_verts`, `BDCore.lx_rec`), and the tree
pieces are kept (`OState.RootsFirst.lxNext`). With `W` inner, the state after the move (`OState.lxNext`) keeps the
invariant of the open state (`StateInv.lxNext`) and the marks read once by the outer region, and so the invariant of
the open induction (`OpenInv.lxNext`).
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
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : BDCore st pl)
  {K : OpenCut st.S st.C} (hK : st.BBCut pl K)

include inv dat hK in
/-- **The legs of the trees after the move are the summed legs**: the old legs and the new legs, without the summed
legs of the closed tree of `x`. -/
theorem BDCore.lx_legs_obj (fresh : BBFresh Kt st pl) {ws : List (WRec D)} {om : List ℕ → ℂ} :
    (st.blNext pl Kt false K ws st.pieces om).objLegs.Perm (st.blNext pl Kt false K ws st.pieces om).legs := by
  have survB : ∀ x ∈ pl.restB.flatten, ∃ e, K.flag e = x := fun x hx => by
    obtain ⟨L, hL, hxL⟩ := List.mem_flatten.mp hx
    exact dat.surv_restB inv hK hL hxL
  have ev : (st.blNext pl Kt false K ws st.pieces om).verts = (st.bbNextG pl Kt K ws st.pieces om).verts := rfl
  have hnew : (st.blNext pl Kt false K ws st.pieces om).objLegs =
      ((pl.Ty.substAt (st.cname (st.bbRe₁ pl)) (st.bbYg pl Kt)).legs ++ pl.restV.flatMap fun v => v.tree.legs) ++
        pl.restB.flatten.flatMap (fun e => st.deco.fringeLegs e) ++ (treePieces st.pieces).flatMap CTree.legs := by
    unfold OState.objLegs
    rw [ev, dat.bd_trees inv hK CTree.legs]
    have hf : (st.blNext pl Kt false K ws st.pieces om).blacks.flatten.flatMap
        (fun e => (st.blNext pl Kt false K ws st.pieces om).deco.fringeLegs e) =
        pl.restB.flatten.flatMap (fun e => st.deco.fringeLegs e) := by
      change ((pl.restB.map (pullList K.flag)).flatten.flatMap
        (fun e => st.deco.fringeLegs (K.flag e))) = _
      rw [flatten_map_pullList]
      conv_rhs => rw [← pullList_map_of_surv K.flag survB]
      rw [List.flatMap_map]
    have hp : (treePieces (st.blNext pl Kt false K ws st.pieces om).pieces).flatMap CTree.legs =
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
  have hY := dat.toYBig
  have ty : pl.Ty.legs = itemLegs (pl.dsY.map st.cornerItems).flatten ++ itemLegs (st.seg (st.bbE₂ pl)) ++
      itemLegs (st.seg (st.bbH₁ pl)) := by
    rw [il, hY.itemsY inv]
    simp only [itemLegs_append, hk, List.append_nil]
  have tx : pl.Tx.legs = itemLegs (st.seg pl.e₁) := by
    rw [il, dat.itemsX inv]
  have ly : (pl.Ty.substAt (st.cname (st.bbRe₁ pl)) (st.bbYg pl Kt)).legs =
      itemLegs (pl.dsY.map st.cornerItems).flatten ++ itemLegs (st.seg (st.bbE₂ pl)) ++ (st.bbYg pl Kt).legs ++
        itemLegs (st.seg (st.bbH₁ pl)) := by
    rw [il, hY.itemsY' inv, itemLegs_append, itemLegs_append, itemLegs_append, ← il]
  have hKc : st.blKc pl false = itemLegs (st.seg pl.e₁) ++ intervalLegs (st.bbI pl) ++ pl.zpx ++ pl.zLx := rfl
  have hperm : ((st.blNext pl Kt false K ws st.pieces om).objLegs ++ st.blKc pl false).Perm
      (st.objLegs ++ pl.fresh) := by
    rw [hnew, hold, ly, ty, tx, dat.yg_legs inv fresh, hKc]
    refine List.perm_iff_count.mpr fun n => ?_
    simp only [List.count_append, List.count_reverse, BBPlan.fresh]
    omega
  have h₂ := (hperm.trans (inv.legs_obj.append_right _)).trans (dat.toBL.bl_legs inv fresh)
  exact List.perm_append_right_iff _ |>.mp h₂

end Legs

section Records

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : BDCore st pl)
  (move : LeafAt st.S st.OuterP st.markedP (st.blU pl false)) {ws : List (WRec D)} {om : List ℕ → ℂ}

include inv dat move in
/-- The vertex records after the move are the records of the cut. -/
theorem BDCore.lx_verts : (st.blNext pl Kt false (move.cut st.C) ws st.pieces om).verts.map (fun v => (v.root, v.ds)) =
    (move.cut st.C).rootVerts (restrictLists (move.cut st.C).flag (vertLists (st.verts.map fun v => (v.root, v.ds)))) :=
  dat.bd_verts_eq inv (dat.toBL.leafCut inv move) (ws := ws) (ps := st.pieces) (om := om)

include inv dat move in
/-- A record after the move carries a mark exactly when one of its darts is an old marked dart. -/
theorem BDCore.lx_rec : ∀ v ∈ (st.blNext pl Kt false (move.cut st.C) ws st.pieces om).verts,
    (Sum.inr markOne ∈ v.tree.items ∨ Sum.inr markTwo ∈ v.tree.items) ↔
      ∃ f ∈ v.root :: v.ds, st.markedP ((move.cut st.C).flag f) :=
  fun _ hv => dat.bd_marked_rec inv (dat.toBL.leafCut inv move) (ws := ws) (ps := st.pieces) (om := om) hv

/-- A black leaf petal at `x` keeps the tree pieces. -/
theorem OState.RootsFirst.lxNext (h : st.RootsFirst) :
    (st.blNext pl Kt false (move.cut st.C) ws st.pieces om).RootsFirst :=
  h.of_subset fun _ ht => mem_pullTo_tree (move.cut st.C).flag ht

end Records

section Inv

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : LXData st pl)
  (move : LeafAt st.S st.OuterP st.markedP (st.blU pl false))

include inv dat move in
/-- The inner white faces after the move are those of the cut. -/
theorem LXData.lx_whites : (st.lxNext Kt move).whites.map (·.ds) =
    restrictLists (move.cut st.C).flag (st.whites.map (·.ds)) :=
  bl_whites_eq (by rw [dat.whites]; rfl) (dat.toBDCore.toBL.surv_whites_inner inv dat.whitesBL
    (dat.toBDCore.toBL.leafCut inv move))

include inv dat move in
/-- The outer faces after the move are those of the cut. -/
theorem LXData.lx_outers : facePieces (st.lxNext Kt move).pieces =
    restrictLists (move.cut st.C).flag (facePieces st.pieces) :=
  bl_outers_eq (dat.toBDCore.toBL.surv_outers_inner inv dat.whitesBL (dat.toBDCore.toBL.leafCut inv move))

include inv dat move in
/-- **The invariant after a black leaf petal at `x`**, `W` inner (Lemmas 14.5 and 14.9 and Theorem 42.1): the closed
tree of
`x` retired into `W` keeps every region plane when closed trees are. -/
theorem StateInv.lxNext (laws : KitLaws Kt letters decs) (hcl : ClosedPlane Kt letters decs PM)
    (fresh : BBFresh Kt st pl) (hm : ¬ st.markedP (st.blU pl false)) :
    StateInv Kt letters decs PM (st.lxNext Kt move) where
  records := dat.toBDCore.toBL.bl_records inv move (dat.toBDCore.lx_verts inv move) (dat.lx_whites inv move)
    (dat.lx_outers inv move)
  cname_inj := bl_cname_inj inv
  cname_mark := bl_cname_mark inv
  corners := dat.toBDCore.toBL.bl_corners inv (dat.toBDCore.toBL.leafCut inv move)
  items := dat.toBDCore.bd_items inv (dat.toBDCore.toBL.leafCut inv move) (ws := st.lxWs pl Kt) (ps := st.pieces)
    (om := st.outerMap)
  seg_items := dat.toBDCore.toBL.bl_seg_items inv
  tree_ok := dat.toBDCore.bd_tree_ok inv (dat.toBDCore.toBL.leafCut inv move) laws fresh (ws := st.lxWs pl Kt)
    (ps := st.pieces) (om := st.outerMap)
  leaves_nodup := dat.toBDCore.bd_leaves_nodup inv (dat.toBDCore.toBL.leafCut inv move) (ws := st.lxWs pl Kt)
    (ps := st.pieces) (om := st.outerMap)
  marks_left := dat.toBDCore.bd_marks_left inv (dat.toBDCore.toBL.leafCut inv move) (ws := st.lxWs pl Kt)
    (ps := st.pieces) (om := st.outerMap)
  fringe_ok := bl_fringe_ok inv
  piece_ok := bl_piece_ok inv fun _ _ h => h
  legs_nodup := BLBase.bl_legs_nodup inv fresh
  legs_obj := dat.toBDCore.lx_legs_obj inv (dat.toBDCore.toBL.leafCut inv move) fresh
  region_mem := dat.toBDCore.toBL.bl_region_mem_inner inv dat.whitesBL (dat.toBDCore.toBL.leafCut inv move) laws hcl
    fresh hm
  inner_marks := dat.toBDCore.toBL.bl_inner_marks_inner inv dat.whitesBL (dat.toBDCore.toBL.leafCut inv move)
    (by rw [dat.whites]; rfl)
  pieces_shape := dat.toBDCore.toBL.bl_pieces_shape_inner inv dat.whitesBL (dat.toBDCore.toBL.leafCut inv move)
  outer_ok := dat.toBDCore.toBL.bl_outer_ok_inner inv dat.whitesBL (dat.toBDCore.toBL.leafCut inv move)
  sel := bl_sel inv move (dat.toBDCore.lx_verts inv move) (dat.toBDCore.lx_rec inv move) (dat.lx_outers inv move)

include inv dat move in
/-- A black leaf petal at `x` with `W` inner keeps each mark read once by the outer region. -/
theorem OState.MarksOnce.lxNext (h : st.MarksOnce) : (st.lxNext Kt move).MarksOnce :=
  h.of_eq (dat.toBDCore.toBL.bl_outerReading_inner inv dat.whitesBL (dat.toBDCore.toBL.leafCut inv move))

end Inv

/-- **The invariant of the open induction after a black leaf petal at `x`**, `W` inner. -/
theorem OpenInv.lxNext {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
    {st : OState D} (hst : OpenInv Kt letters decs PM st) {pl : BBPlan D} (dat : LXData st pl)
    (move : LeafAt st.S st.OuterP st.markedP (st.blU pl false)) (laws : KitLaws Kt letters decs)
    (hcl : ClosedPlane Kt letters decs PM) (fresh : BBFresh Kt st pl) :
    OpenInv Kt letters decs PM (st.lxNext Kt move) where
  inv := hst.inv.lxNext dat move laws hcl fresh move.2.1
  marks := hst.marks.lxNext hst.inv dat move
  roots := hst.roots.lxNext move
  supply := hst.supply

end SymPlGH.Decision.Even.Open
