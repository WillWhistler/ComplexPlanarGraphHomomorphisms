module

public import SymPlGH.Decision.Even.Open.StateLXInv
public import SymPlGH.Decision.Even.Open.StateBLOuterInv

/-!
# A black leaf petal at `x` retired into the outer face

Lemma 14.9 (the shaded leaf; an unmarked tree is replaced by its expansion), Lemma 14.5 and
Theorem 42.1: when the end `x` of degree two of a black bigon carries no mark and the face `W` on the
other side of `x` is the outer face of its component, listed from `re₁`, then `re₂`, the closed tree of `x` is retired
into the outer map (`OState.lxoNext`: the inner white faces and the pieces kept, the outer map `blOM`). The frame of
the state and the frame after the move form a step of a black leaf petal at `u = x` (`BLBase.region_outer`), so the
move divides the value by `q` (`OState.value_lxoNext`), and the state after the move has the invariant of the open
induction (`StateInv.lxoNext`, `OState.MarksOnce.lxoNext`, `OpenInv.lxoNext`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

namespace OState

variable (st : OState D) {pl : BBPlan D} (Kt : OpenKit)

/-- **The state after a black leaf petal at `x`**, `W` outer: the inner white faces and the pieces kept, the closed
tree of `x` retired into the outer map. -/
abbrev lxoNext (move : LeafAt st.S st.OuterP st.markedP (st.blU pl false)) : OState (move.cut st.C).Dart :=
  st.blNext pl Kt false (move.cut st.C) st.whites st.pieces (st.blOM pl Kt false (move.cut st.C) st.whites)

end OState

section Outer

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : BDCore st pl)
  {w : D} {L : List D} (hWo : Piece.face (st.S.right (st.blU pl false) :: st.blR pl false :: w :: L) ∈ st.pieces)
  (move : LeafAt st.S st.OuterP st.markedP (st.blU pl false))

include inv dat hWo move in
/-- **A black leaf petal at `x` divides the value by `q`** (Lemma 14.9; the entire scalar of the state is kept),
`W` outer: the outer map retires the closed tree of `x` (`BLBase.region_outer`). -/
theorem OState.value_lxoNext (laws : KitLaws Kt letters decs) (fresh : BBFresh Kt st pl)
    (hm : ¬ st.markedP (st.blU pl false)) (m₁ m₂ : ℕ) :
    st.value Kt m₁ m₂ = (Kt.q : ℂ)⁻¹ * (st.lxoNext Kt move).value Kt m₁ m₂ :=
  dat.value_lx inv (dat.toBL.leafCut inv move) laws fresh hm
    (dat.toBL.region_outer inv hWo (dat.toBL.leafCut inv move) fresh hm) m₁ m₂

include inv dat hWo move in
/-- The inner white faces after the move are those of the cut, `W` being outer. -/
theorem BDCore.lxo_whites : (st.lxoNext Kt move).whites.map (·.ds) =
    restrictLists (move.cut st.C).flag (st.whites.map (·.ds)) :=
  bl_whites_eq rfl (dat.toBL.surv_whites_outer inv hWo (dat.toBL.leafCut inv move))

include inv dat hWo move in
/-- The outer faces after the move are those of the cut, `W` keeping its run. -/
theorem BDCore.lxo_outers : facePieces (st.lxoNext Kt move).pieces =
    restrictLists (move.cut st.C).flag (facePieces st.pieces) :=
  bl_outers_eq (dat.toBL.surv_outers_outer inv hWo (dat.toBL.leafCut inv move))

include inv dat hWo move in
/-- **The invariant after a black leaf petal at `x`**, `W` outer (Lemmas 14.5 and 14.9 and Theorem 42.1): the closed
tree of
`x` retired into the outer map keeps the outer region plane when closed trees are. -/
theorem StateInv.lxoNext (laws : KitLaws Kt letters decs) (hcl : ClosedPlane Kt letters decs PM)
    (fresh : BBFresh Kt st pl) (hm : ¬ st.markedP (st.blU pl false)) :
    StateInv Kt letters decs PM (st.lxoNext Kt move) where
  records := dat.toBL.bl_records inv move (dat.lx_verts inv move) (dat.lxo_whites inv hWo move)
    (dat.lxo_outers inv hWo move)
  cname_inj := bl_cname_inj inv
  cname_mark := bl_cname_mark inv
  corners := dat.toBL.bl_corners inv (dat.toBL.leafCut inv move)
  items := dat.bd_items inv (dat.toBL.leafCut inv move) (ws := st.whites) (ps := st.pieces)
    (om := st.blOM pl Kt false (move.cut st.C) st.whites)
  seg_items := dat.toBL.bl_seg_items inv
  tree_ok := dat.bd_tree_ok inv (dat.toBL.leafCut inv move) laws fresh (ws := st.whites) (ps := st.pieces)
    (om := st.blOM pl Kt false (move.cut st.C) st.whites)
  leaves_nodup := dat.bd_leaves_nodup inv (dat.toBL.leafCut inv move) (ws := st.whites) (ps := st.pieces)
    (om := st.blOM pl Kt false (move.cut st.C) st.whites)
  marks_left := dat.bd_marks_left inv (dat.toBL.leafCut inv move) (ws := st.whites) (ps := st.pieces)
    (om := st.blOM pl Kt false (move.cut st.C) st.whites)
  fringe_ok := bl_fringe_ok inv
  piece_ok := bl_piece_ok inv fun _ _ h => h
  legs_nodup := BLBase.bl_legs_nodup inv fresh
  legs_obj := dat.lx_legs_obj inv (dat.toBL.leafCut inv move) fresh
  region_mem := dat.toBL.bl_region_mem_outer inv hWo (dat.toBL.leafCut inv move)
  inner_marks := dat.toBL.bl_inner_marks_outer inv hWo (dat.toBL.leafCut inv move)
  pieces_shape := dat.toBL.bl_pieces_shape_outer inv hWo (dat.toBL.leafCut inv move) fresh hm
  outer_ok := dat.toBL.bl_outer_ok_outer inv hWo (dat.toBL.leafCut inv move) laws hcl fresh hm
  sel := bl_sel inv move (dat.lx_verts inv move) (dat.lx_rec inv move) (dat.lxo_outers inv hWo move)

include inv dat hWo move in
/-- A black leaf petal at `x` with `W` outer keeps each mark read once by the outer region. -/
theorem OState.MarksOnce.lxoNext (h : st.MarksOnce) (fresh : BBFresh Kt st pl)
    (hm : ¬ st.markedP (st.blU pl false)) : (st.lxoNext Kt move).MarksOnce :=
  h.blNext_outer inv dat.toBL hWo (dat.toBL.leafCut inv move) fresh hm

end Outer

/-- **The invariant of the open induction after a black leaf petal at `x`**, `W` outer. -/
theorem OpenInv.lxoNext {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
    {st : OState D} (hst : OpenInv Kt letters decs PM st) {pl : BBPlan D} (dat : BDCore st pl) {w : D}
    {L : List D} (hWo : Piece.face (st.S.right (st.blU pl false) :: st.blR pl false :: w :: L) ∈ st.pieces)
    (move : LeafAt st.S st.OuterP st.markedP (st.blU pl false)) (laws : KitLaws Kt letters decs)
    (hcl : ClosedPlane Kt letters decs PM) (fresh : BBFresh Kt st pl) :
    OpenInv Kt letters decs PM (st.lxoNext Kt move) where
  inv := hst.inv.lxoNext dat hWo move laws hcl fresh move.2.1
  marks := hst.marks.lxoNext hst.inv dat hWo move fresh move.2.1
  roots := hst.roots.lxNext move
  supply := hst.supply

end SymPlGH.Decision.Even.Open
