module

public import SymPlGH.Decision.Even.Open.StateLYInv
public import SymPlGH.Decision.Even.Open.StateBLOuterInv

/-!
# A black leaf petal at `y` as a step between frames, and `W` outer

Lemma 14.9 (the shaded leaf); every component losing its last incidence is a tree. An unmarked tree is
replaced by its expansion (Theorem 42.1; Lemmas 14.5 and 14.9 at a black face): when the end `y` (shore
`R`) of a black bigon has degree two (`LYCore`), on a cut of the two edges of the bigon whose regions are the old ones
with the closed tree of `y` retired (`OState.LYRegion`), the frame of the state and the frame after the move form a
step
of a black leaf petal at `u = y` (`LYCore.lyStep`, `LPStepY`), so that the move divides the value by `q`
(`LYCore.value_ly`). When the face `W` on the other side of `y` is the outer face of its component, listed from `re₂`,
then `re₁`, the closed tree of `y` is retired into the outer map (`OState.lyoNext`: the inner white faces and the pieces
kept, the outer map `blOM`); the move divides the value by `q` (`OState.value_lyoNext`), and the state after the move
has the invariant of the open induction (`StateInv.lyoNext`, `OState.MarksOnce.lyoNext`, `OpenInv.lyoNext`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

namespace OState

variable (st : OState D) (pl : BBPlan D) (Kt : OpenKit) (K : OpenCut st.S st.C)

/-- **The regions after a black leaf petal at `y`** on the cut `K`, with the inner white faces `ws`, the pieces `ps`
and the outer map `om` (the field `region` of `LPStepY`): the old regions and outer content with the closed tree of
`y` and its graft at `Q_y` summed over the summed legs, the new legs of the graft joined to those read by `W`. -/
def LYRegion (ws : List (WRec D)) (ps : List (Piece D)) (om : List ℕ → ℂ) : Prop :=
  ∀ κ ℓ' : ℕ → ℕ, (st.frameD K (st.blData pl Kt true K ws ps om)).regionProd ℓ' *
      (st.frameD K (st.blData pl Kt true K ws ps om)).outerVal Kt κ ℓ' =
    sumVars ((st.frameD K (st.blData pl Kt true K ws ps om)).ldim Kt) (st.blKc pl true)
      (fun ℓ'' => (∑ c : Fin Kt.q, (pl.blT true).val (Kt.strand true) c.val κ ℓ'' *
          (st.blG pl Kt true).val (Kt.strand true) c.val κ ℓ'') *
        (st.frame.regionProd ℓ'' * st.frame.outerVal Kt κ ℓ'' *
          (joinVal pl.zpx pl.zpy ℓ'' * joinVal pl.zLx pl.zLy ℓ''))) ℓ'

end OState

section Step

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : LYCore st pl)
  {K : OpenCut st.S st.C} (hK : st.BBCut pl K)

include inv dat in
/-- The record of `x` is not the record of `y`. -/
theorem LYCore.x_ne_y : (⟨st.bbRx pl, pl.dsX ++ [pl.e₁, st.bbRe₂ pl, st.bbH₂ pl], pl.Tx⟩ : VRec D) ≠
    ⟨st.blR pl true, [st.blU pl true], pl.blT true⟩ := by
  intro e
  have nd := inv.verts_nodup
  rw [dat.verts] at nd
  exact (List.nodup_cons.mp nd).1 (by rw [e]; exact List.mem_cons_self)

include inv dat in
/-- The other records are not the record of `y`. -/
theorem LYCore.rest_ne_y {v : VRec D} (hv : v ∈ pl.restV) : v ≠ ⟨st.blR pl true, [st.blU pl true], pl.blT true⟩ := by
  intro e
  have nd := inv.verts_nodup
  rw [dat.verts] at nd
  have e' : (⟨st.bbRe₁ pl, [st.bbE₂ pl], pl.Ty⟩ : VRec D) = v := e.symm
  exact (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 (by rw [e']; exact hv)

include inv dat hK in
/-- **A black leaf petal at `y` as a step between the frame of the state and the frame after the
move** (for Theorem 42.1), on a cut of the two edges of the bigon whose regions retire the closed tree of `y`. -/
def LYCore.lyStep (fresh : BBFresh Kt st pl) (hm : ¬ st.markedP (st.blU pl true)) {ws : List (WRec D)}
    {ps : List (Piece D)} {om : List ℕ → ℂ} (region : st.LYRegion pl Kt K ws ps om) :
    LPStepY Kt st.frame (st.frameD K (st.blData pl Kt true K ws ps om)) where
  e₁ := pl.e₁
  e₂ := st.bbE₂ pl
  re₁ := st.bbRe₁ pl
  re₂ := st.bbRe₂ pl
  rx := st.bbRx pl
  restB := pl.restB
  restV := pl.restV
  dsx := pl.dsX ++ [pl.e₁, st.bbRe₂ pl, st.bbH₂ pl]
  dsu := [st.bbE₂ pl]
  dsx' := pl.dsX ++ [st.bbH₂ pl]
  Tx := pl.Tx
  Tu := pl.Ty
  Kc := st.blKc pl true
  nm := fresh.names
  verts := dat.verts
  verts' := dat.frameD_verts inv hK (ws := ws) (ps := ps) (om := om)
  blacks := dat.blacks
  blacks' := dat.toBBBase.frameD_blacks inv hK (ws := ws) (ps := ps) (om := om)
  right_e₁ := rfl
  right_e₂ := rfl
  shore_re₁ := dat.shore_re₁
  shore_re₂ := dat.shore_re₂ inv
  shore_rx := dat.shore_rx inv
  right' := rfl
  shore' := rfl
  cname' := rfl
  fringes_rest := fun _ _ => rfl
  corners := dat.toBBBase.step_corners inv
  cornersNodup := inv.corners_nodup
  legs := dat.toBL.bl_legs inv fresh
  legsNodup := fresh.legs_nodup inv
  ltr_old := fun _ _ => rfl
  zI_legs := inv.fringe_legs dat.bigon_flat.1
  zJ_legs := inv.fringe_legs dat.bigon_flat.2
  zI_dims := inv.interval_dims pl.e₁
  zJ_dims := inv.interval_dims (st.bbE₂ pl)
  leaves_u := dat.toBL.leavesU inv hm
  leaf_x := dat.toXBig.leaf_x inv
  root_x := dat.toXBig.names_x inv
  rx_corner := dat.toXBig.rx_corner inv
  fringe_leaves := fun e f hf => (inv.fringe_ok e f hf).1
  rest_verts := fun v hv => by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := dat.toEnds.rest_verts inv fresh v hv
    exact ⟨h₁, h₂, h₃, fun n hn => ⟨h₄ n hn, dat.toBL.Kc_off_tree inv fresh (dat.toEnds.memRest hv)
      (dat.rest_ne_y inv hv) n hn⟩⟩
  rest_host := fun e he => by
    obtain ⟨h₁, h₂, h₃⟩ := dat.toBBBase.rest_host inv fresh e he
    obtain ⟨L, hL, heL⟩ := he
    have eflat : e ∈ st.blacks.flatten := List.mem_flatten.mpr ⟨L, dat.memRestB hL, heL⟩
    have ne : e ≠ st.blU pl true := fun h => dat.restB_apart inv hL heL (by
      rw [h]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    exact ⟨h₁, h₂, fun n hn => ⟨h₃ n hn, dat.toBL.Kc_off_fringe inv fresh eflat ne n hn⟩⟩
  legs_u := fun n hn => fresh.fresh n (inv.tree_legs dat.memY n hn)
  legs_x := fun n hn => ⟨dat.toXBig.legs_x inv fresh n hn,
    dat.toBL.Kc_off_tree inv fresh dat.toXBig.memX (dat.x_ne_y inv) n hn⟩
  xg_legs := dat.toBL.Kc_off_hub inv fresh
  outer_colours := fun κ ℓ c c' => inv.outerVal_update (dat.black_re₂ inv) (dat.black_re₁ inv) κ ℓ c c'
  old_fresh := fun κ ℓ ℓ' h => inv.content_congr (fun n hn => h n (fresh.fresh n hn)) κ
  region := region

include inv dat hK in
/-- **A black leaf petal at `y` divides the value by `q`** (Lemma 14.9; the entire scalar of the state is kept),
on a cut of the two edges of the bigon whose regions retire the closed tree of `y`. -/
theorem LYCore.value_ly (laws : KitLaws Kt letters decs) (fresh : BBFresh Kt st pl)
    (hm : ¬ st.markedP (st.blU pl true)) {ws : List (WRec D)} {ps : List (Piece D)} {om : List ℕ → ℂ}
    (region : st.LYRegion pl Kt K ws ps om) (m₁ m₂ : ℕ) :
    st.value Kt m₁ m₂ = (Kt.q : ℂ)⁻¹ * (st.blNext pl Kt true K ws ps om).value Kt m₁ m₂ := by
  obtain ⟨gI, gJ, hI, hJI, hmateR, hmateL⟩ := inv.bb_fringe_laws (pl := pl) laws
  rw [OState.blNext, OState.onCut_value _ _ _ Kt rfl rfl]
  exact (dat.lyStep inv hK fresh hm region).value_eq laws.hadamard laws.q_ne gI gJ hI hJI
    (fun f hf _ => dat.fringe_nodup inv f hf) hmateR hmateL m₁ m₂

end Step

/-! ### `W` outer -/

namespace OState

variable (st : OState D) {pl : BBPlan D} (Kt : OpenKit)

/-- **The state after a black leaf petal at `y`**, `W` outer: the inner white faces and the pieces kept, the closed
tree of `y` retired into the outer map. -/
abbrev lyoNext (move : LeafAt st.S st.OuterP st.markedP (st.blU pl true)) : OState (move.cut st.C).Dart :=
  st.blNext pl Kt true (move.cut st.C) st.whites st.pieces (st.blOM pl Kt true (move.cut st.C) st.whites)

end OState

section Outer

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : LYCore st pl)
  {w : D} {L : List D} (hWo : Piece.face (st.S.right (st.blU pl true) :: st.blR pl true :: w :: L) ∈ st.pieces)
  (move : LeafAt st.S st.OuterP st.markedP (st.blU pl true))

include inv dat hWo move in
/-- **A black leaf petal at `y` divides the value by `q`** (Lemma 14.9; the entire scalar of the state is kept),
`W` outer: the outer map retires the closed tree of `y` (`BLBase.region_outer`). -/
theorem OState.value_lyoNext (laws : KitLaws Kt letters decs) (fresh : BBFresh Kt st pl)
    (hm : ¬ st.markedP (st.blU pl true)) (m₁ m₂ : ℕ) :
    st.value Kt m₁ m₂ = (Kt.q : ℂ)⁻¹ * (st.lyoNext Kt move).value Kt m₁ m₂ :=
  dat.value_ly inv (dat.toBL.leafCut inv move) laws fresh hm
    (dat.toBL.region_outer inv hWo (dat.toBL.leafCut inv move) fresh hm) m₁ m₂

include inv dat hWo move in
/-- The inner white faces after the move are those of the cut, `W` being outer. -/
theorem LYCore.lyo_whites : (st.lyoNext Kt move).whites.map (·.ds) =
    restrictLists (move.cut st.C).flag (st.whites.map (·.ds)) :=
  bl_whites_eq rfl (dat.toBL.surv_whites_outer inv hWo (dat.toBL.leafCut inv move))

include inv dat hWo move in
/-- The outer faces after the move are those of the cut, `W` keeping its run. -/
theorem LYCore.lyo_outers : facePieces (st.lyoNext Kt move).pieces =
    restrictLists (move.cut st.C).flag (facePieces st.pieces) :=
  bl_outers_eq (dat.toBL.surv_outers_outer inv hWo (dat.toBL.leafCut inv move))

include inv dat move in
/-- The vertex records after the move are the records of the cut. -/
theorem LYCore.lyo_verts : (st.lyoNext Kt move).verts.map (fun v => (v.root, v.ds)) =
    (move.cut st.C).rootVerts (restrictLists (move.cut st.C).flag (vertLists (st.verts.map fun v => (v.root, v.ds)))) :=
  dat.ly_verts_eq inv (dat.toBL.leafCut inv move) (ws := st.whites) (ps := st.pieces)
    (om := st.blOM pl Kt true (move.cut st.C) st.whites)

include inv dat move in
/-- A record after the move carries a mark exactly when one of its darts is an old marked dart. -/
theorem LYCore.lyo_rec : ∀ v ∈ (st.lyoNext Kt move).verts,
    (Sum.inr markOne ∈ v.tree.items ∨ Sum.inr markTwo ∈ v.tree.items) ↔
      ∃ f ∈ v.root :: v.ds, st.markedP ((move.cut st.C).flag f) :=
  fun _ hv => dat.ly_marked_rec inv (dat.toBL.leafCut inv move) (ws := st.whites) (ps := st.pieces)
    (om := st.blOM pl Kt true (move.cut st.C) st.whites) hv

include inv dat hWo move in
/-- **The invariant after a black leaf petal at `y`**, `W` outer (Lemmas 14.5 and 14.9 and Theorem 42.1): the closed
tree of
`y` retired into the outer map keeps the outer region plane when closed trees are. -/
theorem StateInv.lyoNext (laws : KitLaws Kt letters decs) (hcl : ClosedPlane Kt letters decs PM)
    (fresh : BBFresh Kt st pl) (hm : ¬ st.markedP (st.blU pl true)) :
    StateInv Kt letters decs PM (st.lyoNext Kt move) where
  records := dat.toBL.bl_records inv move (dat.lyo_verts inv move) (dat.lyo_whites inv hWo move)
    (dat.lyo_outers inv hWo move)
  cname_inj := bl_cname_inj inv
  cname_mark := bl_cname_mark inv
  corners := dat.toBL.bl_corners inv (dat.toBL.leafCut inv move)
  items := dat.ly_items inv (dat.toBL.leafCut inv move) (ws := st.whites) (ps := st.pieces)
    (om := st.blOM pl Kt true (move.cut st.C) st.whites)
  seg_items := dat.toBL.bl_seg_items inv
  tree_ok := dat.ly_tree_ok inv (dat.toBL.leafCut inv move) laws fresh (ws := st.whites) (ps := st.pieces)
    (om := st.blOM pl Kt true (move.cut st.C) st.whites)
  leaves_nodup := dat.ly_leaves_nodup inv (dat.toBL.leafCut inv move) (ws := st.whites) (ps := st.pieces)
    (om := st.blOM pl Kt true (move.cut st.C) st.whites)
  marks_left := dat.ly_marks_left inv (dat.toBL.leafCut inv move) (ws := st.whites) (ps := st.pieces)
    (om := st.blOM pl Kt true (move.cut st.C) st.whites)
  fringe_ok := bl_fringe_ok inv
  piece_ok := bl_piece_ok inv fun _ _ h => h
  legs_nodup := BLBase.bl_legs_nodup inv fresh
  legs_obj := dat.ly_legs_obj inv (dat.toBL.leafCut inv move) fresh
  region_mem := dat.toBL.bl_region_mem_outer inv hWo (dat.toBL.leafCut inv move)
  inner_marks := dat.toBL.bl_inner_marks_outer inv hWo (dat.toBL.leafCut inv move)
  pieces_shape := dat.toBL.bl_pieces_shape_outer inv hWo (dat.toBL.leafCut inv move) fresh hm
  outer_ok := dat.toBL.bl_outer_ok_outer inv hWo (dat.toBL.leafCut inv move) laws hcl fresh hm
  sel := bl_sel inv move (dat.lyo_verts inv move) (dat.lyo_rec inv move) (dat.lyo_outers inv hWo move)

include inv dat hWo move in
/-- A black leaf petal at `y` with `W` outer keeps each mark read once by the outer region. -/
theorem OState.MarksOnce.lyoNext (h : st.MarksOnce) (fresh : BBFresh Kt st pl)
    (hm : ¬ st.markedP (st.blU pl true)) : (st.lyoNext Kt move).MarksOnce :=
  h.blNext_outer inv dat.toBL hWo (dat.toBL.leafCut inv move) fresh hm

end Outer

/-- A black leaf petal at `y` with `W` outer keeps the tree pieces. -/
theorem OState.RootsFirst.lyoNext {st : OState D} {pl : BBPlan D} {Kt : OpenKit}
    (move : LeafAt st.S st.OuterP st.markedP (st.blU pl true)) (h : st.RootsFirst) :
    (st.lyoNext Kt move).RootsFirst :=
  h.of_subset fun _ ht => mem_pullTo_tree (move.cut st.C).flag ht

/-- **The invariant of the open induction after a black leaf petal at `y`**, `W` outer. -/
theorem OpenInv.lyoNext {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
    {st : OState D} (hst : OpenInv Kt letters decs PM st) {pl : BBPlan D} (dat : LYCore st pl) {w : D}
    {L : List D} (hWo : Piece.face (st.S.right (st.blU pl true) :: st.blR pl true :: w :: L) ∈ st.pieces)
    (move : LeafAt st.S st.OuterP st.markedP (st.blU pl true)) (laws : KitLaws Kt letters decs)
    (hcl : ClosedPlane Kt letters decs PM) (fresh : BBFresh Kt st pl) :
    OpenInv Kt letters decs PM (st.lyoNext Kt move) where
  inv := hst.inv.lyoNext dat hWo move laws hcl fresh move.2.1
  marks := hst.marks.lyoNext hst.inv dat hWo move fresh move.2.1
  roots := hst.roots.lyoNext move
  supply := hst.supply

end SymPlGH.Decision.Even.Open
