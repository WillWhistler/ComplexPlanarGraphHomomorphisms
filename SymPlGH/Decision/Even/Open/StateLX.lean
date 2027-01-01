module

public import SymPlGH.Decision.Even.Open.StateBD
public import SymPlGH.Decision.Even.Open.StateBLStep

/-!
# A black leaf petal at `x` as a step between frames

Lemma 14.9 (the shaded leaf); every component losing its last incidence is a tree. An unmarked tree is
replaced by its expansion (Theorem 42.1; Lemmas 14.5 and 14.9 at a black face): when the end `x` (shore `L`)
of a black bigon has degree two (`BDCore`), the bigon is a black leaf petal at `u = x` (`BDCore.toBL`). On a cut of the
two edges of the bigon whose regions are the old ones with the closed tree of `x` retired (`OState.LXRegion`), the
frame of the state and the frame after the move form a step of a black leaf petal at `u = x` (`BDCore.lxStep`,
`LPStepX`), so that the move divides the value by `q` (`BDCore.value_lx`). With the face `W` on the other side of `x`
inner and listed from `re₁`, then `re₂` (`LXData`), the state after the move (`OState.lxNext`) keeps `y` with the
graft at `Q_y`, drops `x`, lists `W` by its run with the closed tree of `x` retired into its map, and keeps the rest
(`OState.value_lxNext`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

/-- **The petal**: `x` is the end of degree two, on the shore `L`. -/
theorem BDCore.toBL {st : OState D} {pl : BBPlan D} (dat : BDCore st pl) : BLBase st pl false :=
  ⟨dat.toBBBase, dat.memX⟩

namespace OState

variable (st : OState D) (pl : BBPlan D) (Kt : OpenKit) (K : OpenCut st.S st.C)

/-- **The regions after a black leaf petal at `x`** on the cut `K`, with the inner white faces `ws`, the pieces `ps`
and the outer map `om` (the field `region` of `LPStepX`): the old regions and outer content with the closed tree of
`x` and its graft at `P_x` summed over the summed legs, the new legs of the graft joined to those read by `W`. -/
def LXRegion (ws : List (WRec D)) (ps : List (Piece D)) (om : List ℕ → ℂ) : Prop :=
  ∀ κ ℓ' : ℕ → ℕ, (st.frameD K (st.blData pl Kt false K ws ps om)).regionProd ℓ' *
      (st.frameD K (st.blData pl Kt false K ws ps om)).outerVal Kt κ ℓ' =
    sumVars ((st.frameD K (st.blData pl Kt false K ws ps om)).ldim Kt) (st.blKc pl false)
      (fun ℓ'' => (∑ c : Fin Kt.q, (pl.blT false).val (Kt.strand false) c.val κ ℓ'' *
          (st.blG pl Kt false).val (Kt.strand false) c.val κ ℓ'') *
        (st.frame.regionProd ℓ'' * st.frame.outerVal Kt κ ℓ'' *
          (joinVal pl.zpx pl.zpy ℓ'' * joinVal pl.zLx pl.zLy ℓ''))) ℓ'

end OState

section Step

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : BDCore st pl)
  {K : OpenCut st.S st.C} (hK : st.BBCut pl K)

include inv dat in
/-- The record of `y` is not the record of `x`. -/
theorem BDCore.y_ne_x : (⟨st.bbRy pl, pl.dsY ++ [st.bbE₂ pl, st.bbRe₁ pl, st.bbH₁ pl], pl.Ty⟩ : VRec D) ≠
    ⟨st.blR pl false, [st.blU pl false], pl.blT false⟩ := by
  intro e
  have nd := inv.verts_nodup
  rw [dat.verts] at nd
  have e' : (⟨st.bbRe₂ pl, [pl.e₁], pl.Tx⟩ : VRec D) =
      ⟨st.bbRy pl, pl.dsY ++ [st.bbE₂ pl, st.bbRe₁ pl, st.bbH₁ pl], pl.Ty⟩ := e.symm
  exact (List.nodup_cons.mp nd).1 (by rw [e']; exact List.mem_cons_self)

include inv dat in
/-- The other records are not the record of `x`. -/
theorem BDCore.rest_ne_x {v : VRec D} (hv : v ∈ pl.restV) :
    v ≠ ⟨st.blR pl false, [st.blU pl false], pl.blT false⟩ := by
  intro e
  have nd := inv.verts_nodup
  rw [dat.verts] at nd
  have e' : (⟨st.bbRe₂ pl, [pl.e₁], pl.Tx⟩ : VRec D) = v := e.symm
  exact (List.nodup_cons.mp nd).1 (by rw [e']; exact List.mem_cons_of_mem _ hv)

include inv dat hK in
/-- **A black leaf petal at `x` as a step between the frame of the state and the frame after the
move** (for Theorem 42.1), on a cut of the two edges of the bigon whose regions retire the closed tree of `x`. -/
def BDCore.lxStep (fresh : BBFresh Kt st pl) (hm : ¬ st.markedP (st.blU pl false)) {ws : List (WRec D)}
    {ps : List (Piece D)} {om : List ℕ → ℂ} (region : st.LXRegion pl Kt K ws ps om) :
    LPStepX Kt st.frame (st.frameD K (st.blData pl Kt false K ws ps om)) where
  e₁ := pl.e₁
  e₂ := st.bbE₂ pl
  re₁ := st.bbRe₁ pl
  re₂ := st.bbRe₂ pl
  ry := st.bbRy pl
  restB := pl.restB
  restV := pl.restV
  dsu := [pl.e₁]
  dsy := pl.dsY ++ [st.bbE₂ pl, st.bbRe₁ pl, st.bbH₁ pl]
  dsy' := pl.dsY ++ [st.bbH₁ pl]
  Tu := pl.Tx
  Ty := pl.Ty
  Kc := st.blKc pl false
  nm := fresh.names
  verts := dat.verts
  verts' := dat.frameD_verts inv hK (ws := ws) (ps := ps) (om := om)
  blacks := dat.blacks
  blacks' := dat.toBBBase.frameD_blacks inv hK (ws := ws) (ps := ps) (om := om)
  right_e₁ := rfl
  right_e₂ := rfl
  shore_re₁ := dat.shore_re₁
  shore_re₂ := dat.shore_re₂ inv
  shore_ry := dat.shore_ry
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
  leaf_y := dat.toYBig.leaf_y inv
  root_y := dat.toYBig.names_y inv
  ry_corner := dat.toYBig.ry_corner inv
  fringe_leaves := fun e f hf => (inv.fringe_ok e f hf).1
  rest_verts := fun v hv => by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := dat.toEnds.rest_verts inv fresh v hv
    exact ⟨h₁, h₂, h₃, fun n hn => ⟨h₄ n hn, dat.toBL.Kc_off_tree inv fresh (dat.toEnds.memRest hv)
      (dat.rest_ne_x inv hv) n hn⟩⟩
  rest_host := fun e he => by
    obtain ⟨h₁, h₂, h₃⟩ := dat.toBBBase.rest_host inv fresh e he
    obtain ⟨L, hL, heL⟩ := he
    have eflat : e ∈ st.blacks.flatten := List.mem_flatten.mpr ⟨L, dat.memRestB hL, heL⟩
    have ne : e ≠ st.blU pl false := fun h => dat.restB_apart inv hL heL (by
      rw [h]; exact List.mem_cons_self)
    exact ⟨h₁, h₂, fun n hn => ⟨h₃ n hn, dat.toBL.Kc_off_fringe inv fresh eflat ne n hn⟩⟩
  legs_u := fun n hn => fresh.fresh n (inv.tree_legs dat.memX n hn)
  legs_y := fun n hn => ⟨dat.toYBig.legs_y inv fresh n hn,
    dat.toBL.Kc_off_tree inv fresh dat.toYBig.memY (dat.y_ne_x inv) n hn⟩
  yg_legs := dat.toBL.Kc_off_hub inv fresh
  outer_colours := fun κ ℓ c c' => inv.outerVal_update (dat.black_re₂ inv) (dat.black_re₁ inv) κ ℓ c c'
  old_fresh := fun κ ℓ ℓ' h => inv.content_congr (fun n hn => h n (fresh.fresh n hn)) κ
  region := region

include inv dat hK in
/-- **A black leaf petal at `x` divides the value by `q`** (Lemma 14.9; the entire scalar of the state is kept),
on a cut of the two edges of the bigon whose regions retire the closed tree of `x`. -/
theorem BDCore.value_lx (laws : KitLaws Kt letters decs) (fresh : BBFresh Kt st pl)
    (hm : ¬ st.markedP (st.blU pl false)) {ws : List (WRec D)} {ps : List (Piece D)} {om : List ℕ → ℂ}
    (region : st.LXRegion pl Kt K ws ps om) (m₁ m₂ : ℕ) :
    st.value Kt m₁ m₂ = (Kt.q : ℂ)⁻¹ * (st.blNext pl Kt false K ws ps om).value Kt m₁ m₂ := by
  obtain ⟨gI, gJ, hI, hJI, hmateR, hmateL⟩ := inv.bb_fringe_laws (pl := pl) laws
  rw [OState.blNext, OState.onCut_value _ _ _ Kt rfl rfl]
  exact (dat.lxStep inv hK fresh hm region).value_eq laws.hadamard laws.q_ne gI gJ hI hJI
    (fun f hf _ => dat.fringe_nodup inv f hf) hmateR hmateL m₁ m₂

end Step

/-! ### `W` inner -/

/-- **A black leaf petal at the end `x` of degree two, `W` inner**: moreover the face `W` of `re₁` first among the
inner white faces, listed from `re₁`, then `re₂`, then its run `w₁ :: L₁`, with its map `R₁`. -/
structure LXData (st : OState D) (pl : BBPlan D) : Prop extends BDCore st pl where
  whites : st.whites = ⟨st.bbRe₁ pl :: st.bbRe₂ pl :: pl.w₁ :: pl.L₁, pl.R₁⟩ :: pl.restW

namespace OState

variable (st : OState D) (pl : BBPlan D) (Kt : OpenKit)

/-- **The inner white faces after a black leaf petal at `x`**: `W` with the closed tree of `x` retired into its map,
the others kept. -/
def lxWs : List (WRec D) :=
  ⟨st.bbRe₁ pl :: st.bbRe₂ pl :: pl.w₁ :: pl.L₁, st.blMap pl Kt false pl.R₁ (st.blP pl false pl.w₁ pl.L₁).length⟩ ::
    pl.restW

variable {pl}

/-- **The state after a black leaf petal at `x`**, `W` inner. -/
abbrev lxNext (move : LeafAt st.S st.OuterP st.markedP (st.blU pl false)) : OState (move.cut st.C).Dart :=
  st.blNext pl Kt false (move.cut st.C) (st.lxWs pl Kt) st.pieces st.outerMap

end OState

section Inner

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : LXData st pl)
  (move : LeafAt st.S st.OuterP st.markedP (st.blU pl false))

include dat in
/-- `W` listed from the mate of the dart of `x` in the bigon. -/
theorem LXData.whitesBL : st.whites =
    ⟨st.S.right (st.blU pl false) :: st.blR pl false :: pl.w₁ :: pl.L₁, pl.R₁⟩ :: pl.restW := dat.whites

include inv dat move in
/-- **A black leaf petal at `x` divides the value by `q`** (Lemma 14.9; the entire scalar of the
state is kept), `W` inner: `W` retires the closed tree of `x` (`BLBase.region_inner`). -/
theorem OState.value_lxNext (laws : KitLaws Kt letters decs) (fresh : BBFresh Kt st pl)
    (hm : ¬ st.markedP (st.blU pl false)) (m₁ m₂ : ℕ) :
    st.value Kt m₁ m₂ = (Kt.q : ℂ)⁻¹ * (st.lxNext Kt move).value Kt m₁ m₂ :=
  dat.toBDCore.value_lx inv (dat.toBDCore.toBL.leafCut inv move) laws fresh hm
    (dat.toBDCore.toBL.region_inner inv dat.whitesBL (dat.toBDCore.toBL.leafCut inv move) fresh hm) m₁ m₂

end Inner

end SymPlGH.Decision.Even.Open
