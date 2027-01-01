module

public import SymPlGH.Decision.Even.Open.StateLY
public import SymPlGH.Decision.Even.Open.StateBLStep

/-!
# A black leaf petal at `y` as a step between frames, `W` inner

Lemma 14.9 (the shaded leaf); every component losing its last incidence is a tree. An unmarked tree is
replaced by its expansion (Theorem 42.1; Lemmas 14.5 and 14.9 at a black face): for a black leaf petal at the
end `y` of degree two of a black bigon (`LYCore`), with the face `W` on the other side of `y` inner and listed from
`re₂`, then `re₁` (`LYData`), the state after the move (`OState.lyNext`) keeps `x` with the graft at `P_x`, drops `y`,
lists `W` by its run with the closed tree of `y` retired into its map, and keeps the rest. The frame of the state and
the frame after the move form a step of a black leaf petal at `u = y` (`LYData.step`, `LPStepY`), so that the move
divides the value by `q` (`OState.value_lyNext`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

/-- **A black leaf petal at the end `y` of degree two, `W` inner**: moreover the face `W` of `re₂` first among the
inner white faces, listed from `re₂`, then `re₁`, then its run `w₁ :: L₁`, with its map `R₁`. -/
structure LYData (st : OState D) (pl : BBPlan D) : Prop extends LYCore st pl where
  whites : st.whites = ⟨st.bbRe₂ pl :: st.bbRe₁ pl :: pl.w₁ :: pl.L₁, pl.R₁⟩ :: pl.restW

namespace OState

variable (st : OState D) (pl : BBPlan D) (Kt : OpenKit)

/-- **The inner white faces after a black leaf petal at `y`**: `W` with the closed tree of `y` retired into its map,
the others kept. -/
def lyWs : List (WRec D) :=
  ⟨st.bbRe₂ pl :: st.bbRe₁ pl :: pl.w₁ :: pl.L₁, st.blMap pl Kt true pl.R₁ (st.blP pl true pl.w₁ pl.L₁).length⟩ ::
    pl.restW

variable {pl}

/-- **The state after a black leaf petal at `y`**, `W` inner. -/
abbrev lyNext (move : LeafAt st.S st.OuterP st.markedP (st.blU pl true)) : OState (move.cut st.C).Dart :=
  st.blNext pl Kt true (move.cut st.C) (st.lyWs pl Kt) st.pieces st.outerMap

end OState

section Step

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : LYData st pl)
  (move : LeafAt st.S st.OuterP st.markedP (st.blU pl true))

include dat in
/-- `W` listed from the mate of the dart of `y` in the bigon. -/
theorem LYData.whitesBL : st.whites =
    ⟨st.S.right (st.blU pl true) :: st.blR pl true :: pl.w₁ :: pl.L₁, pl.R₁⟩ :: pl.restW := dat.whites

include inv dat in
/-- The record of `x` is not the record of `y`. -/
theorem LYData.x_ne_y : (⟨st.bbRx pl, pl.dsX ++ [pl.e₁, st.bbRe₂ pl, st.bbH₂ pl], pl.Tx⟩ : VRec D) ≠
    ⟨st.blR pl true, [st.blU pl true], pl.blT true⟩ := by
  intro e
  have nd := inv.verts_nodup
  rw [dat.verts] at nd
  exact (List.nodup_cons.mp nd).1 (by rw [e]; exact List.mem_cons_self)

include inv dat in
/-- The other records are not the record of `y`. -/
theorem LYData.rest_ne_y {v : VRec D} (hv : v ∈ pl.restV) : v ≠ ⟨st.blR pl true, [st.blU pl true], pl.blT true⟩ := by
  intro e
  have nd := inv.verts_nodup
  rw [dat.verts] at nd
  have e' : (⟨st.bbRe₁ pl, [st.bbE₂ pl], pl.Ty⟩ : VRec D) = v := e.symm
  exact (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 (by rw [e']; exact hv)

include inv dat move in
/-- **A black leaf petal at `y` as a step between the frame of the state and the frame after the
move** (for Theorem 42.1), `W` inner. -/
def LYData.step (fresh : BBFresh Kt st pl) (hm : ¬ st.markedP (st.blU pl true)) :
    LPStepY Kt st.frame (st.frameD (move.cut st.C)
      (st.blData pl Kt true (move.cut st.C) (st.lyWs pl Kt) st.pieces st.outerMap)) where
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
  verts' := dat.toLYCore.frameD_verts inv (dat.toLYCore.toBL.leafCut inv move) (ws := st.lyWs pl Kt)
    (ps := st.pieces) (om := st.outerMap)
  blacks := dat.blacks
  blacks' := dat.toBBBase.frameD_blacks inv (dat.toLYCore.toBL.leafCut inv move) (ws := st.lyWs pl Kt)
    (ps := st.pieces) (om := st.outerMap)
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
  legs := dat.toLYCore.toBL.bl_legs inv fresh
  legsNodup := fresh.legs_nodup inv
  ltr_old := fun _ _ => rfl
  zI_legs := inv.fringe_legs dat.bigon_flat.1
  zJ_legs := inv.fringe_legs dat.bigon_flat.2
  zI_dims := inv.interval_dims pl.e₁
  zJ_dims := inv.interval_dims (st.bbE₂ pl)
  leaves_u := dat.toLYCore.toBL.leavesU inv hm
  leaf_x := dat.toLYCore.toXBig.leaf_x inv
  root_x := dat.toLYCore.toXBig.names_x inv
  rx_corner := dat.toLYCore.toXBig.rx_corner inv
  fringe_leaves := fun e f hf => (inv.fringe_ok e f hf).1
  rest_verts := fun v hv => by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := dat.toLYCore.toEnds.rest_verts inv fresh v hv
    exact ⟨h₁, h₂, h₃, fun n hn => ⟨h₄ n hn, dat.toLYCore.toBL.Kc_off_tree inv fresh
      (dat.toLYCore.toEnds.memRest hv) (dat.rest_ne_y inv hv) n hn⟩⟩
  rest_host := fun e he => by
    obtain ⟨h₁, h₂, h₃⟩ := dat.toBBBase.rest_host inv fresh e he
    obtain ⟨L, hL, heL⟩ := he
    have eflat : e ∈ st.blacks.flatten := List.mem_flatten.mpr ⟨L, dat.memRestB hL, heL⟩
    have ne : e ≠ st.blU pl true := fun h => dat.restB_apart inv hL heL (by
      rw [h]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    exact ⟨h₁, h₂, fun n hn => ⟨h₃ n hn, dat.toLYCore.toBL.Kc_off_fringe inv fresh eflat ne n hn⟩⟩
  legs_u := fun n hn => fresh.fresh n (inv.tree_legs dat.memY n hn)
  legs_x := fun n hn => ⟨dat.toLYCore.toXBig.legs_x inv fresh n hn,
    dat.toLYCore.toBL.Kc_off_tree inv fresh dat.toLYCore.toXBig.memX (dat.x_ne_y inv) n hn⟩
  xg_legs := dat.toLYCore.toBL.Kc_off_hub inv fresh
  outer_colours := fun κ ℓ c c' => inv.outerVal_update (dat.black_re₂ inv) (dat.black_re₁ inv) κ ℓ c c'
  old_fresh := fun κ ℓ ℓ' h => inv.content_congr (fun n hn => h n (fresh.fresh n hn)) κ
  region := dat.toLYCore.toBL.region_inner inv dat.whitesBL (dat.toLYCore.toBL.leafCut inv move) fresh hm

include inv dat move in
/-- **A black leaf petal at `y` divides the value by `q`** (Lemma 14.9; the entire scalar of the
state is kept), `W` inner. -/
theorem OState.value_lyNext (laws : KitLaws Kt letters decs) (fresh : BBFresh Kt st pl)
    (hm : ¬ st.markedP (st.blU pl true)) (m₁ m₂ : ℕ) :
    st.value Kt m₁ m₂ = (Kt.q : ℂ)⁻¹ * (st.lyNext Kt move).value Kt m₁ m₂ := by
  obtain ⟨gI, gJ, hI, hJI, hmateR, hmateL⟩ := inv.bb_fringe_laws (pl := pl) laws
  rw [OState.lyNext, OState.blNext, OState.onCut_value _ _ _ Kt rfl rfl]
  exact (dat.step inv move fresh hm).value_eq laws.hadamard laws.q_ne gI gJ hI hJI
    (fun f hf _ => dat.fringe_nodup inv f hf) hmateR hmateL m₁ m₂

end Step

end SymPlGH.Decision.Even.Open
