module

public import SymPlGH.Decision.Even.Open.StateLeafGeo

/-!
# The factors of the move of a folded white petal

Lemma 14.11 (the unshaded leaf with repeated host), on the open
state: the vertex trees, the hosts and the regions before and after the move (`LeafData.vert`, `LeafData.vert'`,
`LeafData.host`, `LeafData.host'`), as the folded white petal between two frames (`WhiteLeafStep`) reads them. The
black face `F` is listed from `right d`, so its host word is the fringes of `right d`, the corner of `u`, the fringes of
`left d`, the corner `P_j`, and the rest `X₁` of `F` up to the corner `P_i`, which ends it (`LeafData.shapeF`).
After the move `F` keeps `X₁` and reads the renamed interval and the merged corner, named as `P_j`, at its end.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

namespace OState

variable (Kt : OpenKit) (st : OState D) (pl : LeafPlan D)

/-- The shore of the hub. -/
def lpS : Bool := st.C.shore (st.lpR₂ pl)

/-- **The rest of the vertex trees**: the other children of the root COPY vertex of the hub at the root colour, and
the other records. -/
def lpPsi (κ ℓ : ℕ → ℕ) : ℂ :=
  (CForest.ofList pl.Th).val (Kt.strand (st.lpS pl)) (κ (st.cname (st.lpR₂ pl))) κ ℓ *
    (pl.restV.map fun v => st.deco.vertexVal Kt v κ ℓ).prod

/-- The host word of `F` from `P_j` up to the corner `P_i`. -/
def lpX₁ (κ ℓ : ℕ → ℕ) : Matrix (Fin Kt.q) (Fin Kt.q) ℂ :=
  st.deco.hostWord Kt pl.Fr.dropLast κ ℓ * fringeMat Kt (st.fringes (st.S.right (st.lpKi pl))) κ ℓ

/-- The traces of the other black faces. -/
def lpRh (κ ℓ : ℕ → ℕ) : ℂ := (pl.restB.map fun ds => Matrix.trace (st.deco.hostWord Kt ds κ ℓ)).prod

/-- The maps of the other inner white faces. -/
def lpRW (ℓ : ℕ → ℕ) : ℂ := (pl.restW.map fun w => w.R ((itemLegs (st.deco.reading w.ds)).map ℓ)).prod

/-- The other regions and the outer content. -/
def lpRd (κ ℓ : ℕ → ℕ) : ℂ := st.lpRW pl ℓ * st.frame.outerVal Kt κ ℓ

end OState

section Step

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : LeafPlan D} (dat : LeafData Kt decs st pl)
  (move : LeafAt st.S st.OuterP st.markedP pl.d)

include inv dat in
/-- **`F` ends with the edge whose corner is `P_i`.** -/
theorem LeafData.shapeF : ∃ Fr', pl.Fr = Fr' ++ [st.S.right (st.lpKi pl)] := by
  have cyc := (inv.records.blackCycle _ dat.memF).1
  have h := cyc.apply_getLast
  rw [facePerm_eq_iff st.C.pairInvolutive] at h
  cases hF : pl.Fr with
  | nil =>
      exfalso
      simp only [hF, List.getLast_cons_cons, List.getLast_singleton] at h
      -- `left d = right (left⁻¹ (right d))`: the hub would have degree two
      have h₁ : st.S.right (st.S.left pl.d) = st.S.left⁻¹ (st.S.right pl.d) := by
        rw [h, st.C.pairInvolutive]
      have hnd := (dat.cyc_h inv).nodup
      simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
      exact hnd.1.2.1 h₁
  | cons f fs =>
      obtain ⟨Fr', g, hg, -, hgl⟩ := exists_last (List.cons_ne_nil f fs)
      refine ⟨Fr', ?_⟩
      rw [hg]
      have hl : (st.S.right pl.d :: st.S.left pl.d :: f :: fs).getLast (List.cons_ne_nil _ _) = g := by
        rw [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_cons (List.cons_ne_nil _ _), hgl]
      simp only [hF] at h
      rw [hl] at h
      rw [h]
      rfl

/-- The vertex of the petal and the hub are distinct: they lie on the two shores. -/
theorem OState.lp_shore_ne (st : OState D) (pl : LeafPlan D) : st.C.shore pl.d ≠ st.C.shore (st.lpR₂ pl) := by
  show st.C.shore pl.d ≠ st.C.shore (st.S.right (st.S.left pl.d))
  rw [st.C.shoreAcrossEdge, st.C.shoreAtVertex]
  cases st.C.shore pl.d <;> decide

/-- The host and upper vertices of the leaf move are distinct. -/
theorem OState.lpH_ne_U (st : OState D) (pl : LeafPlan D) : st.lpH pl ≠ st.lpU pl := fun e => by
  have := congrArg VRec.root e
  apply st.lp_shore_ne pl
  exact (congrArg st.C.shore this).symm

include inv dat in
/-- The darts of the hub lie on its shore. -/
theorem LeafData.shore_hub {x : D} (hx : x ∈ (st.lpH pl).ds) : st.C.shore x = st.C.shore (st.lpR₂ pl) :=
  inv.shore_of_mem dat.mem_h hx

include inv dat in
/-- **The darts of the hub after `P_i` survive the cut.** -/
theorem LeafData.surv_hub {x : D} (hx : x ∈ st.lpKi pl :: pl.dsH) : ∃ e, (move.cut st.C).flag e = x := by
  have hnd := (dat.cyc_h inv).nodup
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  have hxH : x ∈ (st.lpH pl).ds := List.mem_cons_of_mem _ hx
  have hs := dat.shore_hub inv hxH
  have hr₂ : x ≠ st.lpR₂ pl := fun e => by
    rcases List.mem_cons.mp hx with h | h
    · exact hnd.1.2.1 (by rw [← e]; exact h)
    · exact hnd.1.2.2 (by rw [← e]; exact h)
  have hr₁ : x ≠ st.lpR₁ pl := fun e => by
    rcases List.mem_cons.mp hx with h | h
    · exact hnd.2.1.1 (by rw [← e]; exact h)
    · exact hnd.2.1.2 (by rw [← e]; exact h)
  refine (move.cut_flag_iff st.C x).mpr ⟨fun e => ?_, fun e => ?_, hr₁, hr₂⟩
  · rw [e] at hs
    exact st.lp_shore_ne pl hs
  · rw [e, st.C.shoreAtVertex] at hs
    exact st.lp_shore_ne pl hs

include inv dat in
/-- **The darts of the other records survive the cut.** -/
theorem LeafData.surv_rest {v : VRec D} (hv : v ∈ pl.restV) {x : D} (hx : x ∈ v.root :: v.ds) :
    ∃ e, (move.cut st.C).flag e = x := by
  have hnd := inv.verts_nodup
  rw [dat.verts] at hnd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  have hvH : v ≠ st.lpH pl := fun e => hnd.1.2 (e ▸ hv)
  have hvU : v ≠ st.lpU pl := fun e => hnd.2.1 (e ▸ hv)
  have hmem := dat.memRest hv
  have hxv : recordHas x v = true := by simpa [recordHas] using hx
  have notH : ∀ y ∈ (st.lpH pl).root :: (st.lpH pl).ds, x ≠ y := fun y hy e => hvH
    (inv.record_unique v hmem _ dat.mem_h hxv (by subst e; simpa [recordHas] using hy))
  have notU : ∀ y ∈ (st.lpU pl).root :: (st.lpU pl).ds, x ≠ y := fun y hy e => hvU
    (inv.record_unique v hmem _ dat.memU hxv (by subst e; simpa [recordHas] using hy))
  exact (move.cut_flag_iff st.C x).mpr ⟨notU _ List.mem_cons_self, notU _ (by simp [OState.lpU]),
    notH _ (by simp [OState.lpH, OState.lpR₁]), notH _ List.mem_cons_self⟩

include inv dat in
/-- **The faces other than `F` and the petal survive the cut.** -/
theorem LeafData.surv_face {L : List D} (hL : L ∈ st.blacks ++ st.whites.map (·.ds) ++ facePieces st.pieces)
    (hLF : L ≠ st.S.right pl.d :: st.S.left pl.d :: pl.Fr) (hLP : L ≠ [st.lpR₂ pl, pl.d]) {x : D} (hx : x ∈ L) :
    ∃ e, (move.cut st.C).flag e = x := by
  have hF : (st.S.right pl.d :: st.S.left pl.d :: pl.Fr) ∈ st.blacks ++ st.whites.map (·.ds) ++
      facePieces st.pieces := List.mem_append_left _ (List.mem_append_left _ dat.memF)
  have hP : [st.lpR₂ pl, pl.d] ∈ st.blacks ++ st.whites.map (·.ds) ++ facePieces st.pieces :=
    List.mem_append_left _ (List.mem_append_right _ dat.memP)
  refine (move.cut_flag_iff st.C x).mpr ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · exact hLP (inv.face_eq hL hP hx (by rw [e]; simp))
  · exact hLF (inv.face_eq hL hF hx (by rw [e]; simp))
  · exact hLF (inv.face_eq hL hF hx (by rw [e]; simp))
  · exact hLP (inv.face_eq hL hP hx (by rw [e]; simp [OState.lpR₂]))

include inv dat in
/-- **The darts of `F` after `left d` survive the cut.** -/
theorem LeafData.surv_Fr {x : D} (hx : x ∈ pl.Fr) : ∃ e, (move.cut st.C).flag e = x := by
  have hnd := (inv.records.blackCycle _ dat.memF).1.nodup
  have hcol := (inv.records.blackCycle _ dat.memF).2 x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  obtain ⟨-, hr₂, hd⟩ := dat.petalCycle inv
  refine (move.cut_flag_iff st.C x).mpr ⟨fun e => ?_, fun e => hnd.2.1 (e ▸ hx), fun e => hnd.1.2 (e ▸ hx),
    fun e => ?_⟩
  · rw [e, hd] at hcol; exact Bool.false_ne_true hcol
  · rw [e] at hcol
    have : st.C.faceColour (st.lpR₂ pl) = true := hcol
    rw [hr₂] at this; exact Bool.false_ne_true this

include inv dat move in
/-- **The records after the move at the original addresses**: the hub rooted at `P_i`, the other records. -/
theorem LeafData.frameD_verts :
    (st.frameD (move.cut st.C) (st.lpData Kt move)).verts = st.lpH' pl :: pl.restV := by
  show ((st.lpH' pl :: pl.restV).filterMap (VRec.pullTo (move.cut st.C).flag)).map
    (fun v => (⟨(move.cut st.C).flag v.root, v.ds.map (move.cut st.C).flag, v.tree⟩ : VRec D)) = _
  refine filterMap_pullTo_back _ _ fun v hv x hx => ?_
  rcases List.mem_cons.mp hv with rfl | hv
  · exact dat.surv_hub inv move hx
  · exact dat.surv_rest inv move hv hx

include inv dat move in
/-- **The black faces after the move at the original addresses**: `F` without the two edges of `u`. -/
theorem LeafData.frameD_blacks :
    (st.frameD (move.cut st.C) (st.lpData Kt move)).blacks = pl.Fr :: pl.restB := by
  show (((pl.Fr :: pl.restB).map (pullList (move.cut st.C).flag)).map (·.map (move.cut st.C).flag)) = _
  rw [List.map_map]
  conv_rhs => rw [← List.map_id (pl.Fr :: pl.restB)]
  refine List.map_congr_left fun L hL => ?_
  refine pullList_map_of_surv _ fun x hx => ?_
  rcases List.mem_cons.mp hL with rfl | hL
  · exact dat.surv_Fr inv move hx
  · have hLb : L ∈ st.blacks := by rw [dat.blacks]; exact List.mem_cons_of_mem _ hL
    have hnd := (inv.blacks_unique).1
    rw [dat.blacks] at hnd
    refine dat.surv_face inv move (List.mem_append_left _ (List.mem_append_left _ hLb))
      (fun e => (List.nodup_cons.mp hnd).1 (e ▸ hL)) (fun e => ?_) hx
    have h₁ : st.lpR₂ pl ∈ st.blacks.flatten := List.mem_flatten.mpr ⟨L, hLb, by rw [e]; simp⟩
    exact (inv.face_parts).2.1 _ h₁ (List.mem_flatten.mpr ⟨_, dat.memP, by simp⟩)

include inv dat in
/-- **The vertex trees before the move** (in range): the stack of `P_i` read from the root colour of the hub to the
colour of `P_i`, the tree of `u` at its root colour, and the rest. -/
theorem LeafData.vert (κ ℓ : ℕ → ℕ) (hκ : ∀ k ∈ st.corners, κ k < Kt.q) :
    st.frame.vertexProd Kt κ ℓ =
      wordBlock Kt.q (Kt.pass (st.lpS pl)) (stackWord pl.ps) (κ (st.cname (st.lpR₂ pl))) (κ (st.cname (st.lpKi pl)))
        ((stackFirst pl.ps).map ℓ).reverse ((stackSecond pl.ps).map ℓ) *
      pl.Tu.val (Kt.strand (st.C.shore pl.d)) (κ (st.cname pl.d)) κ ℓ * st.lpPsi Kt pl κ ℓ := by
  obtain ⟨wf, -⟩ := inv.stack_first dat.mem_h
  have hl : ∀ x ∈ pl.ps, x.2.1.length = x.1.length ∧ x.2.2.length = x.1.length := fun x hx =>
    ⟨(wf x hx).1, (wf x hx).2.1⟩
  have hki : κ (st.cname (st.lpKi pl)) < Kt.q := hκ _ (inv.cname_mem_corners (dat.black_ki inv))
  have hr₂ : κ (st.cname (st.lpR₂ pl)) < Kt.q := hκ _ (inv.cname_mem_corners (dat.black_r₂ inv))
  have hH : st.deco.vertexVal Kt (st.lpH pl) κ ℓ =
      wordBlock Kt.q (Kt.pass (st.lpS pl)) (stackWord pl.ps) (κ (st.cname (st.lpR₂ pl)))
        (κ (st.cname (st.lpKi pl))) ((stackFirst pl.ps).map ℓ).reverse ((stackSecond pl.ps).map ℓ) *
      (CForest.ofList pl.Th).val (Kt.strand (st.lpS pl)) (κ (st.cname (st.lpR₂ pl))) κ ℓ := by
    show (CTree.copy (CForest.ofList (stackOn pl.ps (.leaf (st.cname (st.lpKi pl))) :: pl.Th))).val
      (Kt.strand (st.C.shore (st.lpR₂ pl))) (κ (st.cname (st.lpR₂ pl))) κ ℓ = _
    simp only [CTree.val, CForest.ofList, CForest.val]
    rw [val_stackOn_leaf pl.ps hl _ _ hr₂ κ ℓ hki]
    rfl
  have hU : st.deco.vertexVal Kt (st.lpU pl) κ ℓ =
      pl.Tu.val (Kt.strand (st.C.shore pl.d)) (κ (st.cname pl.d)) κ ℓ := rfl
  show (st.verts.map fun v => st.deco.vertexVal Kt v κ ℓ).prod = _
  rw [dat.verts]
  simp only [List.map_cons, List.prod_cons, hH, hU, OState.lpPsi]
  ring

include inv dat in
/-- `P_i` lies on the shore of the hub. -/
theorem LeafData.shore_ki : st.C.shore (st.lpKi pl) = st.lpS pl :=
  dat.shore_hub inv (List.mem_cons_of_mem _ List.mem_cons_self)

include inv dat in
/-- **The host of `F` before the move**: the fringes of `right d`, the corner of `u`, the fringes of `left d`, the
corner `P_j`, the rest `X₁`, and the corner `P_i`. -/
theorem LeafData.host_f (κ ℓ : ℕ → ℕ) :
    st.deco.hostWord Kt (st.S.right pl.d :: st.S.left pl.d :: pl.Fr) κ ℓ =
      fringeMat Kt (st.fringes (st.S.right pl.d)) κ ℓ * cornerAt Kt (st.C.shore pl.d) (κ (st.cname pl.d)) *
        fringeMat Kt (st.fringes (st.S.left pl.d)) κ ℓ *
          cornerAt Kt (st.lpS pl) (κ (st.cname (st.lpR₂ pl))) * st.lpX₁ Kt pl κ ℓ *
            cornerAt Kt (st.lpS pl) (κ (st.cname (st.lpKi pl))) := by
  obtain ⟨Fr', hFr⟩ := dat.shapeF inv
  unfold OState.lpX₁
  rw [hFr, List.dropLast_concat, Deco.hostWord_cons, Deco.hostWord_cons, Deco.hostWord_append_single]
  simp only [OState.deco]
  rw [st.C.pairInvolutive, st.C.pairInvolutive, dat.shore_ki inv]
  simp only [Matrix.mul_assoc]
  rfl

include inv dat in
/-- **The hosts before the move**, as the folded white petal reads them. -/
theorem LeafData.host (κ ℓ : ℕ → ℕ) : st.frame.hostProd Kt κ ℓ =
    Matrix.trace (1 * cornerAt Kt (st.lpS pl) (κ (st.cname (st.lpKi pl))) *
      fringeMat Kt (st.fringes (st.S.right pl.d)) κ ℓ * cornerAt Kt (st.C.shore pl.d) (κ (st.cname pl.d)) *
        fringeMat Kt (st.fringes (st.S.left pl.d)) κ ℓ * cornerAt Kt (st.lpS pl) (κ (st.cname (st.lpR₂ pl))) *
          st.lpX₁ Kt pl κ ℓ) * st.lpRh Kt pl κ ℓ := by
  show (st.blacks.map fun ds => Matrix.trace (st.deco.hostWord Kt ds κ ℓ)).prod = _
  rw [dat.blacks]
  simp only [List.map_cons, List.prod_cons]
  rw [dat.host_f inv, Matrix.trace_mul_comm]
  simp only [Matrix.one_mul, Matrix.mul_assoc]
  rfl

/-- Away from the inner corner, the leaf move keeps corner names. -/
theorem OState.lpCname_off (st : OState D) (pl : LeafPlan D) {x : D} (h : x ≠ st.lpKi pl) :
    st.lpCname pl x = st.cname x := by
  unfold OState.lpCname
  rw [Function.update_of_ne h]

/-- Away from the right neighbour of the inner corner, the leaf move keeps fringes. -/
theorem OState.lpFringes_off (st : OState D) (pl : LeafPlan D) {x : D} (h : x ≠ st.S.right (st.lpKi pl)) :
    st.lpFringes pl x = st.fringes x := by
  unfold OState.lpFringes
  rw [Function.update_of_ne h]

include inv dat in
/-- The roots of the other records are not `P_i`. -/
theorem LeafData.rest_root_ne {v : VRec D} (hv : v ∈ pl.restV) : v.root ≠ st.lpKi pl := by
  intro e
  have hnd := inv.verts_nodup
  rw [dat.verts] at hnd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  have hvH : v ≠ st.lpH pl := fun e' => hnd.1.2 (e' ▸ hv)
  refine hvH (inv.record_unique (x := st.lpKi pl) v (dat.memRest hv) _ dat.mem_h ?_ ?_)
  · rw [← e]; simp [recordHas]
  · simp [recordHas, OState.lpH]

include inv dat move in
/-- **The vertex trees after the move**: the decoder of the term at the root colour of the merged corner, and the
rest. -/
theorem LeafData.vert' (κ ℓ : ℕ → ℕ) :
    (st.frameD (move.cut st.C) (st.lpData Kt move)).vertexProd Kt κ ℓ =
      pl.dec (κ (st.cname (st.lpR₂ pl))) (pl.n.map ℓ) * st.lpPsi Kt pl κ ℓ := by
  have hrest : (pl.restV.map fun v => (st.lpDeco pl).vertexVal Kt v κ ℓ) =
      pl.restV.map fun v => st.deco.vertexVal Kt v κ ℓ := List.map_congr_left fun v hv => by
    show v.tree.val (Kt.strand (st.C.shore v.root)) (κ (st.lpCname pl v.root)) κ ℓ =
      v.tree.val (Kt.strand (st.C.shore v.root)) (κ (st.cname v.root)) κ ℓ
    rw [st.lpCname_off pl (dat.rest_root_ne inv hv)]
  have hH : (st.lpDeco pl).vertexVal Kt (st.lpH' pl) κ ℓ =
      pl.dec (κ (st.cname (st.lpR₂ pl))) (pl.n.map ℓ) *
        (CForest.ofList pl.Th).val (Kt.strand (st.lpS pl)) (κ (st.cname (st.lpR₂ pl))) κ ℓ := by
    show (CTree.copy (CForest.ofList (pl.Tdec ++ pl.Th))).val (Kt.strand (st.C.shore (st.lpKi pl)))
      (κ (st.lpCname pl (st.lpKi pl))) κ ℓ = _
    rw [dat.shore_ki inv]
    unfold OState.lpCname
    rw [Function.update_self]
    rcases dat.dec with ⟨hT, -, hd⟩ | ⟨dd, -, hT, -, hd⟩
    · rw [hT, hd, List.nil_append, one_mul]
      rfl
    · rw [hT, hd]
      rfl
  show ((st.frameD (move.cut st.C) (st.lpData Kt move)).verts.map fun v =>
    (st.lpDeco pl).vertexVal Kt v κ ℓ).prod = _
  rw [dat.frameD_verts inv move]
  simp only [List.map_cons, List.prod_cons, hrest, hH, OState.lpPsi]
  ring

/-- The darts of the black faces other than the edge before `P_i` keep their decorations after the move. -/
theorem OState.lp_hostWord_same (st : OState D) (pl : LeafPlan D) (Kt : OpenKit) (κ ℓ : ℕ → ℕ) {L : List D}
    (hL : ∀ e ∈ L, e ≠ st.S.right (st.lpKi pl)) : (st.lpDeco pl).hostWord Kt L κ ℓ = st.deco.hostWord Kt L κ ℓ := by
  refine Deco.hostWord_congr _ _ L κ κ ℓ ℓ fun e he => ⟨?_, rfl, ?_⟩
  · show fringeMat Kt (st.lpFringes pl e) κ ℓ = fringeMat Kt (st.fringes e) κ ℓ
    rw [st.lpFringes_off pl (hL e he)]
  · show κ (st.lpCname pl (st.S.right e)) = κ (st.cname (st.S.right e))
    rw [st.lpCname_off pl fun h => hL e he (by rw [← h, st.C.pairInvolutive])]

include inv dat in
/-- The darts of the other black faces are not the edge before `P_i`. -/
theorem LeafData.restB_off {ds : List D} (hds : ds ∈ pl.restB) : ∀ e ∈ ds, e ≠ st.S.right (st.lpKi pl) := by
  intro e he h
  obtain ⟨Fr', hFr⟩ := dat.shapeF inv
  have hb : ds ∈ st.blacks := by rw [dat.blacks]; exact List.mem_cons_of_mem _ hds
  have hF := dat.memF
  have heF : e ∈ st.S.right pl.d :: st.S.left pl.d :: pl.Fr := by rw [h, hFr]; simp
  have hnd := (inv.blacks_unique).1
  rw [dat.blacks] at hnd
  have := (inv.blacks_unique).2 ds hb _ hF he heF
  exact (List.nodup_cons.mp hnd).1 (this ▸ hds)

include inv dat move in
/-- **The hosts after the move**: `F` reads the renamed interval and the merged corner, named as `P_j`, after `X₁`. -/
theorem LeafData.host' (κ ℓ : ℕ → ℕ) : (st.frameD (move.cut st.C) (st.lpData Kt move)).hostProd Kt κ ℓ =
    Matrix.trace (1 * fringeMat Kt (m2Renamed (st.lpInterval pl) pl.y') κ ℓ *
      cornerAt Kt (st.lpS pl) (κ (st.cname (st.lpR₂ pl))) * st.lpX₁ Kt pl κ ℓ) * st.lpRh Kt pl κ ℓ := by
  obtain ⟨Fr', hFr⟩ := dat.shapeF inv
  have hnd := (inv.records.blackCycle _ dat.memF).1.nodup
  rw [hFr] at hnd
  have hoff : ∀ e ∈ Fr', e ≠ st.S.right (st.lpKi pl) := fun e he h => by
    have h₂ := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2
    exact (List.nodup_append.mp h₂).2.2 e he _ (List.mem_singleton_self _) h
  have hF : (st.lpDeco pl).hostWord Kt pl.Fr κ ℓ =
      st.lpX₁ Kt pl κ ℓ * (fringeMat Kt (m2Renamed (st.lpInterval pl) pl.y') κ ℓ *
        cornerAt Kt (st.lpS pl) (κ (st.cname (st.lpR₂ pl)))) := by
    unfold OState.lpX₁
    rw [hFr, List.dropLast_concat, Deco.hostWord_append_single, st.lp_hostWord_same pl Kt κ ℓ hoff]
    show _ * (fringeMat Kt (st.lpFringes pl (st.S.right (st.lpKi pl))) κ ℓ *
      cornerAt Kt (st.C.shore (st.S.right (st.S.right (st.lpKi pl))))
        (κ (st.lpCname pl (st.S.right (st.S.right (st.lpKi pl)))))) = _
    unfold OState.lpFringes OState.lpCname
    rw [Function.update_self, st.C.pairInvolutive, Function.update_self, fringeMat_append, dat.shore_ki inv]
    simp only [Matrix.mul_assoc]
  have hr : (pl.restB.map fun ds => Matrix.trace ((st.lpDeco pl).hostWord Kt ds κ ℓ)).prod = st.lpRh Kt pl κ ℓ := by
    unfold OState.lpRh
    congr 1
    refine List.map_congr_left fun ds hds => ?_
    rw [st.lp_hostWord_same pl Kt κ ℓ (dat.restB_off inv hds)]
  show ((st.frameD (move.cut st.C) (st.lpData Kt move)).blacks.map fun ds =>
    Matrix.trace ((st.lpDeco pl).hostWord Kt ds κ ℓ)).prod = _
  rw [dat.frameD_blacks inv move]
  simp only [List.map_cons, List.prod_cons]
  rw [hF, hr, Matrix.trace_mul_comm]
  simp only [Matrix.one_mul, Matrix.mul_assoc]

include inv dat in
/-- **The white corner of `u` holds the legs of its tree**, which has no leaves. -/
theorem LeafData.u_legs : st.seg (st.S.left pl.d) = pl.Tu.legs.map Sum.inl ∧ pl.Tu.leaves = [] := by
  have hw : (⟨[st.lpR₂ pl, pl.d], pl.petal⟩ : WRec D) ∈ st.whites := by rw [dat.whites]; exact List.mem_cons_self
  have hm := inv.inner_marks _ hw
  have hin : ∀ x ∈ st.seg (st.S.left pl.d), x ∈ st.deco.reading [st.lpR₂ pl, pl.d] := by
    intro x hx
    rw [Deco.reading_pair]
    have e : st.deco.right (st.lpR₂ pl) = st.S.left pl.d := st.C.pairInvolutive _
    rw [e]
    simp only [List.mem_append]
    tauto
  have hlegs : ∀ x ∈ st.seg (st.S.left pl.d), ∃ n, x = Sum.inl n := by
    intro x hx
    rcases inv.seg_items _ (dat.white_left inv) x hx with hl | rfl | rfl
    · exact hl
    · exact absurd (hin _ hx) hm.1
    · exact absurd (hin _ hx) hm.2
  have hitems : pl.Tu.items = st.seg (st.S.left pl.d) := by
    have h := inv.items _ dat.memU
    change pl.Tu.items = ([st.S.left pl.d].map st.cornerItems).flatten at h
    rw [h]
    simp [OState.cornerItems, dat.white_left inv]
  have hleaves : pl.Tu.leaves = [] := by
    rw [CTree.leaves_eq_items, hitems, List.filterMap_eq_nil_iff]
    intro x hx
    obtain ⟨n, rfl⟩ := hlegs x hx
    rfl
  exact ⟨by rw [← hitems, items_of_leaves_nil hleaves], hleaves⟩

include inv dat in
/-- **The petal reads the interval, then the first sides of the stack of `P_i`.** -/
theorem LeafData.petal_reading :
    itemLegs (st.deco.reading [st.lpR₂ pl, pl.d]) = intervalLegs (st.lpInterval pl) ++ stackFirst pl.ps := by
  rw [Deco.reading_pair]
  have e₁ : st.deco.right (st.lpR₂ pl) = st.S.left pl.d := st.C.pairInvolutive _
  have e₂ : st.deco.right pl.d = st.lpR₁ pl := rfl
  have s₁ : st.deco.seg (st.S.left pl.d) = pl.Tu.legs.map Sum.inl := (dat.u_legs inv).1
  have s₂ : st.deco.seg (st.lpR₁ pl) = (stackFirst pl.ps).map Sum.inl := dat.seg_r₁ inv
  rw [e₁, e₂, s₁, s₂]
  simp only [itemLegs_append, itemLegs_map_inl, OState.lpInterval, intervalLegs, List.flatMap_append,
    List.flatMap_cons, Deco.fringeLegs, OState.deco]
  simp only [List.append_assoc]
  rfl

include inv dat in
/-- **The regions before the move**: the petal reads the term on the first sides of the stack and the interval. -/
theorem LeafData.region (κ ℓ : ℕ → ℕ) : st.frame.regionProd ℓ * st.frame.outerVal Kt κ ℓ =
    sumOver Kt.dim pl.Aw (fun m => pl.L ((stackFirst pl.ps).map ℓ ++ (intervalLegs (st.lpInterval pl)).map ℓ) m *
      pl.ω m) * st.lpRd Kt pl κ ℓ := by
  show (st.whites.map fun w => w.R ((itemLegs (st.deco.reading w.ds)).map ℓ)).prod * st.frame.outerVal Kt κ ℓ = _
  rw [dat.whites]
  simp only [List.map_cons, List.prod_cons]
  rw [dat.petal_reading inv, dat.petal_eq, List.map_append, List.drop_left' (List.length_map _),
    List.take_left' (List.length_map _)]
  unfold OState.lpRd OState.lpRW
  ring

end Step

end SymPlGH.Decision.Even.Open
