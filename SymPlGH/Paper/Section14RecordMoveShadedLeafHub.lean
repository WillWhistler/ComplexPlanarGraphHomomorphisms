module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafVerts
public import SymPlGH.Paper.Section14RecordMoveShadedLeafTrees
public import SymPlGH.Paper.Section14RecordMoveShadedGraftIn
public import SymPlGH.Paper.Section14RecordMoveShadedEnds

/-!
# The tree of the hub after the shaded doubled leaf (Lemma 14.9(b), proof of Lemma 14.23)

Away from the final digon the record of the hub after the move matches the new tree of the hub of the record, under
the program of the normal forms and the naming after the move: at `y` when the leaf lies on the shore `L`
(`sl_hub_y`), at `x` when it lies on the shore `R` (`sl_hub_x`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {D : Type} [Fintype D] [DecidableEq D]
  {st : OState D} {r : Record} {nm : Naming} {e : D ≃ Fin r.graph.count}

/-- **Away from the final digon the hub has degree at least four.** -/
theorem sl_final_false (hd : DenotesE Kt K r nm e st) {y : D}
    (hdeg : st.S.left (st.S.left (st.S.right y)) ≠ st.S.right y) : r.graph.slFinal (e y).val = false := by
  obtain ⟨-, ⟨hL, hR, -⟩, -⟩ := hd
  unfold DartCode.slFinal
  have h : r.graph.L (r.graph.L (r.graph.R (e y).val)) = (e (st.S.left (st.S.left (st.S.right y)))).val := by
    rw [hL, hL, hR]; rfl
  have h' : r.graph.R (e y).val = (e (st.S.right y)).val := (hR y).symm
  rw [h, h']
  exact decide_eq_false fun he => hdeg (e.injective (Fin.ext he))

/-- **Away from the final digon read on the record, the hub has degree at least four in the state.** -/
theorem sl_deg_of_final (hd : DenotesE Kt K r nm e st) {y : D} (hf : r.graph.slFinal (e y).val = false) :
    st.S.left (st.S.left (st.S.right y)) ≠ st.S.right y := by
  intro h
  obtain ⟨-, ⟨hL, hR, -⟩, -⟩ := hd
  unfold DartCode.slFinal at hf
  have e₁ : r.graph.L (r.graph.L (r.graph.R (e y).val)) = (e (st.S.left (st.S.left (st.S.right y)))).val := by
    rw [hL, hL, hR]; rfl
  have e₂ : r.graph.R (e y).val = (e (st.S.right y)).val := (hR y).symm
  rw [e₁, e₂, h] at hf
  simp at hf

/-- **The bigon dart `e₁` of the plan**: black, and not its own image under the face permutation. -/
theorem sl_e₁_facts (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) {y e₁ : D}
    (ha : Applies r .shadedLeaf (e y).val) (he₁ : (e e₁).val = r.graph.sbE₁ (e y).val) :
    st.C.faceColour e₁ = true ∧ facePerm st.S e₁ ≠ e₁ := by
  obtain ⟨y', y₁, -, -, two, hcol, -, hy₁, -, -⟩ := sl_bigon_of_applies hd hu ha
  have h : y₁ = e₁ := e.injective (Fin.ext (by rw [hy₁, he₁]))
  subst h
  exact ⟨hcol, fun h => two.1 h.symm⟩

/-- **The record of the hub at `y` matches the new tree of `y`**, when the leaf lies on the shore `L`, away from the
final digon: for the normalized lifted state `S₀` and the plan `pl` of a black bigon at `e₁ = e₀` whose record of `y`
is the record of `y` of the normal form of the lift. -/
theorem sl_hub_y (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r)
    {ds : List D} (hp : st.pieces = [.face ds]) {c y : D} (spot : LiftSpot st ds c)
    (ha : Applies r .shadedLeaf (e y).val) (hdeg : st.S.left (st.S.left (st.S.right y)) ≠ st.S.right y)
    (hside : r.graph.slSide (e y).val = false)
    (S₀ : OState D) (pl : BBPlan D) (e₀ : D) (hS : S₀.S = st.S) (hcn : S₀.cname = st.cname)
    (hfr : S₀.fringes = st.fringes) (he₁ : (e pl.e₁).val = r.graph.sbE₁ (e y).val)
    (hw : (st.liftAt c).bbVY e₀ = ⟨S₀.bbRy pl, pl.dsY ++ [S₀.bbE₂ pl, S₀.bbRe₁ pl, S₀.bbH₁ pl], pl.Ty⟩)
    (hbRy : st.black (S₀.bbRy pl) = true) (hbRe₁ : st.black (S₀.bbRe₁ pl) = true) (fresh : BBFresh Kt S₀ pl)
    {F : Type} (f : F ↪ D) (a : VRec F) (hpa : (S₀.bbY' pl Kt).pullTo f = some a) (T : CTree)
    (hT : T.clean = (CTree.clearDead a.tree.stripMarks).clean) (sd : Bool) :
    CTree.Matches Kt sd T ((r.slParts (e y).val).ny.1.toCTree (r.slParts (e y).val).ny.2.1.1
      (slNaming r (e y).val nm pl.zpx pl.zpy pl.zLx pl.zLy)) := by
  set d := (e y).val with hdd
  obtain ⟨hb, hne⟩ := sl_e₁_facts hd hu ha he₁
  have sh := slShape_of_denotes hd hu hrun ha
  have hd' := hd
  obtain ⟨-, ⟨hL, hR, -, -, hN, -⟩, -⟩ := hd'
  have hF : ∀ z, (e (facePerm st.S z)).val = r.graph.F (e z) := sb_enum_face hL hR
  have hLinv : ∀ z, r.graph.sbLinv (e z).val = (e (st.S.left⁻¹ z)).val := fun z => by
    show r.graph.Lpre (e z) = _
    rw [Lpre_enum r.graph e hL hR]
  -- the inputs of the grafts
  have H : SBGraftIn Kt r d nm pl.zpx pl.zpy pl.zLx pl.zLy (S₀.bbJ pl) (S₀.bbI pl) := by
    have e₁ : S₀.bbJ pl = st.fringes (facePerm st.S pl.e₁) := by
      show S₀.fringes (facePerm S₀.S pl.e₁) = _; rw [hfr, hS]
    have e₂ : S₀.bbI pl = st.fringes pl.e₁ := by show S₀.fringes pl.e₁ = _; rw [hfr]
    rw [e₁, e₂]
    have l₁ := fresh.len_px; have l₂ := fresh.len_py; have l₃ := fresh.len_Lx; have l₄ := fresh.len_Ly
    rw [e₂] at l₁ l₂
    rw [e₁, e₂] at l₃ l₄
    exact sbGraftIn_of_denotes hd hu hrun he₁ hb hne sh.hangFree sh.hangNormal l₁ l₂ l₃ l₄
  -- the record of `y` in the normal form of the lift
  have hwm : (st.liftAt c).bbVY e₀ ∈ ((st.liftAt c).bbRerooted e₀).verts :=
    bbVY_mem _ e₀ (by rw [hw]; simp)
  have hz : S₀.bbE₂ pl ∈ ((st.liftAt c).bbVY e₀).root :: ((st.liftAt c).bbVY e₀).ds := by rw [hw]; simp
  have hbw : st.black ((st.liftAt c).bbVY e₀).root = true := by rw [hw]; exact hbRy
  obtain ⟨-, v, hv, -, hroot, hM, hTy₀⟩ := sb_end_data hd hu hp spot hwm hz hbw
  have hez : (e (S₀.bbE₂ pl)).val = r.graph.sbE₂ d := by
    show (e (facePerm S₀.S pl.e₁)).val = _
    rw [hS, hF, he₁]; rfl
  rw [hez] at hroot hM hTy₀
  have hwr : (e ((st.liftAt c).bbVY e₀).root).val = r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d)) := by
    rw [hw]
    show (e (S₀.S.left⁻¹ (S₀.S.left⁻¹ (S₀.S.right pl.e₁)))).val = _
    rw [hS, ← hLinv, ← hLinv, hR, he₁]
    rfl
  rw [hwr, hw] at hTy₀
  have hcQ : st.cname (S₀.bbRe₁ pl) = r.graph.sbCname (r.graph.sbQ d) := by
    rw [hN _ hbRe₁]
    show r.graph.cornerNames.getD (e (S₀.S.right pl.e₁)) 0 = _
    rw [hS]
    show _ = r.graph.cornerNames.getD (r.graph.R (r.graph.sbE₁ d)) 0
    rw [hR, he₁]
    rfl
  have hmk := hu.cname_mark _ hbRe₁
  rw [hcQ] at hmk
  have hleaves : (sbYg Kt (S₀.bbJ pl) (S₀.bbI pl) pl.zpy pl.zLy).leaves = [] := by
    refine ygTree_leaves_nil Kt _ _ _ fun g hg => ?_
    rcases List.mem_append.mp hg with hg | hg
    · exact (hu.fringe_ok _ g (by rw [← hfr]; exact hg)).1
    · exact (hu.fringe_ok _ g (by rw [← hfr]; exact hg)).1
  have hc : r.graph.slClosedY d = false := by
    unfold DartCode.slClosedY
    rw [hside, sl_final_false hd hdeg]; rfl
  refine sl_y_matches hrun hc H v.tree hM.2
    (sb_vert_legs_free hd hu he₁ hb hv hM.1.1) sh.rootY pl.Ty hTy₀ hmk.1 hmk.2
    (by rw [hleaves]; simp) (by rw [hleaves]; simp) T ?_ sd
  rw [hT, VRec.pullTo_tree hpa]
  show (CTree.clearDead (pl.Ty.substAt (S₀.cname (S₀.bbRe₁ pl)) (S₀.bbYg pl Kt)).stripMarks).clean = _
  rw [hcn, hcQ]
  rfl

/-- **The record of the hub at `x` matches the new tree of `x`**, when the leaf lies on the shore `R`, away from the
final digon: for the normalized lifted state `S₀` and the plan `pl` of a black bigon at `e₁ = e₀` whose record of `x`
is the record of `x` of the normal form of the lift. -/
theorem sl_hub_x (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r)
    {ds : List D} (hp : st.pieces = [.face ds]) {c y : D} (spot : LiftSpot st ds c)
    (ha : Applies r .shadedLeaf (e y).val) (hdeg : st.S.left (st.S.left (st.S.right y)) ≠ st.S.right y)
    (hside : r.graph.slSide (e y).val = true)
    (S₀ : OState D) (pl : BBPlan D) (e₀ : D) (hS : S₀.S = st.S) (hcn : S₀.cname = st.cname)
    (hfr : S₀.fringes = st.fringes) (he₁ : (e pl.e₁).val = r.graph.sbE₁ (e y).val)
    (hw : (st.liftAt c).bbVX e₀ = ⟨S₀.bbRx pl, pl.dsX ++ [pl.e₁, S₀.bbRe₂ pl, S₀.bbH₂ pl], pl.Tx⟩)
    (hbRx : st.black (S₀.bbRx pl) = true) (hbRe₂ : st.black (S₀.bbRe₂ pl) = true) (fresh : BBFresh Kt S₀ pl)
    {F : Type} (f : F ↪ D) (a : VRec F) (hpa : (S₀.bbX' pl Kt).pullTo f = some a) (T : CTree)
    (hT : T.clean = (CTree.clearDead a.tree.stripMarks).clean) (sd : Bool) :
    CTree.Matches Kt sd T ((r.slParts (e y).val).nx.1.toCTree (r.slParts (e y).val).ny.2.1.1
      (slNaming r (e y).val nm pl.zpx pl.zpy pl.zLx pl.zLy)) := by
  set d := (e y).val with hdd
  obtain ⟨hb, hne⟩ := sl_e₁_facts hd hu ha he₁
  have sh := slShape_of_denotes hd hu hrun ha
  have hd' := hd
  obtain ⟨-, ⟨hL, hR, -, -, hN, -⟩, -⟩ := hd'
  have hF : ∀ z, (e (facePerm st.S z)).val = r.graph.F (e z) := sb_enum_face hL hR
  have hLinv : ∀ z, r.graph.sbLinv (e z).val = (e (st.S.left⁻¹ z)).val := fun z => by
    show r.graph.Lpre (e z) = _
    rw [Lpre_enum r.graph e hL hR]
  -- the inputs of the grafts
  have H : SBGraftIn Kt r d nm pl.zpx pl.zpy pl.zLx pl.zLy (S₀.bbJ pl) (S₀.bbI pl) := by
    have e₁ : S₀.bbJ pl = st.fringes (facePerm st.S pl.e₁) := by
      show S₀.fringes (facePerm S₀.S pl.e₁) = _; rw [hfr, hS]
    have e₂ : S₀.bbI pl = st.fringes pl.e₁ := by show S₀.fringes pl.e₁ = _; rw [hfr]
    rw [e₁, e₂]
    have l₁ := fresh.len_px; have l₂ := fresh.len_py; have l₃ := fresh.len_Lx; have l₄ := fresh.len_Ly
    rw [e₂] at l₁ l₂
    rw [e₁, e₂] at l₃ l₄
    exact sbGraftIn_of_denotes hd hu hrun he₁ hb hne sh.hangFree sh.hangNormal l₁ l₂ l₃ l₄
  -- the record of `x` in the normal form of the lift
  have hwm : (st.liftAt c).bbVX e₀ ∈ ((st.liftAt c).bbRerooted e₀).verts :=
    bbVX_mem _ e₀ (by rw [hw]; simp)
  have hz : pl.e₁ ∈ ((st.liftAt c).bbVX e₀).root :: ((st.liftAt c).bbVX e₀).ds := by rw [hw]; simp
  have hbw : st.black ((st.liftAt c).bbVX e₀).root = true := by rw [hw]; exact hbRx
  obtain ⟨-, v, hv, -, hroot, hM, hTx₀⟩ := sb_end_data hd hu hp spot hwm hz hbw
  rw [he₁] at hroot hM hTx₀
  have hwr : (e ((st.liftAt c).bbVX e₀).root).val = r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d)) := by
    rw [hw]
    show (e (S₀.S.left⁻¹ (S₀.S.left⁻¹ (S₀.S.right (facePerm S₀.S pl.e₁))))).val = _
    rw [hS, ← hLinv, ← hLinv, hR, hF, he₁]
    rfl
  rw [hwr, hw] at hTx₀
  have hcP : st.cname (S₀.bbRe₂ pl) = r.graph.sbCname (r.graph.sbP d) := by
    rw [hN _ hbRe₂]
    show r.graph.cornerNames.getD (e (S₀.S.right (facePerm S₀.S pl.e₁))) 0 = _
    rw [hS]
    show _ = r.graph.cornerNames.getD (r.graph.R (r.graph.F (r.graph.sbE₁ d))) 0
    rw [hR, hF, he₁]
    rfl
  have hmk := hu.cname_mark _ hbRe₂
  rw [hcP] at hmk
  have hleaves : (sbXg Kt (S₀.bbJ pl) (S₀.bbI pl) pl.zpx pl.zLx).leaves = [] := by
    refine xgTree_leaves_nil _ _ _ _ _ fun g hg => ?_
    rcases List.mem_append.mp hg with hg | hg
    · exact (hu.fringe_ok _ g (by rw [← hfr]; exact hg)).1
    · exact (hu.fringe_ok _ g (by rw [← hfr]; exact hg)).1
  have hc : r.graph.slClosedX d = false := by
    unfold DartCode.slClosedX
    rw [hside, sl_final_false hd hdeg]; rfl
  refine sl_x_matches hrun hc H v.tree hM.2
    (sb_vert_legs_free hd hu he₁ hb hv hM.1.1) sh.rootX pl.Tx hTx₀ hmk.1 hmk.2
    (by rw [hleaves]; simp) (by rw [hleaves]; simp) T ?_ sd
  rw [hT, VRec.pullTo_tree hpa]
  show (CTree.clearDead (pl.Tx.substAt (S₀.cname (S₀.bbRe₂ pl)) (S₀.bbXg pl Kt)).stripMarks).clean = _
  rw [hcn, hcP]
  rfl

/-- The new tree of the hub reads the same on any extension of the program of the normal forms. -/
theorem Record.slHubTree_extend {K : RecordKit} {r : Record} (hI : RunInv K r) (d : ℕ) (more : WordProgram)
    (nm' : Naming) :
    (r.slHubTree d).toCTree (r.slProgram d ++ more) nm' = (r.slHubTree d).toCTree (r.slProgram d) nm' := by
  have hy := Record.sl_norm_y hI d shadedKit₀ false
  have hpx := Record.sl_pre_x hI d
  have hpy := Record.sl_pre_y hI d
  have sx := RTree.norm_spec shadedKit₀ false (r.slTx d)
    ((r.sbParts d).sLL.2, 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length) (Record.sb_sLL_spec hI d).2.1 hpx.1 hpx.2.1 hpx.2.2
  have sy := RTree.norm_spec shadedKit₀ false (r.slTy d) (r.slParts d).nx.2.1 (Record.sl_norm_x hI d shadedKit₀ false).backward
    hpy.1 hpy.2.1 hpy.2.2
  rw [← Record.slParts_nx] at sx
  rw [← Record.slParts_ny] at sy
  unfold Record.slHubTree Record.slProgram
  split
  · refine RTree.toCTree_append _ more hy.backward nm' nm' _ ?_ fun _ _ _ _ => rfl
    obtain ⟨m, hm⟩ := hy.grow
    exact RTree.nodesBelow_le (by rw [hm]; simp) _ sx.2.1
  · exact RTree.toCTree_append _ more hy.backward nm' nm' _ sy.2.1 fun _ _ _ _ => rfl

/-- **The record of the hub after the shaded doubled leaf matches the new tree of the hub**, away from the final
digon, on any extension of the program of the normal forms. -/
theorem SLCase.Valid.hub {c y : D} {k : SLCase D} (h : SLCase.Valid Kt st c y k)
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r)
    {ds : List D} (hp : st.pieces = [.face ds]) (spot : LiftSpot st ds c) (hb : st.C.faceColour y = true)
    (move : LeafAt st.S st.OuterP (fun _ => False) y) (hcd : ¬ st.S.left.SameCycle c y)
    (ha : Applies r .shadedLeaf (e y).val) (hdeg : st.S.left (st.S.left (st.S.right y)) ≠ st.S.right y)
    (more : WordProgram) (a : VRec k.Dart) (T : CTree)
    (hpa : (SLCase.hubRec Kt k).pullTo (k.move₁.cut k.S₀.C).flag = some a)
    (hT : T.clean = (CTree.clearDead a.tree.stripMarks).clean) (sd : Bool) :
    CTree.Matches Kt sd T ((r.slHubTree (e y).val).toCTree (r.slProgram (e y).val ++ more)
      (slNaming r (e y).val nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)) := by
  rw [Record.slHubTree_extend hrun]
  have inv := SLCase.Valid.stateInv hu hp spot hb move hcd h
  obtain ⟨he1, -⟩ := SLCase.Valid.e₁_enum h hd hu ha
  obtain ⟨-, hside⟩ := SLCase.Valid.hub_root h hd hu ha
  cases h with
  | lx pl he fresh move₁ dat =>
    have hv : ((st.liftAt c).blNorm y false).verts = (st.liftAt c).bbVX (blE (st.liftAt c).S y false) ::
        (st.liftAt c).bbVY (blE (st.liftAt c).S y false) :: (st.liftAt c).bbVRest₂ (blE (st.liftAt c).S y false) := rfl
    have hw := (List.cons.inj (List.cons.inj (hv.symm.trans dat.verts)).2).1
    have hm : (st.liftAt c).bbVY (blE (st.liftAt c).S y false) ∈ ((st.liftAt c).blNorm y false).verts := by
      rw [hv]; exact List.mem_cons_of_mem _ List.mem_cons_self
    have hbr := inv.root_black hm
    rw [hw] at hbr
    unfold Record.slHubTree Record.slProgram
    rw [hside]
    exact sl_hub_y hd hu hrun hp spot ha hdeg hside ((st.liftAt c).blNorm y false) pl _ rfl rfl rfl he1 hw hbr
      (dat.toBBBase.black_re₁ inv) fresh _ a hpa T hT sd
  | lxo pl he fresh move₁ dat w L hWo =>
    have hv : ((st.liftAt c).blNorm y false).verts = (st.liftAt c).bbVX (blE (st.liftAt c).S y false) ::
        (st.liftAt c).bbVY (blE (st.liftAt c).S y false) :: (st.liftAt c).bbVRest₂ (blE (st.liftAt c).S y false) := rfl
    have hw := (List.cons.inj (List.cons.inj (hv.symm.trans dat.verts)).2).1
    have hm : (st.liftAt c).bbVY (blE (st.liftAt c).S y false) ∈ ((st.liftAt c).blNorm y false).verts := by
      rw [hv]; exact List.mem_cons_of_mem _ List.mem_cons_self
    have hbr := inv.root_black hm
    rw [hw] at hbr
    unfold Record.slHubTree Record.slProgram
    rw [hside]
    exact sl_hub_y hd hu hrun hp spot ha hdeg hside ((st.liftAt c).blNorm y false) pl _ rfl rfl rfl he1 hw hbr
      (dat.toBBBase.black_re₁ inv) fresh _ a hpa T hT sd
  | ly pl he fresh move₁ dat =>
    have hv : ((st.liftAt c).blNorm y true).verts = (st.liftAt c).bbVX (blE (st.liftAt c).S y true) ::
        (st.liftAt c).bbVY (blE (st.liftAt c).S y true) :: (st.liftAt c).bbVRest₂ (blE (st.liftAt c).S y true) := rfl
    have hw := (List.cons.inj (hv.symm.trans dat.verts)).1
    have hm : (st.liftAt c).bbVX (blE (st.liftAt c).S y true) ∈ ((st.liftAt c).blNorm y true).verts := by
      rw [hv]; exact List.mem_cons_self
    have hbr := inv.root_black hm
    rw [hw] at hbr
    unfold Record.slHubTree Record.slProgram
    rw [hside]
    exact sl_hub_x hd hu hrun hp spot ha hdeg hside ((st.liftAt c).blNorm y true) pl _ rfl rfl rfl he1 hw hbr
      (dat.toBBBase.black_re₂ inv) fresh _ a hpa T hT sd
  | lyo pl he fresh move₁ dat w L hWo =>
    have hv : ((st.liftAt c).blNorm y true).verts = (st.liftAt c).bbVX (blE (st.liftAt c).S y true) ::
        (st.liftAt c).bbVY (blE (st.liftAt c).S y true) :: (st.liftAt c).bbVRest₂ (blE (st.liftAt c).S y true) := rfl
    have hw := (List.cons.inj (hv.symm.trans dat.verts)).1
    have hm : (st.liftAt c).bbVX (blE (st.liftAt c).S y true) ∈ ((st.liftAt c).blNorm y true).verts := by
      rw [hv]; exact List.mem_cons_self
    have hbr := inv.root_black hm
    rw [hw] at hbr
    unfold Record.slHubTree Record.slProgram
    rw [hside]
    exact sl_hub_x hd hu hrun hp spot ha hdeg hside ((st.liftAt c).blNorm y true) pl _ rfl rfl rfl he1 hw hbr
      (dat.toBBBase.black_re₂ inv) fresh _ a hpa T hT sd
  | lyd pl he fresh move₁ dat =>
    exfalso
    apply hdeg
    have hS : ((st.liftAt c).blNorm y true).S = st.S := rfl
    have hrx := dat.rx_eq inv
    unfold OState.bbRx OState.bbH₂ at hrx
    have hy : st.S.right y = ((st.liftAt c).blNorm y true).bbRe₂ pl := by
      rw [← he]; rfl
    rw [hy]
    have h2 := congrArg (fun z => st.S.left (st.S.left z)) hrx
    simp only [hS] at h2
    change st.S.left (st.S.left (st.S.left⁻¹ (st.S.left⁻¹ _))) = _ at h2
    simp only [Equiv.apply_symm_apply, Equiv.Perm.inv_def] at h2
    exact h2.symm

/-- **The vertex records of the state after the shaded doubled leaf match the vertex trees of the record after the
move** (the trees of `Denotes`), away from the final digon, on every program extending both the program of the record
and the program of the normal forms, under the naming after the move. -/
theorem SLCase.Valid.verts_match {c y : D} {k : SLCase D} (h : SLCase.Valid Kt st c y k)
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r) (hcl : st.Clean)
    {ds : List D} (hp : st.pieces = [.face ds]) (spot : LiftSpot st ds c) (hb : st.C.faceColour y = true)
    (move : LeafAt st.S st.OuterP (fun _ => False) y) (hcd : ¬ st.S.left.SameCycle c y)
    (ha : Applies r .shadedLeaf (e y).val) (hdeg : st.S.left (st.S.left (st.S.right y)) ≠ st.S.right y)
    (ws : WordProgram) (hws₁ : ∃ m, ws = r.program ++ m) (hws₂ : ∃ m, ws = r.slProgram (e y).val ++ m)
    (e' : k.Dart ≃ Fin (ubCode r.graph (e y)).count)
    (he' : ∀ z, (e' z).val = rankBelow (ubKeep r.graph (e y)) (e ((k.move₁.cut k.S₀.C).flag z))) :
    ∃ vs : List (VRec k.Dart), vs.Perm (k.final Kt).verts ∧ List.Forall₂ (fun (v : VRec k.Dart) (w : ℕ × RTree) =>
      (e' v.root).val = w.1 ∧ CTree.Matches Kt ((k.final Kt).C.shore v.root) v.tree
        (w.2.toCTree ws (slNaming r (e y).val nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy))) vs
      (((r.vertexTrees.set (if r.graph.slSide (e y).val then (r.sbParts (e y).val).ix else (r.sbParts (e y).val).iy)
        ((if r.graph.slSide (e y).val then (r.sbParts (e y).val).vx else (r.sbParts (e y).val).vy).1.1,
          r.slHubTree (e y).val)).eraseIdx
            (if r.graph.slSide (e y).val then (r.sbParts (e y).val).iy else (r.sbParts (e y).val).ix)).map
              fun v => (rankBelow (ubKeep r.graph (e y)) v.1, v.2)) := by
  obtain ⟨m₁, rfl⟩ := hws₁
  obtain ⟨m₂, hm₂⟩ := hws₂
  refine SLCase.Valid.final_verts h hd hu hrun hcl hp spot hb move hcd ha hdeg _ _ _ _ m₁ e' he' ?_
  intro a T hpa hT sd
  rw [hm₂]
  exact SLCase.Valid.hub h hd hu hrun hp spot hb move hcd ha hdeg m₂ a T hpa hT sd

end SymPlGH.Paper.Section14Record
