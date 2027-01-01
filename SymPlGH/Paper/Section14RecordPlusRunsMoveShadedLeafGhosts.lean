module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafAt
public import SymPlGH.Paper.Section14RecordMoveShadedLeafHub
public import SymPlGH.Paper.Section14RecordMoveShadedLeafFringes
public import SymPlGH.Paper.Section14RecordMoveShadedLeafOtherMatch
public import SymPlGH.Paper.Section14RecordMoveShadedFacesSides
public import SymPlGH.Paper.Section14RecordMoveShadedFacesStubs
public import SymPlGH.Paper.Section14RecordMoveShadedFacesClean0

/-!
# The ghost strips of the shaded doubled leaf in a face (proof of Lemma 14.23)

Read on the program and under the naming after the shaded doubled leaf, the pairs of sides of the removed crossings of
the hub have, up to order, the names and the atoms of the dead strips of the stripped record of the hub after the
black leaf petal (`sl_hub_y_dead`, `sl_hub_x_dead`, `SLCase.Valid.hub_dead`). The other records of the stripped state
have ghosts without legs, and no fringe along a black face holds a ghost; so the cleaning removes exactly the names on
the sides of the dead strips of the hub, and the strip pairs that a face form of the cleaning sums in a face have as
sides exactly the names of the closings of the removed crossings of the hub read in the face, with their atoms when
the face reads all of them (`SlAt.ghost_stubs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

/-- **The removed crossings of a tree before the normal forms named after the shaded doubled leaf**: their pairs of
sides, read on the program and under the naming after the move, are those read before the normal forms. -/
theorem Record.sl_closePairs_pre {K : RecordKit} {r : Record} {d : ℕ} (hI : RunInv K r) (nm : Naming)
    (zpx zpy zLx zLy : List ℕ) {t : RTree}
    (ht : t.Fine (r.sbParts d).sLL.2 (2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length)) :
    closePairs (r.slProgram d) (slNaming r d nm zpx zpy zLx zLy) t.deadCross =
        closePairs (r.sbParts d).sLL.2 (sbNaming₀ r d nm zpx zpy zLx zLy) t.deadCross ∧
      closeNames (r.slProgram d) (slNaming r d nm zpx zpy zLx zLy) t.deadCross =
        closeNames (r.sbParts d).sLL.2 (sbNaming₀ r d nm zpx zpy zLx zLy) t.deadCross := by
  obtain ⟨a, ea⟩ := (Record.sl_norm_x hI d shadedKit₀ false).grow
  obtain ⟨b, eb⟩ := (Record.sl_norm_y hI d shadedKit₀ false).grow
  have e : r.slProgram d = (r.sbParts d).sLL.2 ++ (a ++ b) := by
    show (r.slParts d).ny.2.1.1 = _
    rw [eb, ea, List.append_assoc]
  have h : ∀ x ∈ t.deadCross, ((r.slProgram d).word x.2.1).length = ((r.sbParts d).sLL.2.word x.2.1).length ∧
      ∀ s i, slNaming r d nm zpx zpy zLx zLy x.1 s i = sbNaming₀ r d nm zpx zpy zLx zLy x.1 s i := by
    intro x hx
    obtain ⟨hk, hp⟩ := RTree.mem_deadCross hx
    refine ⟨by rw [e, WordProgram.word_append _ _ (hp _ ht.1)], fun s i => ?_⟩
    rw [sl_naming_low_keep (hI := hI) (d := d) (nm := nm) (zpx := zpx) (zpy := zpy) (zLx := zLx) (zLy := zLy)
      (ht.2.1 _ hk)]
  exact ⟨closePairs_congr h, closeNames_congr h⟩

section Hub

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {D : Type} [Fintype D] [DecidableEq D]
  {st : OState D} {r : Record} {nm : Naming} {e : D ≃ Fin r.graph.count}

/-- **The removed crossings of the hub at `y` are the dead strips of its record after the black leaf petal**, when
the leaf lies on the shore `L`, away from the final digon: read on the program and under the naming after the move,
their pairs of sides have, up to order, the names and the atoms of those dead strips. -/
theorem sl_hub_y_dead (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r)
    {ds : List D} (hp : st.pieces = [.face ds]) {c y : D} (spot : LiftSpot st ds c)
    (ha : Applies r .shadedLeaf (e y).val) (hdeg : st.S.left (st.S.left (st.S.right y)) ≠ st.S.right y)
    (hside : r.graph.slSide (e y).val = false)
    (S₀ : OState D) (pl : BBPlan D) (e₀ : D) (hS : S₀.S = st.S) (hcn : S₀.cname = st.cname)
    (hfr : S₀.fringes = st.fringes) (he₁ : (e pl.e₁).val = r.graph.sbE₁ (e y).val)
    (hw : (st.liftAt c).bbVY e₀ = ⟨S₀.bbRy pl, pl.dsY ++ [S₀.bbE₂ pl, S₀.bbRe₁ pl, S₀.bbH₁ pl], pl.Ty⟩)
    (hbRy : st.black (S₀.bbRy pl) = true) (hbRe₁ : st.black (S₀.bbRe₁ pl) = true) (fresh : BBFresh Kt S₀ pl)
    {F : Type} (f : F ↪ D) (a : VRec F) (hpa : (S₀.bbY' pl Kt).pullTo f = some a) :
    (atomsOf (closePairs (r.slProgram (e y).val) (slNaming r (e y).val nm pl.zpx pl.zpy pl.zLx pl.zLy)
        (r.slStubsH (e y).val))).Perm (atomsOf a.tree.stripMarks.deadPairs) ∧
      (closeNames (r.slProgram (e y).val) (slNaming r (e y).val nm pl.zpx pl.zpy pl.zLx pl.zLy)
        (r.slStubsH (e y).val)).Perm (pairSides a.tree.stripMarks.deadPairs) := by
  set d := (e y).val with hdd
  obtain ⟨hb, hne⟩ := sl_e₁_facts hd hu ha he₁
  have sh := slShape_of_denotes hd hu hrun ha
  have hd' := hd
  obtain ⟨-, ⟨hL, hR, -, -, hN, -⟩, -⟩ := hd'
  have hF : ∀ z, (e (SymPlGH.Decision.Even.Open.facePerm st.S z)).val = r.graph.F (e z) := sb_enum_face hL hR
  have hLinv : ∀ z, r.graph.sbLinv (e z).val = (e (st.S.left⁻¹ z)).val := fun z => by
    show r.graph.Lpre (e z) = _
    rw [Lpre_enum r.graph e hL hR]
  -- the inputs of the grafts
  have H : SBGraftIn Kt r d nm pl.zpx pl.zpy pl.zLx pl.zLy (S₀.bbJ pl) (S₀.bbI pl) := by
    have e₁ : S₀.bbJ pl = st.fringes (SymPlGH.Decision.Even.Open.facePerm st.S pl.e₁) := by
      show S₀.fringes (SymPlGH.Decision.Even.Open.facePerm S₀.S pl.e₁) = _; rw [hfr, hS]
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
    show (e (SymPlGH.Decision.Even.Open.facePerm S₀.S pl.e₁)).val = _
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
  obtain ⟨Sy, hSy, hmy⟩ := sb_y_pre_merged hrun H v.tree hM.2 (sb_vert_legs_free hd hu he₁ hb hv hM.1.1) sh.rootY
  obtain ⟨hga, hgs⟩ := dead_pairs_graft hmy hTy₀ hSy hmk.1 hmk.2 (by rw [hleaves]; simp) (by rw [hleaves]; simp)
  have htr : a.tree =
      pl.Ty.substAt (r.graph.sbCname (r.graph.sbQ d)) (sbYg Kt (S₀.bbJ pl) (S₀.bbI pl) pl.zpy pl.zLy) := by
    rw [VRec.pullTo_tree hpa]
    show pl.Ty.substAt (S₀.cname (S₀.bbRe₁ pl)) (S₀.bbYg pl Kt) = _
    rw [hcn, hcQ]
    rfl
  have hst : r.slStubsH d = (r.sbTy₀ d).deadCross := by
    rw [Record.sl_stubsH_eq hrun sh]
    have hh : Record.slHubPre r d = r.slTy d := by unfold Record.slHubPre; rw [hside]; rfl
    rw [hh]
    unfold Record.slTy; rw [hc]; rfl
  obtain ⟨e₁, e₂⟩ := Record.sl_closePairs_pre hrun nm pl.zpx pl.zpy pl.zLx pl.zLy (sb_pre_y_fine₀ (d := d) hrun)
  rw [htr, hst]
  exact ⟨by rw [e₁]; exact hga, by rw [e₂]; exact hgs⟩

/-- **The removed crossings of the hub at `x` are the dead strips of its record after the black leaf petal**, when
the leaf lies on the shore `R`, away from the final digon. -/
theorem sl_hub_x_dead (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r)
    {ds : List D} (hp : st.pieces = [.face ds]) {c y : D} (spot : LiftSpot st ds c)
    (ha : Applies r .shadedLeaf (e y).val) (hdeg : st.S.left (st.S.left (st.S.right y)) ≠ st.S.right y)
    (hside : r.graph.slSide (e y).val = true)
    (S₀ : OState D) (pl : BBPlan D) (e₀ : D) (hS : S₀.S = st.S) (hcn : S₀.cname = st.cname)
    (hfr : S₀.fringes = st.fringes) (he₁ : (e pl.e₁).val = r.graph.sbE₁ (e y).val)
    (hw : (st.liftAt c).bbVX e₀ = ⟨S₀.bbRx pl, pl.dsX ++ [pl.e₁, S₀.bbRe₂ pl, S₀.bbH₂ pl], pl.Tx⟩)
    (hbRx : st.black (S₀.bbRx pl) = true) (hbRe₂ : st.black (S₀.bbRe₂ pl) = true) (fresh : BBFresh Kt S₀ pl)
    {F : Type} (f : F ↪ D) (a : VRec F) (hpa : (S₀.bbX' pl Kt).pullTo f = some a) :
    (atomsOf (closePairs (r.slProgram (e y).val) (slNaming r (e y).val nm pl.zpx pl.zpy pl.zLx pl.zLy)
        (r.slStubsH (e y).val))).Perm (atomsOf a.tree.stripMarks.deadPairs) ∧
      (closeNames (r.slProgram (e y).val) (slNaming r (e y).val nm pl.zpx pl.zpy pl.zLx pl.zLy)
        (r.slStubsH (e y).val)).Perm (pairSides a.tree.stripMarks.deadPairs) := by
  set d := (e y).val with hdd
  obtain ⟨hb, hne⟩ := sl_e₁_facts hd hu ha he₁
  have sh := slShape_of_denotes hd hu hrun ha
  have hd' := hd
  obtain ⟨-, ⟨hL, hR, -, -, hN, -⟩, -⟩ := hd'
  have hF : ∀ z, (e (SymPlGH.Decision.Even.Open.facePerm st.S z)).val = r.graph.F (e z) := sb_enum_face hL hR
  have hLinv : ∀ z, r.graph.sbLinv (e z).val = (e (st.S.left⁻¹ z)).val := fun z => by
    show r.graph.Lpre (e z) = _
    rw [Lpre_enum r.graph e hL hR]
  -- the inputs of the grafts
  have H : SBGraftIn Kt r d nm pl.zpx pl.zpy pl.zLx pl.zLy (S₀.bbJ pl) (S₀.bbI pl) := by
    have e₁ : S₀.bbJ pl = st.fringes (SymPlGH.Decision.Even.Open.facePerm st.S pl.e₁) := by
      show S₀.fringes (SymPlGH.Decision.Even.Open.facePerm S₀.S pl.e₁) = _; rw [hfr, hS]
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
    show (e (S₀.S.left⁻¹ (S₀.S.left⁻¹ (S₀.S.right (SymPlGH.Decision.Even.Open.facePerm S₀.S pl.e₁))))).val = _
    rw [hS, ← hLinv, ← hLinv, hR, hF, he₁]
    rfl
  rw [hwr, hw] at hTx₀
  have hcP : st.cname (S₀.bbRe₂ pl) = r.graph.sbCname (r.graph.sbP d) := by
    rw [hN _ hbRe₂]
    show r.graph.cornerNames.getD (e (S₀.S.right (SymPlGH.Decision.Even.Open.facePerm S₀.S pl.e₁))) 0 = _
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
  obtain ⟨Sx, hSx, hmx⟩ := sb_x_pre_merged hrun H v.tree hM.2 (sb_vert_legs_free hd hu he₁ hb hv hM.1.1) sh.rootX
  obtain ⟨hga, hgs⟩ := dead_pairs_graft hmx hTx₀ hSx hmk.1 hmk.2 (by rw [hleaves]; simp) (by rw [hleaves]; simp)
  have htr : a.tree =
      pl.Tx.substAt (r.graph.sbCname (r.graph.sbP d)) (sbXg Kt (S₀.bbJ pl) (S₀.bbI pl) pl.zpx pl.zLx) := by
    rw [VRec.pullTo_tree hpa]
    show pl.Tx.substAt (S₀.cname (S₀.bbRe₂ pl)) (S₀.bbXg pl Kt) = _
    rw [hcn, hcP]
    rfl
  have hst : r.slStubsH d = (r.sbTx₀ d).deadCross := by
    rw [Record.sl_stubsH_eq hrun sh]
    have hh : Record.slHubPre r d = r.slTx d := by unfold Record.slHubPre; rw [hside]; rfl
    rw [hh]
    unfold Record.slTx; rw [hc]; rfl
  obtain ⟨e₁, e₂⟩ := Record.sl_closePairs_pre hrun nm pl.zpx pl.zpy pl.zLx pl.zLy (Record.sb_pre_x hrun d)
  rw [htr, hst]
  exact ⟨by rw [e₁]; exact hga, by rw [e₂]; exact hgs⟩

/-- **The removed crossings of the hub are the dead strips of its record after the black leaf petal**, away from the
final digon: read on the program and under the naming after the move, their pairs of sides have, up to order, the
names and the atoms of the dead strips of the stripped record of the hub. -/
theorem SLCase.Valid.hub_dead {c y : D} {k : SLCase D} (h : SLCase.Valid Kt st c y k)
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r)
    {ds : List D} (hp : st.pieces = [.face ds]) (spot : LiftSpot st ds c) (hb : st.C.faceColour y = true)
    (move : LeafAt st.S st.OuterP (fun _ => False) y) (hcd : ¬ st.S.left.SameCycle c y)
    (ha : Applies r .shadedLeaf (e y).val) (hdeg : st.S.left (st.S.left (st.S.right y)) ≠ st.S.right y)
    (a : VRec k.Dart) (hpa : (SLCase.hubRec Kt k).pullTo (k.move₁.cut k.S₀.C).flag = some a) :
    (atomsOf (closePairs (r.slProgram (e y).val) (slNaming r (e y).val nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)
        (r.slStubsH (e y).val))).Perm (atomsOf a.tree.stripMarks.deadPairs) ∧
      (closeNames (r.slProgram (e y).val) (slNaming r (e y).val nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)
        (r.slStubsH (e y).val)).Perm (pairSides a.tree.stripMarks.deadPairs) := by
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
    exact sl_hub_y_dead hd hu hrun hp spot ha hdeg hside ((st.liftAt c).blNorm y false) pl _ rfl rfl rfl he1 hw hbr
      (dat.toBBBase.black_re₁ inv) fresh _ a hpa
  | lxo pl he fresh move₁ dat w L hWo =>
    have hv : ((st.liftAt c).blNorm y false).verts = (st.liftAt c).bbVX (blE (st.liftAt c).S y false) ::
        (st.liftAt c).bbVY (blE (st.liftAt c).S y false) :: (st.liftAt c).bbVRest₂ (blE (st.liftAt c).S y false) := rfl
    have hw := (List.cons.inj (List.cons.inj (hv.symm.trans dat.verts)).2).1
    have hm : (st.liftAt c).bbVY (blE (st.liftAt c).S y false) ∈ ((st.liftAt c).blNorm y false).verts := by
      rw [hv]; exact List.mem_cons_of_mem _ List.mem_cons_self
    have hbr := inv.root_black hm
    rw [hw] at hbr
    exact sl_hub_y_dead hd hu hrun hp spot ha hdeg hside ((st.liftAt c).blNorm y false) pl _ rfl rfl rfl he1 hw hbr
      (dat.toBBBase.black_re₁ inv) fresh _ a hpa
  | ly pl he fresh move₁ dat =>
    have hv : ((st.liftAt c).blNorm y true).verts = (st.liftAt c).bbVX (blE (st.liftAt c).S y true) ::
        (st.liftAt c).bbVY (blE (st.liftAt c).S y true) :: (st.liftAt c).bbVRest₂ (blE (st.liftAt c).S y true) := rfl
    have hw := (List.cons.inj (hv.symm.trans dat.verts)).1
    have hm : (st.liftAt c).bbVX (blE (st.liftAt c).S y true) ∈ ((st.liftAt c).blNorm y true).verts := by
      rw [hv]; exact List.mem_cons_self
    have hbr := inv.root_black hm
    rw [hw] at hbr
    exact sl_hub_x_dead hd hu hrun hp spot ha hdeg hside ((st.liftAt c).blNorm y true) pl _ rfl rfl rfl he1 hw hbr
      (dat.toBBBase.black_re₂ inv) fresh _ a hpa
  | lyo pl he fresh move₁ dat w L hWo =>
    have hv : ((st.liftAt c).blNorm y true).verts = (st.liftAt c).bbVX (blE (st.liftAt c).S y true) ::
        (st.liftAt c).bbVY (blE (st.liftAt c).S y true) :: (st.liftAt c).bbVRest₂ (blE (st.liftAt c).S y true) := rfl
    have hw := (List.cons.inj (hv.symm.trans dat.verts)).1
    have hm : (st.liftAt c).bbVX (blE (st.liftAt c).S y true) ∈ ((st.liftAt c).blNorm y true).verts := by
      rw [hv]; exact List.mem_cons_self
    have hbr := inv.root_black hm
    rw [hw] at hbr
    exact sl_hub_x_dead hd hu hrun hp spot ha hdeg hside ((st.liftAt c).blNorm y true) pl _ rfl rfl rfl he1 hw hbr
      (dat.toBBBase.black_re₂ inv) fresh _ a hpa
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

/-- The fringes of the stripped state after the black leaf petal are those of the state at the darts they come from. -/
theorem SLCase.Valid.strip_fringes {c y : D} {k : SLCase D} (h : SLCase.Valid Kt st c y k) (z : k.Dart) :
    (k.next Kt).strip.fringes z = st.fringes ((k.move₁.cut k.S₀.C).flag z) := by
  cases h <;> rfl

end Hub

variable {D : Type} [Fintype D] [DecidableEq D] {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}

/-- The dead strips of the first vertex tree have distinct names on their sides. -/
theorem pairSides_dead_nodup_hub {st : OState D} (hu : UInv Kt letters decs PM st) {v₁ : VRec D}
    {rest : List (VRec D)} (hv : st.verts = v₁ :: rest) : (pairSides v₁.tree.deadPairs).Nodup := by
  have hobj : st.objLegs.Nodup := hu.legs_obj.nodup_iff.mpr hu.legs_nodup
  unfold OState.objLegs at hobj
  rw [hv] at hobj
  simp only [List.flatMap_cons, List.append_assoc] at hobj
  have h₁ : v₁.tree.legs.Nodup := hobj.sublist (List.sublist_append_left _ _)
  have hp := CTree.legs_perm_clearDead v₁.tree
  exact (hp.nodup_iff.mp h₁).of_append_right

namespace SlAt

variable {K : RecordKit} {r : Record} {d : ℕ} {nm : Naming} {e : D ≃ Fin r.graph.count} {st : OState D}
  {ds : List D} {c y : D} {k : SLCase D}

/-- **The ghost strips of the shaded doubled leaf in a face** (proof of Lemma 14.23): the cleaning after the move sums,
in every face, over strip pairs whose sides are exactly the names of the closings of the removed crossings of the
hub, as read in the face; in a face that reads all of them, they have the names and the atoms of the pairs of sides
of the removed crossings of the hub. -/
theorem ghost_stubs (laws : KitLaws Kt letters decs) (hcp : ClosedPlane Kt letters decs PM)
    (h : SlAt Kt K letters decs PM r d nm e st ds c y k) (hf : r.graph.slFinal d = false) {L : List k.Dart}
    (hL₀ : L ∈ (k.next Kt).strip.whites.map (·.ds) ++ facePieces (k.next Kt).strip.pieces)
    (hL : L ∈ ((k.next Kt).strip.clean₃ Kt).whites.map (·.ds) ++ facePieces ((k.next Kt).strip.clean₃ Kt).pieces)
    {ps : List (List ℕ × List ℕ)} (hps : ∀ p ∈ ps, (k.next Kt).strip.HasStrip p) (hnd : (pairSides ps).Nodup)
    (hside : ∀ n ∈ pairSides ps, n ∈ itemLegs ((k.next Kt).strip.deco.reading L) ∧
      n ∉ ((k.next Kt).strip.clean₃ Kt).legs)
    (hrd : ((k.next Kt).strip.clean₃ Kt).deco.reading L =
      ((k.next Kt).strip.deco.reading L).filter (ghostKeep (pairSides ps))) :
    (∀ n, n ∈ pairSides ps ↔ n ∈ itemLegs ((k.next Kt).strip.deco.reading L) ∧
        n ∈ closeNames (r.slProgram d) (slNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) (r.slStubsH d)) ∧
      ((∀ n ∈ closeNames (r.slProgram d) (slNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) (r.slStubsH d),
          n ∈ itemLegs ((k.next Kt).strip.deco.reading L)) →
        (closeNames (r.slProgram d) (slNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) (r.slStubsH d)).Perm
          (pairSides ps) ∧
        (atomsOf (closePairs (r.slProgram d) (slNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)
          (r.slStubsH d))).Perm (atomsOf ps)) := by
  have hd0 := h.dart
  subst hd0
  set S := (k.next Kt).strip with hSdef
  set F := (k.move₁.cut k.S₀.C).flag with hFdef
  have hf' : r.graph.slFinal (e y).val = false := hf
  have hdeg := sl_deg_of_final h.den hf'
  have inv := SLCase.Valid.stateInv h.uinv h.pieces h.spot h.black h.move h.away h.valid
  obtain ⟨a, hnv, hpa, -, -⟩ := SLCase.Valid.next_verts h.valid inv hdeg
  obtain ⟨hU, ds', hP⟩ := SLCase.Valid.strip_uinv laws hcp h.uinv h.pieces h.spot h.black h.move h.away h.valid
    ⟨a.root⟩
  set sf : VRec k.Dart → VRec k.Dart := fun v => ⟨v.root, v.ds, CTree.stripMarks v.tree⟩ with hsf
  have hsv : S.verts = sf a :: (k.pl.restV.filterMap (VRec.pullTo F)).map sf := by
    show (k.next Kt).verts.map sf = _
    rw [hnv]; rfl
  -- no fringe holds a ghost
  have hfr : ∀ z ∈ S.blacks.flatten, ∀ f ∈ S.fringes z, f.2.hasGhost = false ∧ notGhostF f = true := by
    intro z _ f hf₀
    have hany : (st.fringes (F z)).any fringeHasGhost = false := by
      by_cases hb : F z ∈ st.blacks.flatten
      · exact h.clean.1.2 _ hb
      · have hw : st.C.faceColour (F z) = false := by
          cases hcol : st.C.faceColour (F z)
          · rfl
          · exact absurd ((mem_blacks_iff_m2d h.uinv _).mpr hcol) hb
        rw [fringes_nil_of_white h.den h.run hw]
        rfl
    have hf₁ : f ∈ st.fringes (F z) := by rw [← SLCase.Valid.strip_fringes h.valid z]; exact hf₀
    have h₂ := List.any_eq_false.mp hany f hf₁
    simp only [fringeHasGhost, Bool.or_eq_true, not_or, Bool.not_eq_true] at h₂
    exact ⟨h₂.2, by simp [notGhostF, h₂.1]⟩
  -- the other records have ghosts without legs
  have hrest : ∀ v ∈ (k.pl.restV.filterMap (VRec.pullTo F)).map sf, v.tree.LeglessGhosts := by
    intro v hv
    obtain ⟨u, hu', rfl⟩ := List.mem_map.mp hv
    obtain ⟨u₀, hu₀, hpull⟩ := List.mem_filterMap.mp hu'
    show (CTree.stripMarks u.tree).LeglessGhosts
    rw [VRec.pullTo_tree hpull]
    rw [SLCase.Valid.restV h.uinv h.valid] at hu₀
    obtain ⟨v₀, hv₀, rfl⟩ := List.mem_map.mp hu₀
    have hv₀' := (List.mem_filter.mp hv₀).1
    refine _root_.SymPlGH.Paper.Section14Record.CTree.legless_of_noGhostStrip ?_
    have n₁ : markOne ∉ v₀.tree.leaves := fun hm => uinv_leaf_ne_mark h.uinv hv₀' hm (Or.inl rfl) rfl
    have n₂ : markTwo ∉ v₀.tree.leaves := fun hm => uinv_leaf_ne_mark h.uinv hv₀' hm (Or.inr rfl) rfl
    split_ifs
    · have hbl : st.black (st.S.left c) = true := by
        have h₁ : st.black (st.S.left c) = !st.black c := by
          unfold OState.black; exact st.C.colour_at_next_vertex (st.S.left c)
        rw [h₁, h.spot.white]; rfl
      have hk := h.uinv.cname_mark (st.S.left c) hbl
      exact noGhostStrip_liftStrip st v₀ c n₁ n₂ hk.1 hk.2 (h.clean.2 v₀ hv₀')
    · show v₀.tree.stripMarks.NoGhostStrip
      rw [CTree.stripMarks_of_not n₁ n₂]; exact h.clean.2 v₀ hv₀'
  -- the legs that the cleaning removes
  have hrem : ∀ n ∈ itemLegs (S.deco.reading L), n ∉ (S.clean₃ Kt).legs ↔
      n ∈ pairSides (sf a).tree.deadPairs := by
    intro n hn
    rw [OState.clean₃_removed_all hU hP hfr (uinv_reading_mem_legs hU hL₀ hn), hsv, List.flatMap_cons,
      List.mem_append]
    have h0 : ∀ m, m ∉ ((k.pl.restV.filterMap (VRec.pullTo F)).map sf).flatMap
        fun v => pairSides v.tree.deadPairs := by
      intro m hm
      obtain ⟨v, hv, hmv⟩ := List.mem_flatMap.mp hm
      rw [CTree.pairSides_deadPairs_legless (hrest v hv)] at hmv
      exact List.not_mem_nil hmv
    exact ⟨fun h' => h'.resolve_right (h0 n), fun h' => .inl h'⟩
  obtain ⟨hatoms, hsides⟩ := SLCase.Valid.hub_dead h.valid h.den h.uinv h.run h.pieces h.spot h.black h.move
    h.away h.applies hdeg a hpa
  have hiff := pairSides_iff_removed hside hrd (fun n hn => uinv_reading_mem_legs (uinv_clean₃' hU hP) hL hn) hrem
  refine ⟨fun n => (hiff n).trans (and_congr_right fun _ => hsides.mem_iff.symm), fun hcl => ?_⟩
  have hiff' : ∀ n, n ∈ pairSides ps ↔ n ∈ closeNames (r.slProgram (e y).val)
      (slNaming r (e y).val nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) (r.slStubsH (e y).val) := fun n =>
    (hiff n).trans ⟨fun h' => hsides.mem_iff.mpr h'.2, fun h' => ⟨hcl n h', hsides.mem_iff.mp h'⟩⟩
  have hdn := pairSides_dead_nodup_hub hU hsv
  have hnc := hsides.nodup_iff.mpr hdn
  refine ⟨(List.perm_ext_iff_of_nodup hnc hnd).mpr fun n => (hiff' n).symm, ?_⟩
  have hqs : ∀ q ∈ (sf a).tree.deadPairs, S.HasStrip q := fun q hq =>
    Or.inl ⟨sf a, by rw [hsv]; exact List.mem_cons_self, CTree.mem_stripPairs_of_dead hq⟩
  exact hatoms.trans (atoms_of_sides hU hqs hps hdn hnd fun n => hsides.mem_iff.symm.trans (hiff' n).symm)

end SlAt

end SymPlGH.Paper.Section14Record
