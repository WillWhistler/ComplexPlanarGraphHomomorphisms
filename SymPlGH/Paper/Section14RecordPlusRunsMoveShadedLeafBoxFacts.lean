module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafBoxLeaf
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxCovered

/-!
# The closed tree of the leaf, in normal form, against the state (Lemma 14.22, proof of Lemma 14.23)

For a valid case of the shaded doubled leaf, the closed tree of the leaf in normal form, on the program of the normal
forms and under the naming after the move, has the properties that the box test and the cover of its box read
(`SLTreeOK`, `SLCase.Valid.leaf_ok`): it is in normal form or the empty equality tensor, lies below the program with
fitting readout leaves and distinct keys, its readout leaves read the strings of their nodes, and its tree of the
diagram has no leaves, is well formed and has the listed decoders of its side.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

/-- **A closed tree on a program, ready for its box**: in normal form or the empty equality tensor, below the program
with fitting readout leaves and distinct keys, its readout leaves reading the strings of their nodes, and its tree of
the diagram without leaves, well formed and with the listed decoders of the side `s`. -/
structure SLTreeOK (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ) (s : Bool) (t : RTree)
    (ws : WordProgram) (nm : Naming) : Prop where
  normal : t.VertexNormal
  below : t.NodesBelow ws.length
  fit : t.ReadoutsFit ws
  keys : t.keys.Nodup
  words : t.ReadoutWords (Kt.strand s) ws nm
  leaves : (t.toCTree ws nm).leaves = []
  wf : (t.toCTree ws nm).WF (Kt.strand s) letters
  decs : (t.toCTree ws nm).DecsIn (decs s)

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {D : Type} [Fintype D] [DecidableEq D]
  {st : OState D} {r : Record} {nm : Naming} {e : D ≃ Fin r.graph.count}

theorem RTree.vertexNormal_norm (t : RTree) (σ : WordProgram × ℕ) : (t.norm σ).1.VertexNormal := by
  rcases RTree.norm_normal' t σ with h | h
  · exact Or.inr h
  · exact Or.inl h

section Sides

/-- **The closed tree of the leaf on the shore `L`, in normal form, is ready for its box.** -/
theorem sl_leaf_ok_false (laws : KitLaws Kt letters decs)
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r)
    {ds : List D} (hp : st.pieces = [.face ds]) {c y : D} (spot : LiftSpot st ds c)
    (ha : Applies r .shadedLeaf (e y).val) (hside : r.graph.slSide (e y).val = false)
    (S₀ : OState D) (pl : BBPlan D) (e₀ : D) (hS : S₀.S = st.S) (hfr : S₀.fringes = st.fringes)
    (hbl : S₀.black = st.black) (he₁ : (e pl.e₁).val = r.graph.sbE₁ (e y).val)
    (hsh : st.C.shore pl.e₁ = false)
    (hw : (st.liftAt c).bbVX e₀ = ⟨S₀.bbRe₂ pl, [pl.e₁], pl.Tx⟩) (inv : StateInv Kt letters decs PM S₀)
    (hmem : (⟨S₀.bbRe₂ pl, [pl.e₁], pl.Tx⟩ : VRec D) ∈ S₀.verts) (bl : BLBase S₀ pl false)
    (hmk : ¬ S₀.markedP (S₀.blU pl false)) (fresh : BBFresh Kt S₀ pl) :
    SLTreeOK Kt letters decs false (r.slLeafTree (e y).val) (r.slProgram (e y).val)
      (slNaming r (e y).val nm pl.zpx pl.zpy pl.zLx pl.zLy) := by
  set d := (e y).val with hdd
  set nm' := slNaming r d nm pl.zpx pl.zpy pl.zLx pl.zLy with hnm'
  have sh := slShape_of_denotes hd hu hrun ha
  have hc : r.graph.slClosedX d = true := by unfold DartCode.slClosedX; rw [hside]; rfl
  have hlt : r.slLeafTree d = ((r.slTx d).norm ((r.sbParts d).sLL.2, 2 * r.sbKeyBound + 1 +
      (r.sbParts d).sL.1.length)).1 := by
    unfold Record.slLeafTree; rw [hside]; rfl
  have hlt' : r.slLeafTree d = (r.slParts d).nx.1 := by unfold Record.slLeafTree; rw [hside]; rfl
  have hpre := Record.sl_pre_x hrun d
  have hBσ := (Record.sb_sLL_spec hrun d).2.1
  have hy := Record.sl_norm_y hrun d Kt false
  obtain ⟨m, hm⟩ := hy.grow
  have hws : r.slProgram d = ((r.slTx d).norm ((r.sbParts d).sLL.2, 2 * r.sbKeyBound + 1 +
      (r.sbParts d).sL.1.length)).2.1.1 ++ m := by
    unfold Record.slProgram; rw [hm]; rfl
  have hnm : ∀ κ < ((r.slTx d).norm ((r.sbParts d).sLL.2, 2 * r.sbKeyBound + 1 +
      (r.sbParts d).sL.1.length)).2.1.2, nm' κ = normNaming ((r.slTx d).norm ((r.sbParts d).sLL.2,
        2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length)).2.2 (sbNaming₀ r d nm pl.zpx pl.zpy pl.zLx pl.zLy) κ := by
    intro κ hκ
    rw [hnm']
    unfold slNaming SBParts.steps
    rw [normNaming_append]
    exact hy.naming _ κ (Or.inl hκ)
  -- readout leaves
  obtain ⟨hro, -⟩ := sl_end_readoutOk hd hu hrun ha he₁ hsh
  have hrw : (r.slLeafTree d).ReadoutWords (Kt.strand false) (r.slProgram d) nm' := by
    rw [hlt']
    exact RTree.readoutWords_of_ok nm' _ (Record.sl_readoutOk_x hrun d (Kt.strand false) hro)
  -- the tree after its normal form
  obtain ⟨A, Sx, hA, hS', hAs, hSs, hmA⟩ := sl_leaf_x hd hu hrun hp spot ha hside S₀ pl e₀ hS hfr he₁ hw
    (by rw [← hbl]; exact inv.root_black hmem) (bl_cyc inv bl) fresh
  obtain ⟨hok, hb', hk', hf', -⟩ := RTree.norm_spec Kt false (r.slTx d) ((r.sbParts d).sLL.2, 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length) hBσ hpre.1 hpre.2.1 hpre.2.2
  have hmN := RTree.norm_merged Kt (r.slTx d) ((r.sbParts d).sLL.2, 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length) hBσ hpre.1 hpre.2.1 hpre.2.2 _ _ hmA ⟨hAs, hSs, trivial⟩
  have e₁ : (r.slLeafTree d).toCTree (r.slProgram d) nm' =
      ((r.slTx d).norm ((r.sbParts d).sLL.2, 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length)).1.toCTree
        ((r.slTx d).norm ((r.sbParts d).sLL.2, 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length)).2.1.1
        (normNaming ((r.slTx d).norm ((r.sbParts d).sLL.2, 2 * r.sbKeyBound + 1 +
          (r.sbParts d).sL.1.length)).2.2 (sbNaming₀ r d nm pl.zpx pl.zpy pl.zLx pl.zLy)) := by
    rw [hlt, hws]
    exact RTree.toCTree_append _ m hok.backward _ nm' _ hb' fun κ hκ _ _ => by rw [hnm κ (hk' κ hκ)]
  obtain ⟨hTw, -, hTd⟩ := bl.ok_u inv
  obtain ⟨hGw, hGd, -⟩ := bl.okG inv laws fresh
  obtain ⟨hl, hwf, hdc, -⟩ := merged_closed_ok (K := Kt.strand false) (letters := letters) (ds := decs false)
    hmN hA hS' (bl.leavesU inv hmk) (BLBase.leaves_g (Kt := Kt) (pl := pl) (s := false) inv) hTw hGw hTd hGd (bl_closed_legs_nodup inv bl fresh)
  rw [← e₁] at hl hwf hdc
  refine ⟨?_, ?_, ?_, ?_, hrw, hl, hwf, hdc⟩
  · rw [hlt]; exact RTree.vertexNormal_norm _ _
  · rw [hlt, hws]; exact RTree.nodesBelow_le (by simp) _ hb'
  · rw [hlt, hws]; exact RTree.readoutsFit_of_append _ _ hok.backward _ hb' hf'
  · rw [hlt]; exact (RTree.norm_keys _ _ (Record.sl_tx_nodup hrun sh hc) hpre.2.1).1

/-- **The closed tree of the leaf on the shore `R`, in normal form, is ready for its box.** -/
theorem sl_leaf_ok_true (laws : KitLaws Kt letters decs)
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r)
    {ds : List D} (hp : st.pieces = [.face ds]) {c y : D} (spot : LiftSpot st ds c)
    (ha : Applies r .shadedLeaf (e y).val) (hside : r.graph.slSide (e y).val = true)
    (S₀ : OState D) (pl : BBPlan D) (e₀ : D) (hS : S₀.S = st.S) (hfr : S₀.fringes = st.fringes)
    (hbl : S₀.black = st.black) (he₁ : (e pl.e₁).val = r.graph.sbE₁ (e y).val)
    (hsh : st.C.shore pl.e₁ = false)
    (hw : (st.liftAt c).bbVY e₀ = ⟨S₀.bbRe₁ pl, [S₀.bbE₂ pl], pl.Ty⟩) (inv : StateInv Kt letters decs PM S₀)
    (hmem : (⟨S₀.bbRe₁ pl, [S₀.bbE₂ pl], pl.Ty⟩ : VRec D) ∈ S₀.verts) (bl : BLBase S₀ pl true)
    (hmk : ¬ S₀.markedP (S₀.blU pl true)) (fresh : BBFresh Kt S₀ pl) :
    SLTreeOK Kt letters decs true (r.slLeafTree (e y).val) (r.slProgram (e y).val)
      (slNaming r (e y).val nm pl.zpx pl.zpy pl.zLx pl.zLy) := by
  set d := (e y).val with hdd
  set nm' := slNaming r d nm pl.zpx pl.zpy pl.zLx pl.zLy with hnm'
  have sh := slShape_of_denotes hd hu hrun ha
  have hc : r.graph.slClosedY d = true := by unfold DartCode.slClosedY; rw [hside]; rfl
  have hlt : r.slLeafTree d = ((r.slTy d).norm (r.slParts d).nx.2.1).1 := by
    unfold Record.slLeafTree; rw [hside]; rfl
  have hlt' : r.slLeafTree d = (r.slParts d).ny.1 := by unfold Record.slLeafTree; rw [hside]; rfl
  have hpre := Record.sl_pre_y hrun d
  have hBσ := (Record.sl_norm_x hrun d Kt false).backward
  have hws : r.slProgram d = ((r.slTy d).norm (r.slParts d).nx.2.1).2.1.1 := rfl
  -- readout leaves
  obtain ⟨-, hro⟩ := sl_end_readoutOk hd hu hrun ha he₁ hsh
  have hrw : (r.slLeafTree d).ReadoutWords (Kt.strand true) (r.slProgram d) nm' := by
    rw [hlt']
    exact RTree.readoutWords_of_ok nm' _ (Record.sl_readoutOk_y hrun d (Kt.strand true) hro)
  -- the tree after its normal form
  obtain ⟨A, Sy, hA, hS', hAs, hSs, hmA⟩ := sl_leaf_y hd hu hrun hp spot ha hside S₀ pl e₀ hS hfr he₁ hw
    (by rw [← hbl]; exact inv.root_black hmem) (bl_cyc inv bl) fresh
  obtain ⟨hok, hb', -, hf', -⟩ := RTree.norm_spec Kt true (r.slTy d) (r.slParts d).nx.2.1 hBσ hpre.1 hpre.2.1
    hpre.2.2
  have hmN := RTree.norm_merged Kt (r.slTy d) (r.slParts d).nx.2.1 hBσ hpre.1 hpre.2.1 hpre.2.2 _ _ hmA
    ⟨hAs, hSs, trivial⟩
  have e₁ : (r.slLeafTree d).toCTree (r.slProgram d) nm' =
      ((r.slTy d).norm (r.slParts d).nx.2.1).1.toCTree ((r.slTy d).norm (r.slParts d).nx.2.1).2.1.1
        (normNaming ((r.slTy d).norm (r.slParts d).nx.2.1).2.2
          (normNaming (r.slParts d).nx.2.2 (sbNaming₀ r d nm pl.zpx pl.zpy pl.zLx pl.zLy))) := by
    rw [hlt, hnm']
    unfold slNaming SBParts.steps Record.slProgram
    rw [normNaming_append]
    rfl
  obtain ⟨hTw, -, hTd⟩ := bl.ok_u inv
  obtain ⟨hGw, hGd, -⟩ := bl.okG inv laws fresh
  obtain ⟨hl, hwf, hdc, -⟩ := merged_closed_ok (K := Kt.strand true) (letters := letters) (ds := decs true)
    hmN hA hS' (bl.leavesU inv hmk) (BLBase.leaves_g (Kt := Kt) (pl := pl) (s := true) inv) hTw hGw hTd hGd
    (bl_closed_legs_nodup inv bl fresh)
  rw [← e₁] at hl hwf hdc
  refine ⟨?_, ?_, ?_, ?_, hrw, hl, hwf, hdc⟩
  · rw [hlt]; exact RTree.vertexNormal_norm _ _
  · rw [hlt, hws]; exact hb'
  · rw [hlt, hws]; exact hf'
  · rw [hlt]; exact (RTree.norm_keys _ _ (Record.sl_ty_nodup hrun sh hc) hpre.2.1).1

end Sides

/-- **The closed tree of the leaf, in normal form, is ready for its box** (Lemma 14.22, proof of Lemma 14.23): for a
valid case of the shaded doubled leaf, on the program of the normal forms and under the naming after the move. -/
theorem SLCase.Valid.leaf_ok {c y : D} {k : SLCase D} (h : SLCase.Valid Kt st c y k)
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r)
    {ds : List D} (hp : st.pieces = [.face ds]) (spot : LiftSpot st ds c) (hb : st.C.faceColour y = true)
    (move : LeafAt st.S st.OuterP (fun _ => False) y) (hcd : ¬ st.S.left.SameCycle c y)
    (ha : Applies r .shadedLeaf (e y).val) (laws : KitLaws Kt letters decs) :
    SLTreeOK Kt letters decs (r.graph.slSide (e y).val) (r.slLeafTree (e y).val) (r.slProgram (e y).val)
      (slNaming r (e y).val nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) := by
  have inv := SLCase.Valid.stateInv hu hp spot hb move hcd h
  have hsh := SLCase.Valid.shoreX h
  obtain ⟨he1, -⟩ := SLCase.Valid.e₁_enum h hd hu ha
  obtain ⟨-, hside⟩ := SLCase.Valid.hub_root h hd hu ha
  rw [hside]
  cases h with
  | lx pl he fresh move₁ dat =>
    have hv' : ((st.liftAt c).blNorm y false).verts = (st.liftAt c).bbVX (blE (st.liftAt c).S y false) ::
        (st.liftAt c).bbVY (blE (st.liftAt c).S y false) :: (st.liftAt c).bbVRest₂ (blE (st.liftAt c).S y false) := rfl
    have hw := (List.cons.inj (hv'.symm.trans dat.verts)).1
    exact sl_leaf_ok_false laws hd hu hrun hp spot ha hside ((st.liftAt c).blNorm y false) pl _ rfl rfl rfl he1 hsh hw
      inv (by rw [dat.verts]; exact List.mem_cons_self) dat.toBDCore.toBL move₁.2.1 fresh
  | lxo pl he fresh move₁ dat w L hWo =>
    have hv' : ((st.liftAt c).blNorm y false).verts = (st.liftAt c).bbVX (blE (st.liftAt c).S y false) ::
        (st.liftAt c).bbVY (blE (st.liftAt c).S y false) :: (st.liftAt c).bbVRest₂ (blE (st.liftAt c).S y false) := rfl
    have hw := (List.cons.inj (hv'.symm.trans dat.verts)).1
    exact sl_leaf_ok_false laws hd hu hrun hp spot ha hside ((st.liftAt c).blNorm y false) pl _ rfl rfl rfl he1 hsh hw
      inv (by rw [dat.verts]; exact List.mem_cons_self) dat.toBL move₁.2.1 fresh
  | ly pl he fresh move₁ dat =>
    have hv' : ((st.liftAt c).blNorm y true).verts = (st.liftAt c).bbVX (blE (st.liftAt c).S y true) ::
        (st.liftAt c).bbVY (blE (st.liftAt c).S y true) :: (st.liftAt c).bbVRest₂ (blE (st.liftAt c).S y true) := rfl
    have hw := (List.cons.inj (List.cons.inj (hv'.symm.trans dat.verts)).2).1
    exact sl_leaf_ok_true laws hd hu hrun hp spot ha hside ((st.liftAt c).blNorm y true) pl _ rfl rfl rfl he1 hsh hw
      inv (by rw [dat.verts]; exact List.mem_cons_of_mem _ List.mem_cons_self) dat.toLYCore.toBL move₁.2.1 fresh
  | lyo pl he fresh move₁ dat w L hWo =>
    have hv' : ((st.liftAt c).blNorm y true).verts = (st.liftAt c).bbVX (blE (st.liftAt c).S y true) ::
        (st.liftAt c).bbVY (blE (st.liftAt c).S y true) :: (st.liftAt c).bbVRest₂ (blE (st.liftAt c).S y true) := rfl
    have hw := (List.cons.inj (List.cons.inj (hv'.symm.trans dat.verts)).2).1
    exact sl_leaf_ok_true laws hd hu hrun hp spot ha hside ((st.liftAt c).blNorm y true) pl _ rfl rfl rfl he1 hsh hw
      inv (by rw [dat.verts]; exact List.mem_cons_of_mem _ List.mem_cons_self) dat.toBL move₁.2.1 fresh
  | lyd pl he fresh move₁ dat =>
    have hv' : ((st.liftAt c).blNorm y true).verts = (st.liftAt c).bbVX (blE (st.liftAt c).S y true) ::
        (st.liftAt c).bbVY (blE (st.liftAt c).S y true) :: (st.liftAt c).bbVRest₂ (blE (st.liftAt c).S y true) := rfl
    have hw := (List.cons.inj (List.cons.inj (hv'.symm.trans dat.verts)).2).1
    exact sl_leaf_ok_true laws hd hu hrun hp spot ha hside ((st.liftAt c).blNorm y true) pl _ rfl rfl rfl he1 hsh hw
      inv (by rw [dat.verts]; exact List.mem_cons_of_mem _ List.mem_cons_self) dat.toBL move₁.2.1 fresh

/-! ## From a record of the run -/

section Run

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {Dd : FramedProductData P R}

/-- **At a record of the run, the closed tree of the leaf, in normal form, is ready for its box** (Lemma 14.22, proof
of Lemma 14.23), under some naming, outside the final digon or with the tip on the shore `R`. -/
theorem sl_leaf_ok_of_holds (laws : KitLaws Kt letters decs) {x : Input Dd} {r : Record} {d : ℕ}
    (hH : Holds Dd K Kt letters decs PM x r) (ha : Applies r .shadedLeaf d)
    (hcase : r.graph.slFinal d = false ∨ r.graph.slSide d = true) :
    ∃ nm' : Naming, SLTreeOK Kt letters decs (r.graph.slSide d) (r.slLeafTree d) (r.slProgram d) nm' := by
  obtain ⟨hrun, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, -, -, -, -⟩ := hH
  obtain ⟨e, hde⟩ := hden.exists_e
  obtain ⟨y, hmove, hb, hy⟩ := leafAt_of_applies hde ha
  subst hy
  obtain ⟨ds, hp⟩ : ∃ ds, st.pieces = [.face ds] :=
    hu.pieces_face.resolve_right fun ⟨_, hE⟩ => IsEmpty.false y
  have hd' := hde
  obtain ⟨-, ⟨hL, hR, -⟩, -⟩ := hd'
  have hhub : st.C.shore y = true ∨ st.S.left (st.S.left (st.S.right y)) ≠ st.S.right y := by
    have hside : r.graph.slSide (e y).val = st.C.shore y := by
      have := (slShape_of_denotes hde hu hrun ha)
      unfold DartCode.slSide
      obtain ⟨-, ⟨-, -, hS, -⟩, -⟩ := hde
      rw [hS]
    rcases hcase with hf | hs
    · refine .inr fun h => ?_
      have h' : r.graph.L (r.graph.L (r.graph.R (e y).val)) = r.graph.R (e y).val := by
        have := congrArg (fun z => (e z).val) h
        simp only [hL, hR] at this
        exact this
      unfold DartCode.slFinal at hf
      simp [h'] at hf
    · exact .inl (by rw [← hside]; exact hs)
  obtain ⟨c, spot, hcy⟩ := exists_spot_leaf hu hp hmove hhub
  obtain ⟨k, hk⟩ := SLCase.exists_valid hu hp spot hb hmove hcy
  exact ⟨_, SLCase.Valid.leaf_ok hk hde hu hrun hp spot hb hmove hcy ha laws⟩

end Run

end SymPlGH.Paper.Section14Record
