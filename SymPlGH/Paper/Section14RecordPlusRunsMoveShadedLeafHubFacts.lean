module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxFacts

/-!
# The closed tree of the hub in the final digon, in normal form, against the state (Lemma 14.22, proof of Lemma 14.23)

In the final digon, with the tip of the doubled leaf on the shore `R`, the valid case of the state is the one whose
two ends have degree two (`SLCase.Valid.lyd_of_final`: a record of `x` with four darts or more is no cycle of two).
The tree of `x` there reads only the marks; with them made trivial and the graft at `x` it has the structure of the
closed tree of the hub before its normal form (`sl_closed_x_merged`), and the closed tree of the hub in normal form
is ready for its box (`sl_hub_ok_of_holds`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

/-! ## Cycles of two -/

/-- **A cycle list on which the permutation has order two at an entry has at most two entries.** -/
theorem isCycleList_length_le_two {D : Type} {p : Equiv.Perm D} {l : List D} (h : IsCycleList p l) {a : D}
    (ha : a ∈ l) (h2 : p (p a) = a) : l.length ≤ 2 := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  have e := h.getElem_add i hi 2
  rw [pow_two, Equiv.Perm.mul_apply, h2] at e
  have hn := h.length_pos
  have := (List.Nodup.getElem_inj_iff h.nodup).mp e
  by_contra hlt
  push_neg at hlt
  rcases Nat.lt_or_ge (i + 2) l.length with h' | h'
  · rw [Nat.mod_eq_of_lt h'] at this; omega
  · have h3 : (i + 2) % l.length = i + 2 - l.length := by
      rw [Nat.mod_eq_sub_mod h', Nat.mod_eq_of_lt (by omega)]
    rw [h3] at this; omega

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {D : Type} [Fintype D] [DecidableEq D]

/-- **A black leaf petal whose hub has four darts or more has no hub of degree two** at `e₁`. -/
theorem LYCore.not_two {S₀ : OState D} (inv : StateInv Kt letters decs PM S₀) {pl : BBPlan D}
    (dat : LYCore S₀ pl) (h2 : S₀.S.left (S₀.S.left pl.e₁) = pl.e₁) : False := by
  have hc := inv.records.vertCycle _ (List.mem_map.mpr ⟨_, dat.verts ▸ List.mem_cons_self, rfl⟩)
  have h2' : S₀.S.left⁻¹ (S₀.S.left⁻¹ pl.e₁) = pl.e₁ := by
    conv_lhs => rw [← h2]
    simp
  have := isCycleList_length_le_two hc (a := pl.e₁) (by simp) h2'
  simp at this

/-! ## Trees whose leaves are marks -/

theorem CTree.stripMarks_leaves_nil {T : CTree} (h : ∀ k ∈ T.leaves, k = markOne ∨ k = markTwo) :
    T.stripMarks.leaves = [] := by
  unfold CTree.stripMarks
  refine List.eq_nil_iff_forall_not_mem.mpr fun k hk => ?_
  rw [CTree.leaves_substAt] at hk
  obtain ⟨j, hj, hk⟩ := List.mem_flatMap.mp hk
  split at hk
  · simp [CTree.leaves, CForest.leaves] at hk
  · next hj2 =>
    rw [List.mem_singleton] at hk
    subst hk
    rw [CTree.leaves_substAt] at hj
    obtain ⟨i, hi, hj⟩ := List.mem_flatMap.mp hj
    split at hj
    · simp [CTree.leaves, CForest.leaves] at hj
    · next hi1 =>
      rw [List.mem_singleton] at hj
      subst hj
      rcases h _ hi with e | e
      · exact hi1 e
      · exact hj2 e

theorem CTree.stripMarks_WF {Ks : StrandKit} {letters : List ℕ} {T : CTree} (h : T.WF Ks letters) :
    T.stripMarks.WF Ks letters :=
  CTree.WF_substAt markTwo (s := .copy .nil) trivial _ (CTree.WF_substAt markOne (s := .copy .nil) trivial _ h)

theorem CTree.stripMarks_DecsIn {ds : List ℕ} {T : CTree} (h : T.DecsIn ds) : T.stripMarks.DecsIn ds :=
  CTree.DecsIn_substAt ds markTwo (s := .copy .nil) trivial _ (CTree.DecsIn_substAt ds markOne (s := .copy .nil)
    trivial _ h)

/-- **The tree after a normal form with the structure of a closed tree with its dead strips removed and cleaned** has
no leaves, is well formed with the listed decoders, when the two trees are such trees. -/
theorem merged_closed_ok' {Ks : StrandKit} {letters ds : List ℕ} {x A S T G : CTree}
    (h : CTree.Merged x (CTree.clearDead (.copy (.cons A (.cons S .nil)))).clean)
    (hA : A.clean = T.clean) (hS : S.clean = G.clean) (hTl : T.leaves = []) (hGl : G.leaves = [])
    (hTw : T.WF Ks letters) (hGw : G.WF Ks letters) (hTd : T.DecsIn ds) (hGd : G.DecsIn ds) :
    x.leaves = [] ∧ x.WF Ks letters ∧ x.DecsIn ds := by
  have hc : (CTree.clearDead (.copy (.cons A (.cons S .nil)))).clean =
      (CTree.clearDead (.copy (.cons T (.cons G .nil)))).clean :=
    CTree.clean_clearDead_congr (clean_copy_two_congr hA hS)
  rw [hc] at h
  set Y := CTree.clearDead (.copy (.cons T (.cons G .nil))) with hY
  have hYl : Y.leaves = [] :=
    CTree.leaves_clearDead_nil _ (by simp [CTree.leaves, CForest.leaves, hTl, hGl])
  have hYw : Y.WF Ks letters := CTree.wf_clearDead _ ⟨hTw, hGw, trivial⟩
  have hYd : Y.DecsIn ds := CTree.decsIn_clearDead _ ⟨hTd, hGd, trivial⟩
  refine ⟨?_, h.wf (CTree.WF_clean Ks letters Y hYw), h.decsIn (CTree.DecsIn_clean ds Y hYd)⟩
  rw [h.leaves_eq, CTree.leaves_clean, hYl]

variable {st : OState D} {r : Record} {nm : Naming} {e : D ≃ Fin r.graph.count}

/-! ## The closed tree at `x` -/

/-- **The closed tree at `x` read on the state**, when it is closed: for the normalized lifted state `S₀` and the
plan `pl` of the black bigon whose record of `x` has degree two. -/
theorem sl_closed_x_merged (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r)
    {ds : List D} (hp : st.pieces = [.face ds]) {c y : D} (spot : LiftSpot st ds c)
    (ha : Applies r .shadedLeaf (e y).val) (hc : r.graph.slClosedX (e y).val = true)
    (S₀ : OState D) (pl : BBPlan D) (e₀ : D) (hS : S₀.S = st.S) (hfr : S₀.fringes = st.fringes)
    (he₁ : (e pl.e₁).val = r.graph.sbE₁ (e y).val)
    (hw : (st.liftAt c).bbVX e₀ = ⟨S₀.bbRe₂ pl, [pl.e₁], pl.Tx⟩)
    (hbR : st.black (S₀.bbRe₂ pl) = true) (hcyc : S₀.S.left (S₀.S.left (S₀.bbRe₂ pl)) = S₀.bbRe₂ pl)
    (fresh : BBFresh Kt S₀ pl) :
    ∃ A Sx : CTree, A.clean = pl.Tx.stripMarks.clean ∧ Sx.clean = (S₀.bbXg pl Kt).clean ∧
      CTree.StripsFull A ∧ CTree.StripsFull Sx ∧
      CTree.Merged ((r.slTx (e y).val).toCTree (r.sbParts (e y).val).sLL.2
        (sbNaming₀ r (e y).val nm pl.zpx pl.zpy pl.zLx pl.zLy)) (.copy (.cons A (.cons Sx .nil))) := by
  set d := (e y).val with hdd
  obtain ⟨hb, hne⟩ := sl_e₁_facts hd hu ha he₁
  have sh := slShape_of_denotes hd hu hrun ha
  have hd' := hd
  obtain ⟨-, ⟨hL, hR, -, -, -, -⟩, -⟩ := hd'
  have hF : ∀ z, (e (Decision.Even.Open.facePerm st.S z)).val = r.graph.F (e z) := sb_enum_face hL hR
  have hLinv : ∀ z, r.graph.sbLinv (e z).val = (e (st.S.left⁻¹ z)).val := fun z => by
    show r.graph.Lpre (e z) = _
    rw [Lpre_enum r.graph e hL hR]
  have H : SBGraftIn Kt r d nm pl.zpx pl.zpy pl.zLx pl.zLy (S₀.bbJ pl) (S₀.bbI pl) := by
    have e₁ : S₀.bbJ pl = st.fringes (Decision.Even.Open.facePerm st.S pl.e₁) := by
      show S₀.fringes (Decision.Even.Open.facePerm S₀.S pl.e₁) = _; rw [hfr, hS]
    have e₂ : S₀.bbI pl = st.fringes pl.e₁ := by show S₀.fringes pl.e₁ = _; rw [hfr]
    rw [e₁, e₂]
    have l₁ := fresh.len_px; have l₂ := fresh.len_py; have l₃ := fresh.len_Lx; have l₄ := fresh.len_Ly
    rw [e₂] at l₁ l₂
    rw [e₁, e₂] at l₃ l₄
    exact sbGraftIn_of_denotes hd hu hrun he₁ hb hne sh.hangFree sh.hangNormal l₁ l₂ l₃ l₄
  have hwm : (st.liftAt c).bbVX e₀ ∈ ((st.liftAt c).bbRerooted e₀).verts :=
    bbVX_mem _ e₀ (by rw [hw]; simp)
  have hz : pl.e₁ ∈ ((st.liftAt c).bbVX e₀).root :: ((st.liftAt c).bbVX e₀).ds := by rw [hw]; simp
  have hbw : st.black ((st.liftAt c).bbVX e₀).root = true := by rw [hw]; exact hbR
  obtain ⟨-, v, hv, -, hroot, hM, hTx₀⟩ := sb_end_data hd hu hp spot hwm hz hbw
  rw [he₁] at hroot hM hTx₀
  have hcyc' : S₀.S.left⁻¹ (S₀.S.left⁻¹ (S₀.bbRe₂ pl)) = S₀.bbRe₂ pl := by
    conv_lhs => rw [← hcyc]
    simp
  have hwr : (e ((st.liftAt c).bbVX e₀).root).val = r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d)) := by
    rw [hw]
    show (e (S₀.bbRe₂ pl)).val = _
    rw [← hcyc']
    show (e (S₀.S.left⁻¹ (S₀.S.left⁻¹ (S₀.S.right (Decision.Even.Open.facePerm S₀.S pl.e₁))))).val = _
    rw [hS, ← hLinv, ← hLinv, hR, hF, he₁]
    rfl
  rw [hwr, hw] at hTx₀
  obtain ⟨Sx, hSc, hSs, hm⟩ := sl_x_closed_merged hrun hc H v.tree hM.2
    (sb_vert_legs_free hd hu he₁ hb hv hM.1.1) sh.rootX
  exact ⟨_, Sx, hTx₀.symm, hSc, stripsFull_sbAx _ _ _ _, hSs, hm⟩


/-- **The closed tree of the hub in the final digon, in normal form, is ready for its box**, with the tip on the shore
`R`, for the case of the state whose two ends have degree two. -/
theorem sl_hub_ok_lyd (laws : KitLaws Kt letters decs)
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r)
    {ds : List D} (hp : st.pieces = [.face ds]) {c y : D} (spot : LiftSpot st ds c)
    (ha : Applies r .shadedLeaf (e y).val) (hside : r.graph.slSide (e y).val = true)
    (hfin : r.graph.slFinal (e y).val = true)
    (S₀ : OState D) (pl : BBPlan D) (e₀ : D) (hS : S₀.S = st.S) (hfr : S₀.fringes = st.fringes)
    (hbl : S₀.black = st.black) (he₁ : (e pl.e₁).val = r.graph.sbE₁ (e y).val)
    (hsh : st.C.shore pl.e₁ = false)
    (hw : (st.liftAt c).bbVX e₀ = ⟨S₀.bbRe₂ pl, [pl.e₁], pl.Tx⟩) (inv : StateInv Kt letters decs PM S₀)
    (dat : LYDCore S₀ pl) (fresh : BBFresh Kt S₀ pl) :
    SLTreeOK Kt letters decs false (r.slHubTree (e y).val) (r.slProgram (e y).val)
      (slNaming r (e y).val nm pl.zpx pl.zpy pl.zLx pl.zLy) := by
  set d := (e y).val with hdd
  set nm' := slNaming r d nm pl.zpx pl.zpy pl.zLx pl.zLy with hnm'
  have sh := slShape_of_denotes hd hu hrun ha
  have hc : r.graph.slClosedX d = true := by unfold DartCode.slClosedX; rw [hfin]; simp
  have hlt : r.slHubTree d = ((r.slTx d).norm ((r.sbParts d).sLL.2, 2 * r.sbKeyBound + 1 +
      (r.sbParts d).sL.1.length)).1 := by
    unfold Record.slHubTree; rw [hside]; rfl
  have hlt' : r.slHubTree d = (r.slParts d).nx.1 := by unfold Record.slHubTree; rw [hside]; rfl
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
  have hrw : (r.slHubTree d).ReadoutWords (Kt.strand false) (r.slProgram d) nm' := by
    rw [hlt']
    exact RTree.readoutWords_of_ok nm' _ (Record.sl_readoutOk_x hrun d (Kt.strand false) hro)
  -- the record of `x`, of degree two
  have hcx := dat.cycX inv
  have hl₀ : S₀.S.left⁻¹ (S₀.bbRe₂ pl) = pl.e₁ := by simpa using hcx.2.2 0 (by simp)
  have hl₁ : S₀.S.left⁻¹ pl.e₁ = S₀.bbRe₂ pl := by simpa using hcx.2.2 1 (by simp)
  have hcyc : S₀.S.left (S₀.S.left (S₀.bbRe₂ pl)) = S₀.bbRe₂ pl := by
    have a : S₀.S.left pl.e₁ = S₀.bbRe₂ pl := by rw [← hl₀]; simp
    have b : S₀.S.left (S₀.bbRe₂ pl) = pl.e₁ := by rw [← hl₁]; simp
    rw [b, a]
  -- the tree after its normal form
  obtain ⟨A, Sx, hA, hS', hAs, hSs, hmA⟩ := sl_closed_x_merged hd hu hrun hp spot ha hc S₀ pl e₀ hS hfr he₁ hw
    (by rw [← hbl]; exact inv.root_black dat.memX) hcyc fresh
  obtain ⟨hok, hb', hk', hf', -⟩ := RTree.norm_spec Kt false (r.slTx d) ((r.sbParts d).sLL.2, 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length) hBσ hpre.1 hpre.2.1 hpre.2.2
  have hmN := RTree.norm_merged Kt (r.slTx d) ((r.sbParts d).sLL.2, 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length) hBσ hpre.1 hpre.2.1 hpre.2.2 _ _ hmA ⟨hAs, hSs, trivial⟩
  have e₁ : (r.slHubTree d).toCTree (r.slProgram d) nm' =
      ((r.slTx d).norm ((r.sbParts d).sLL.2, 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length)).1.toCTree
        ((r.slTx d).norm ((r.sbParts d).sLL.2, 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length)).2.1.1
        (normNaming ((r.slTx d).norm ((r.sbParts d).sLL.2, 2 * r.sbKeyBound + 1 +
          (r.sbParts d).sL.1.length)).2.2 (sbNaming₀ r d nm pl.zpx pl.zpy pl.zLx pl.zLy)) := by
    rw [hlt, hws]
    exact RTree.toCTree_append _ m hok.backward _ nm' _ hb' fun κ hκ _ _ => by rw [hnm κ (hk' κ hκ)]
  -- the tree of `x`, its marks made trivial, and the graft at `x`
  have hTok := inv.tree_ok _ dat.memX
  rw [show S₀.C.shore (S₀.bbRe₂ pl) = false from dat.toBBBase.shore_re₂ inv] at hTok
  have hTl : pl.Tx.stripMarks.leaves = [] := CTree.stripMarks_leaves_nil fun k hk => by
    have hl : pl.Tx.leaves = itemRights (S₀.seg pl.e₁) := by
      rw [CTree.leaves_eq_items, dat.itemsX inv]; rfl
    rw [hl] at hk
    exact dat.rights_x_marks inv (mem_itemRights.mp hk)
  obtain ⟨hGw, hGd, -⟩ := fresh.xg_ok inv laws
  obtain ⟨hl, hwf, hdc⟩ := merged_closed_ok' (Ks := Kt.strand false) (letters := letters) (ds := decs false)
    hmN hA hS' hTl (inv.bb_graft_leaves (pl := pl) (Kt := Kt)).1 (CTree.stripMarks_WF hTok.1) hGw
    (CTree.stripMarks_DecsIn hTok.2.2) hGd
  rw [← e₁] at hl hwf hdc
  refine ⟨?_, ?_, ?_, ?_, hrw, hl, hwf, hdc⟩
  · rw [hlt]; exact RTree.vertexNormal_norm _ _
  · rw [hlt, hws]; exact RTree.nodesBelow_le (by simp) _ hb'
  · rw [hlt, hws]; exact RTree.readoutsFit_of_append _ _ hok.backward _ hb' hf'
  · rw [hlt]; exact (RTree.norm_keys _ _ (Record.sl_tx_nodup hrun sh hc) hpre.2.1).1

/-- **The closed tree of the hub in the final digon, in normal form, is ready for its box** (Lemma 14.22, proof of
Lemma 14.23): for a valid case of the shaded doubled leaf in the final digon with its tip on the shore `R`, on the
program of the normal forms and under the naming after the move. -/
theorem SLCase.Valid.hub_ok_final {c y : D} {k : SLCase D} (h : SLCase.Valid Kt st c y k)
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r)
    {ds : List D} (hp : st.pieces = [.face ds]) (spot : LiftSpot st ds c) (hb : st.C.faceColour y = true)
    (move : LeafAt st.S st.OuterP (fun _ => False) y) (hcd : ¬ st.S.left.SameCycle c y)
    (ha : Applies r .shadedLeaf (e y).val) (laws : KitLaws Kt letters decs)
    (hside : r.graph.slSide (e y).val = true) (hfin : r.graph.slFinal (e y).val = true) :
    SLTreeOK Kt letters decs false (r.slHubTree (e y).val) (r.slProgram (e y).val)
      (slNaming r (e y).val nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) := by
  have inv := SLCase.Valid.stateInv hu hp spot hb move hcd h
  have hsh := SLCase.Valid.shoreX h
  obtain ⟨he1, -⟩ := SLCase.Valid.e₁_enum h hd hu ha
  obtain ⟨-, hks⟩ := SLCase.Valid.hub_root h hd hu ha
  rw [hside] at hks
  -- the hub has degree two at `e₁`
  have hd' := hd
  obtain ⟨-, ⟨hL, hR, -⟩, -⟩ := hd'
  have hF : ∀ z, (e (Decision.Even.Open.facePerm st.S z)).val = r.graph.F (e z) := sb_enum_face hL hR
  have he1y : k.pl.e₁ = Decision.Even.Open.facePerm st.S y := by
    apply e.injective; apply Fin.ext
    rw [he1, hF]
    show (if r.graph.shore.getD (e y).val false then r.graph.F (e y).val else (e y).val) = _
    have : r.graph.shore.getD (e y).val false = true := hside
    rw [this]; rfl
  have hfy : st.S.left (st.S.left (st.S.right y)) = st.S.right y := by
    apply e.injective; apply Fin.ext
    rw [hL, hL, hR]
    unfold DartCode.slFinal at hfin
    exact of_decide_eq_true hfin
  have h2 : st.S.left (st.S.left k.pl.e₁) = k.pl.e₁ := by
    rw [he1y]; show st.S.left (st.S.left (st.S.left (st.S.right y))) = st.S.left (st.S.right y)
    rw [hfy]
  cases h with
  | lx pl he fresh move₁ dat => exact absurd hks Bool.noConfusion
  | lxo pl he fresh move₁ dat w L hWo => exact absurd hks Bool.noConfusion
  | ly pl he fresh move₁ dat => exact (LYCore.not_two inv dat.toLYCore h2).elim
  | lyo pl he fresh move₁ dat w L hWo => exact (LYCore.not_two inv dat h2).elim
  | lyd pl he fresh move₁ dat =>
    have hv' : ((st.liftAt c).blNorm y true).verts = (st.liftAt c).bbVX (blE (st.liftAt c).S y true) ::
        (st.liftAt c).bbVY (blE (st.liftAt c).S y true) :: (st.liftAt c).bbVRest₂ (blE (st.liftAt c).S y true) := rfl
    have hw := (List.cons.inj (hv'.symm.trans dat.verts)).1
    exact sl_hub_ok_lyd laws hd hu hrun hp spot ha hside hfin ((st.liftAt c).blNorm y true) pl _ rfl rfl rfl he1 hsh
      hw inv dat fresh

/-! ## From a record of the run -/

section Run

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {Dd : FramedProductData P R}

/-- **At a record of the run, the closed tree of the hub in the final digon, in normal form, is ready for its box**
(Lemma 14.22, proof of Lemma 14.23), under some naming, with the tip on the shore `R`. -/
theorem sl_hub_ok_of_holds (laws : KitLaws Kt letters decs) {x : Input Dd} {r : Record} {d : ℕ}
    (hH : Holds Dd K Kt letters decs PM x r) (ha : Applies r .shadedLeaf d)
    (hside : r.graph.slSide d = true) (hfin : r.graph.slFinal d = true) :
    ∃ nm' : Naming, SLTreeOK Kt letters decs false (r.slHubTree d) (r.slProgram d) nm' := by
  obtain ⟨hrun, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, -, -, -, -⟩ := hH
  obtain ⟨e, hde⟩ := hden.exists_e
  obtain ⟨y, hmove, hb, hy⟩ := leafAt_of_applies hde ha
  subst hy
  obtain ⟨ds, hp⟩ : ∃ ds, st.pieces = [.face ds] :=
    hu.pieces_face.resolve_right fun ⟨_, hE⟩ => IsEmpty.false y
  have hhub : st.C.shore y = true ∨ st.S.left (st.S.left (st.S.right y)) ≠ st.S.right y := by
    obtain ⟨-, ⟨-, -, hS, -⟩, -⟩ := hde
    refine .inl ?_
    have : r.graph.slSide (e y).val = st.C.shore y := by unfold DartCode.slSide; rw [hS]
    rw [← this]; exact hside
  obtain ⟨c, spot, hcy⟩ := exists_spot_leaf hu hp hmove hhub
  obtain ⟨k, hk⟩ := SLCase.exists_valid hu hp spot hb hmove hcy
  exact ⟨_, SLCase.Valid.hub_ok_final hk hde hu hrun hp spot hb hmove hcy ha laws hside hfin⟩

end Run

end SymPlGH.Paper.Section14Record
