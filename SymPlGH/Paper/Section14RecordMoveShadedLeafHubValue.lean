module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafFinalPipe

/-!
# The box of the closed tree of the hub against the state, in the final digon (Lemma 14.22, proof of Lemma 14.23)

In the final digon, read at its tip on the shore `R`, the closed tree of the hub before its normal form reads after the
move as the tree of `x` before the normal forms (`Record.slTh₀_keep`); it has, at every colour, the product of the
values of the tree of `x` with its marks made trivial and of the graft at `x` (`SlAt.hub_closed`), whose legs are
distinct (`SlAt.hub_legs_nodup`); and the box of its normal form, with the cups of the removed crossings, has the value
of the closed tree (`SlAt.hub_box_value`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

variable {K : RecordKit} {r : Record} {nm : Naming}

/-- On the shore `R`, in the final digon, the closed tree of the hub reads after the move as before the normal
forms. -/
theorem Record.slTh₀_keep (hI : RunInv K r) (d : ℕ) (hs : r.graph.slSide d = true) (hf : r.graph.slFinal d = true)
    (zpx zpy zLx zLy : List ℕ) :
    (r.slTh₀ d).toCTree (r.slProgram d) (slNaming r d nm zpx zpy zLx zLy) =
      (r.slTx d).toCTree (r.sbParts d).sLL.2 (sbNaming₀ r d nm zpx zpy zLx zLy) := by
  rw [Record.slTh₀_side_true r d hs hf]
  have hx := Record.sl_norm_x hI d shadedKit₀ false
  have hy := Record.sl_norm_y hI d shadedKit₀ false
  have hpre := Record.sl_pre_x hI d
  obtain ⟨a, ea⟩ := hx.grow
  obtain ⟨b, eb⟩ := hy.grow
  have hw : r.slProgram d = (r.sbParts d).sLL.2 ++ (a ++ b) := by
    unfold Record.slProgram; rw [eb, ea, List.append_assoc]
  rw [hw]
  exact RTree.toCTree_append _ _ (Record.sb_sLL_spec hI d).2.1 _ _ _ hpre.1 fun κ hκ _ _ => by
    rw [sl_naming_low_keep (hI := hI) (d := d) (nm := nm) (zpx := zpx) (zpy := zpy) (zLx := zLx) (zLy := zLy)
      (hpre.2.1 κ hκ)]

theorem stripMarks_stripMarks_of_nil {T : CTree} (h : T.stripMarks.leaves = []) :
    T.stripMarks.stripMarks = T.stripMarks := by
  have h1 : markOne ∉ T.stripMarks.leaves := by rw [h]; simp
  have h2 : markTwo ∉ T.stripMarks.leaves := by rw [h]; simp
  show (T.stripMarks.substAt markOne (.copy .nil)).substAt markTwo (.copy .nil) = T.stripMarks
  rw [CTree.substAt_of_not_mem _ _ _ h1, CTree.substAt_of_not_mem _ _ _ h2]

namespace SlAt

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {d : ℕ} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c y : D} {k : SLCase D}

section Lyd

variable {pl : BBPlan D}
  {move₁ : LeafAt ((st.liftAt c).blNorm y true).S ((st.liftAt c).blNorm y true).OuterP
    ((st.liftAt c).blNorm y true).markedP (((st.liftAt c).blNorm y true).blU pl true)}

/-- **The legs of the tree of `x` and of the graft at `x` are distinct**, in the final digon. -/
theorem hub_legs_nodup (inv : StateInv Kt letters decs PM ((st.liftAt c).blNorm y true))
    (dat : LYDCore ((st.liftAt c).blNorm y true) pl) (fresh : BBFresh Kt ((st.liftAt c).blNorm y true) pl) :
    (pl.Tx.stripMarks.legs ++ (((st.liftAt c).blNorm y true).bbXg pl Kt).legs).Nodup := by
  set S₀ := (st.liftAt c).blNorm y true with hS₀
  rw [CTree.legs_stripMarks, fresh.xg_legs]
  have hobj : S₀.objLegs.Nodup := (inv.legs_obj.nodup_iff).mpr inv.legs_nodup
  have hsub : (pl.Tx.legs ++ intervalLegs (S₀.bbI pl)).Sublist S₀.objLegs := by
    unfold OState.objLegs
    rw [dat.verts, dat.blacks]
    simp only [List.flatMap_cons, List.flatten_cons, List.cons_append, List.nil_append, List.append_assoc]
    refine List.Sublist.append_left ?_ _
    refine (List.Sublist.trans ?_ (List.sublist_append_right _ _))
    refine (List.Sublist.trans ?_ (List.sublist_append_right _ _))
    exact List.sublist_append_left _ _
  have h₁ := hsub.nodup hobj
  have hfr := fresh.nodup
  have hz : (pl.zLx ++ pl.zpx.reverse).Nodup := by
    have s1 : (pl.zpx ++ pl.zLx).Sublist (pl.zpx ++ (pl.zpy ++ (pl.zLx ++ pl.zLy))) :=
      List.Sublist.append_left ((List.sublist_append_left _ _).trans (List.sublist_append_right _ _)) _
    have s2 : (pl.zpx ++ (pl.zpy ++ (pl.zLx ++ pl.zLy))).Sublist
        (intervalLegs (S₀.bbJ pl) ++ intervalLegs (S₀.bbI pl) ++ pl.zpx ++ pl.zpy ++ pl.zLx ++ pl.zLy) := by
      simp only [List.append_assoc]
      exact (List.sublist_append_right _ _).trans (List.sublist_append_right _ _)
    have h := (s1.trans s2).nodup hfr
    exact (List.perm_append_comm.trans (List.Perm.append_left _ (List.reverse_perm _).symm)).nodup_iff.mp h
  have hold : ∀ n ∈ pl.Tx.legs ++ intervalLegs (S₀.bbI pl), n ∈ S₀.legs := fun n hn =>
    inv.legs_obj.subset (hsub.subset hn)
  have hnew : ∀ n ∈ pl.zLx ++ pl.zpx.reverse, n ∈ pl.fresh := by
    intro n hn
    unfold BBPlan.fresh
    simp only [List.mem_append, List.mem_reverse] at hn ⊢
    tauto
  rw [← List.append_assoc]
  refine List.nodup_append.mpr ⟨h₁, hz, fun a ha b hb hab => ?_⟩
  subst hab
  exact fresh.fresh a (hold a ha) (hnew a hb)

/-- **The box of the closed tree of the hub, with its cups, against the state**, in the final digon with the tip on
the shore `R`: the legs of the contour of the closed tree of the hub before its normal form are those of the tree of
`x` and of the graft at `x`; and at these legs labelled by `ℓ`, read in the opposite order, when they read the string
of the contour, the box with its cups is the sum over the colour of the root of the tree of `x` with its marks made
trivial times the graft. -/
theorem sl_hub_box_lyd (laws : KitLaws Kt letters decs) {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) Gen)
    {test : Bool × RTree × WordProgram → Option ℕ} {scale : ℕ → ℕ}
    (hT : DetachedTestSpec K Kt letters decs test scale) (hBF : DetachedBoxForm K Kt letters decs test scale)
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r)
    (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p))
    (hp : st.pieces = [.face ds]) (spot : LiftSpot st ds c)
    (ha : Applies r .shadedLeaf (e y).val) (hside : r.graph.slSide (e y).val = true)
    (hfin : r.graph.slFinal (e y).val = true)
    (S₀ : OState D) (pl : BBPlan D) (e₀ : D) (hS : S₀.S = st.S) (hfr : S₀.fringes = st.fringes)
    (hbl : S₀.black = st.black) (he₁ : (e pl.e₁).val = r.graph.sbE₁ (e y).val)
    (hsh : st.C.shore pl.e₁ = false)
    (hw : (st.liftAt c).bbVX e₀ = ⟨S₀.bbRe₂ pl, [pl.e₁], pl.Tx⟩) (inv : StateInv Kt letters decs PM S₀)
    (dat : LYDCore S₀ pl) (fresh : BBFresh Kt S₀ pl)
    (hnd : (pl.Tx.stripMarks.legs ++ (S₀.bbXg pl Kt).legs).Nodup) {N : ℕ}
    (hN : test (false, r.slHubTree (e y).val, r.slProgram (e y).val) = some N) (ℓ : ℕ → ℕ)
    (hv : Valid Kt.dim (itemsString (r.slProgram (e y).val) (r.slTh₀ (e y).val).contour)
      ((pl.Tx.stripMarks.legs ++ (S₀.bbXg pl Kt).legs).map ℓ)) :
    readingLegs (r.slProgram (e y).val) (slNaming r (e y).val nm pl.zpx pl.zpy pl.zLx pl.zLy)
        (r.slTh₀ (e y).val).ritems = pl.Tx.stripMarks.legs ++ (S₀.bbXg pl Kt).legs ∧
    (slCupVal K.A.dim (r.slProgram (e y).val) (slStubCups (r.slProgram (e y).val) (r.slTh₀ (e y).val)
        (r.slStubs (e y).val)) (slBoxVal K ops scale (r.slHubTree (e y).val) (r.slProgram (e y).val) N)).f
      ((readingLegs (r.slProgram (e y).val) (slNaming r (e y).val nm pl.zpx pl.zpy pl.zLx pl.zLy)
        (r.slTh₀ (e y).val).ritems).map ℓ).reverse [] =
      ∑ q : Fin Kt.q, pl.Tx.stripMarks.val (Kt.strand false) q.val (fun _ => 0) ℓ *
        (S₀.bbXg pl Kt).val (Kt.strand false) q.val (fun _ => 0) ℓ := by
  set d := (e y).val with hdd
  set nm' := slNaming r d nm pl.zpx pl.zpy pl.zLx pl.zLy with hnm'
  have sh := slShape_of_denotes hd hu hrun ha
  have hc : r.graph.slClosedX d = true := by unfold DartCode.slClosedX; rw [hfin]; simp
  have hth : r.slTh₀ d = r.slTx d := Record.slTh₀_side_true r d hside hfin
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
  have hne := sl_prog_ne_on hrun d hon
  have hB : Backward (r.slProgram d) := hy.backward
  obtain ⟨hro, -⟩ := sl_end_readoutOk hd hu hrun ha he₁ hsh
  obtain ⟨mr, hmr⟩ := sl_program_ext hrun d
  have hrw : (r.slTx d).ReadoutWords (Kt.strand false) (r.slProgram d) nm' := by
    rw [hmr]; exact readoutWords_ext hrun.backward nm' hro
  -- the record of `x`, of degree two
  have hcx := dat.cycX inv
  have hl₀ : S₀.S.left⁻¹ (S₀.bbRe₂ pl) = pl.e₁ := by simpa using hcx.2.2 0 (by simp)
  have hl₁ : S₀.S.left⁻¹ pl.e₁ = S₀.bbRe₂ pl := by simpa using hcx.2.2 1 (by simp)
  have hcyc : S₀.S.left (S₀.S.left (S₀.bbRe₂ pl)) = S₀.bbRe₂ pl := by
    have a : S₀.S.left pl.e₁ = S₀.bbRe₂ pl := by rw [← hl₀]; simp
    have b : S₀.S.left (S₀.bbRe₂ pl) = pl.e₁ := by rw [← hl₁]; simp
    rw [b, a]
  obtain ⟨A, Sx, hA, hS', hAs, hSs, hmA⟩ := sl_closed_x_merged hd hu hrun hp spot ha hc S₀ pl e₀ hS hfr he₁ hw
    (by rw [← hbl]; exact inv.root_black dat.memX) hcyc fresh
  obtain ⟨hok, hb', hk', -, -⟩ := RTree.norm_spec Kt false (r.slTx d) ((r.sbParts d).sLL.2, 2 * r.sbKeyBound + 1 +
    (r.sbParts d).sL.1.length) hBσ hpre.1 hpre.2.1 hpre.2.2
  have hmN := RTree.norm_merged Kt (r.slTx d) ((r.sbParts d).sLL.2, 2 * r.sbKeyBound + 1 +
    (r.sbParts d).sL.1.length) hBσ hpre.1 hpre.2.1 hpre.2.2 _ _ hmA ⟨hAs, hSs, trivial⟩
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
  have hA' : A.clean = pl.Tx.stripMarks.stripMarks.clean := by rw [stripMarks_stripMarks_of_nil hTl]; exact hA
  obtain ⟨hGw, hGd, -⟩ := fresh.xg_ok inv laws
  obtain ⟨hl, hwf, hdc, hnd'⟩ := merged_closed_ok (K := Kt.strand false) (letters := letters) (ds := decs false)
    hmN hA' hS' hTl (inv.bb_graft_leaves (pl := pl) (Kt := Kt)).1 (CTree.stripMarks_WF hTok.1) hGw
    (CTree.stripMarks_DecsIn hTok.2.2) hGd hnd
  rw [← e₁] at hl hwf hdc hnd'
  -- the closed tree of the hub against the state
  have hm' : CTree.Merged ((r.slTx d).toCTree (r.sbParts d).sLL.2 (sbNaming₀ r d nm pl.zpx pl.zpy pl.zLx pl.zLy))
      (.copy (.cons A (.cons Sx .nil))) := hmA
  obtain ⟨hcv, hcl⟩ := closed_pair_value Kt false hm' hA' hTl hS'
  have hkeep := Record.slTh₀_keep (nm := nm) hrun d hside hfin pl.zpx pl.zpy pl.zLx pl.zLy
  have hlegs : readingLegs (r.slProgram d) nm' (r.slTh₀ d).ritems = pl.Tx.stripMarks.legs ++ (S₀.bbXg pl Kt).legs := by
    have hfit : (r.slTh₀ d).ReadoutsFit (r.slProgram d) := by
      rw [hth]
      have hx := Record.sl_norm_x hrun d shadedKit₀ false
      obtain ⟨a, ea⟩ := hx.grow
      obtain ⟨b, eb⟩ := (Record.sl_norm_y hrun d shadedKit₀ false).grow
      have hw' : r.slProgram d = (r.sbParts d).sLL.2 ++ (a ++ b) := by
        unfold Record.slProgram; rw [eb, ea, List.append_assoc]
      rw [hw']
      exact RTree.readoutsFit_of_append _ _ (Record.sb_sLL_spec hrun d).2.1 _ hpre.1 hpre.2.2
    rw [RTree.readingLegs_ritems _ _ _ hfit, hkeep]
    exact hcl
  refine ⟨hlegs, ?_⟩
  have hval := closed_box_cups laws ops hT hBF r.graph false hBσ hpre.1 hpre.2.1 hpre.2.2
    (Record.sl_tx_nodup hrun sh hc) (sbNaming₀ r d nm pl.zpx pl.zpy pl.zLx pl.zLy) m nm' hnm
    (by rw [← hws]; exact hB) (by rw [← hws]; exact fun p hp => (hne p hp).1)
    (by rw [← hws]; exact fun p hp => (hne p hp).2) (by rw [← hws]; exact hrw)
    (by rw [← hws, ← hlt]; exact hl) (by rw [← hws, ← hlt]; exact hwf) (by rw [← hws, ← hlt]; exact hdc)
    (by rw [← hws, ← hlt]; exact hnd') (by rw [← hws, ← hlt]; exact hN) (r.slStubs d)
    (Record.sl_stubs_filter_x hrun sh) ℓ (by rw [← hws, ← hth, hlegs]; exact hv)
  simp only at hval
  rw [← hws, ← hlt, ← hth] at hval
  rw [hval]
  unfold closedTreeValue
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [hkeep]
  exact hcv q.val q.isLt _ _

/-- **The closed tree of the hub whose normal form fails the box test vanishes on the state**, in the final digon
with the tip on the shore `R`: at labels of the legs of the tree of `x` and of the graft at `x` that read the string of
the contour, the sum over the colour of the root of the tree of `x` with its marks made trivial times the graft is
`0`. -/
theorem sl_hub_zero_lyd (laws : KitLaws Kt letters decs)
    {test : Bool × RTree × WordProgram → Option ℕ} {scale : ℕ → ℕ}
    (hT : DetachedTestSpec K Kt letters decs test scale)
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r)
    (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p))
    (hp : st.pieces = [.face ds]) (spot : LiftSpot st ds c)
    (ha : Applies r .shadedLeaf (e y).val) (hside : r.graph.slSide (e y).val = true)
    (hfin : r.graph.slFinal (e y).val = true)
    (S₀ : OState D) (pl : BBPlan D) (e₀ : D) (hS : S₀.S = st.S) (hfr : S₀.fringes = st.fringes)
    (hbl : S₀.black = st.black) (he₁ : (e pl.e₁).val = r.graph.sbE₁ (e y).val)
    (hsh : st.C.shore pl.e₁ = false)
    (hw : (st.liftAt c).bbVX e₀ = ⟨S₀.bbRe₂ pl, [pl.e₁], pl.Tx⟩) (inv : StateInv Kt letters decs PM S₀)
    (dat : LYDCore S₀ pl) (fresh : BBFresh Kt S₀ pl)
    (hnd : (pl.Tx.stripMarks.legs ++ (S₀.bbXg pl Kt).legs).Nodup)
    (hdep : ∀ o ∈ (r.slHubTree (e y).val).readoutLeaves, o.2.2.2 ≤ (r.slProgram (e y).val).length)
    (hN : test (false, r.slHubTree (e y).val, r.slProgram (e y).val) = none) (ℓ : ℕ → ℕ)
    (hv : Valid Kt.dim (itemsString (r.slProgram (e y).val) (r.slTh₀ (e y).val).contour)
      ((pl.Tx.stripMarks.legs ++ (S₀.bbXg pl Kt).legs).map ℓ)) :
    readingLegs (r.slProgram (e y).val) (slNaming r (e y).val nm pl.zpx pl.zpy pl.zLx pl.zLy)
        (r.slTh₀ (e y).val).ritems = pl.Tx.stripMarks.legs ++ (S₀.bbXg pl Kt).legs ∧
    ∑ q : Fin Kt.q, pl.Tx.stripMarks.val (Kt.strand false) q.val (fun _ => 0) ℓ *
        (S₀.bbXg pl Kt).val (Kt.strand false) q.val (fun _ => 0) ℓ = 0 := by
  set d := (e y).val with hdd
  set nm' := slNaming r d nm pl.zpx pl.zpy pl.zLx pl.zLy with hnm'
  have sh := slShape_of_denotes hd hu hrun ha
  have hc : r.graph.slClosedX d = true := by unfold DartCode.slClosedX; rw [hfin]; simp
  have hth : r.slTh₀ d = r.slTx d := Record.slTh₀_side_true r d hside hfin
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
  have hne := sl_prog_ne_on hrun d hon
  have hB : Backward (r.slProgram d) := hy.backward
  obtain ⟨hro, -⟩ := sl_end_readoutOk hd hu hrun ha he₁ hsh
  obtain ⟨mr, hmr⟩ := sl_program_ext hrun d
  have hrw : (r.slTx d).ReadoutWords (Kt.strand false) (r.slProgram d) nm' := by
    rw [hmr]; exact readoutWords_ext hrun.backward nm' hro
  -- the record of `x`, of degree two
  have hcx := dat.cycX inv
  have hl₀ : S₀.S.left⁻¹ (S₀.bbRe₂ pl) = pl.e₁ := by simpa using hcx.2.2 0 (by simp)
  have hl₁ : S₀.S.left⁻¹ pl.e₁ = S₀.bbRe₂ pl := by simpa using hcx.2.2 1 (by simp)
  have hcyc : S₀.S.left (S₀.S.left (S₀.bbRe₂ pl)) = S₀.bbRe₂ pl := by
    have a : S₀.S.left pl.e₁ = S₀.bbRe₂ pl := by rw [← hl₀]; simp
    have b : S₀.S.left (S₀.bbRe₂ pl) = pl.e₁ := by rw [← hl₁]; simp
    rw [b, a]
  obtain ⟨A, Sx, hA, hS', hAs, hSs, hmA⟩ := sl_closed_x_merged hd hu hrun hp spot ha hc S₀ pl e₀ hS hfr he₁ hw
    (by rw [← hbl]; exact inv.root_black dat.memX) hcyc fresh
  obtain ⟨hok, hb', hk', -, -⟩ := RTree.norm_spec Kt false (r.slTx d) ((r.sbParts d).sLL.2, 2 * r.sbKeyBound + 1 +
    (r.sbParts d).sL.1.length) hBσ hpre.1 hpre.2.1 hpre.2.2
  have hmN := RTree.norm_merged Kt (r.slTx d) ((r.sbParts d).sLL.2, 2 * r.sbKeyBound + 1 +
    (r.sbParts d).sL.1.length) hBσ hpre.1 hpre.2.1 hpre.2.2 _ _ hmA ⟨hAs, hSs, trivial⟩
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
  have hA' : A.clean = pl.Tx.stripMarks.stripMarks.clean := by rw [stripMarks_stripMarks_of_nil hTl]; exact hA
  obtain ⟨hGw, hGd, -⟩ := fresh.xg_ok inv laws
  obtain ⟨hl, hwf, hdc, hnd'⟩ := merged_closed_ok (K := Kt.strand false) (letters := letters) (ds := decs false)
    hmN hA' hS' hTl (inv.bb_graft_leaves (pl := pl) (Kt := Kt)).1 (CTree.stripMarks_WF hTok.1) hGw
    (CTree.stripMarks_DecsIn hTok.2.2) hGd hnd
  rw [← e₁] at hl hwf hdc hnd'
  -- the closed tree of the hub against the state
  have hm' : CTree.Merged ((r.slTx d).toCTree (r.sbParts d).sLL.2 (sbNaming₀ r d nm pl.zpx pl.zpy pl.zLx pl.zLy))
      (.copy (.cons A (.cons Sx .nil))) := hmA
  obtain ⟨hcv, hcl⟩ := closed_pair_value Kt false hm' hA' hTl hS'
  have hkeep := Record.slTh₀_keep (nm := nm) hrun d hside hfin pl.zpx pl.zpy pl.zLx pl.zLy
  have hlegs : readingLegs (r.slProgram d) nm' (r.slTh₀ d).ritems = pl.Tx.stripMarks.legs ++ (S₀.bbXg pl Kt).legs := by
    have hfit : (r.slTh₀ d).ReadoutsFit (r.slProgram d) := by
      rw [hth]
      have hx := Record.sl_norm_x hrun d shadedKit₀ false
      obtain ⟨a, ea⟩ := hx.grow
      obtain ⟨b, eb⟩ := (Record.sl_norm_y hrun d shadedKit₀ false).grow
      have hw' : r.slProgram d = (r.sbParts d).sLL.2 ++ (a ++ b) := by
        unfold Record.slProgram; rw [eb, ea, List.append_assoc]
      rw [hw']
      exact RTree.readoutsFit_of_append _ _ (Record.sb_sLL_spec hrun d).2.1 _ hpre.1 hpre.2.2
    rw [RTree.readingLegs_ritems _ _ _ hfit, hkeep]
    exact hcl
  refine ⟨hlegs, ?_⟩
  have hval := closed_zero_of_none laws hT r.graph false hBσ hpre.1 hpre.2.1 hpre.2.2
    (Record.sl_tx_nodup hrun sh hc) (sbNaming₀ r d nm pl.zpx pl.zpy pl.zLx pl.zLy) m nm' hnm
    (by rw [← hws]; exact hB) (by rw [← hws]; exact fun p hp => (hne p hp).1)
    (by rw [← hws]; exact fun p hp => (hne p hp).2) (by rw [← hws]; exact hrw)
    (by rw [← hws, ← hlt]; exact hl) (by rw [← hws, ← hlt]; exact hwf) (by rw [← hws, ← hlt]; exact hdc)
    (by rw [← hws, ← hlt]; exact hnd') (by rw [← hws, ← hlt]; exact hdep) (by rw [← hws, ← hlt]; exact hN) ℓ
    (by rw [← hws, ← hth, hlegs]; exact hv)
  rw [← hws, ← hth] at hval
  rw [← hval]
  unfold closedTreeValue
  refine (Finset.sum_congr rfl fun q _ => ?_).symm
  rw [hkeep]
  exact hcv q.val q.isLt _ _

end Lyd

/-- **The string of the contour of the closed tree of the hub**, in the final digon with the tip on the shore `R`: the
letters of the white corner of the hub, of the fringe of `e₁` and of the new legs of the graft at the hub. -/
theorem hub_string (laws : KitLaws Kt letters decs) (hcp : ClosedPlane Kt letters decs PM)
    (h : SlAt Kt K letters decs PM r d nm e st ds c y k) (hfin : r.graph.slFinal d = true)
    (hside : r.graph.slSide d = true) :
    itemsString (r.slProgram d) (r.slTh₀ d).contour =
      (itemLegs (k.S₀.seg (k.S₀.blH k.pl k.s)) ++ intervalLegs (k.S₀.fringes (k.S₀.S.right (k.S₀.blR k.pl k.s))) ++
        (k.pl.blC₁ k.s ++ (k.pl.blC₂ k.s).reverse)).map k.S₀.ltr := by
  have hrun := h.run
  have hs := h.stageInv
  have fresh := SLCase.Valid.fresh h.valid
  have hltr : k.S₀.ltr = st.ltr := by rw [SLCase.Valid.S₀_eq h.valid]; rfl
  obtain ⟨dat, hWd⟩ := h.digon_case hfin hside
  have hcups := SLCase.Valid.cups_string h.valid h.den h.uinv hrun h.pieces h.spot h.black h.move h.away
    (h.dart ▸ h.applies) laws dat fresh
  have hcf := Record.sl_cfineString hrun d
  have hd0 := h.dart
  subst hd0
  obtain ⟨p1, p2, p3, hrho, -, -, -, hmem, -⟩ :=
    sl_W_core_digon h.den h.uinv hrun hs h.pieces h.spot h.black h.move h.away h.valid dat hWd
  obtain ⟨-, B, hB₁, hB₂⟩ := sl_digonCoarse h.den h.uinv hrun hs h.move h.black h.applies h.valid hfin hrho p3
    (fun it hit => hmem it (by simp [hit]))
  obtain ⟨Bv, hV₁, hV₂⟩ := sl_blockCoarse h.den h.uinv hrun hs h.move h.black h.applies h.valid p2
    (fun it hit => hmem it (by simp [hit]))
  set ws := r.slProgram (e y).val with hwsd
  obtain ⟨more, hmore⟩ := Record.slProgram_extends hrun (e y).val
  have S := fun (l : List RItem) (hl : ∀ it ∈ l, it ∈ r.allItems) => sl_items_string h.den h.uinv hrun hs more hl
  simp only [← hmore] at S
  have mA : ∀ it ∈ r.slA (e y).val, it ∈ r.allItems := fun it hit => hmem it (by simp [hit])
  have mUB : ∀ it ∈ r.slSegU (e y).val ++ r.slBs (e y).val, it ∈ r.allItems := fun it hit => hmem it (by
    simp only [List.mem_append] at hit ⊢; tauto)
  have mR : ∀ it ∈ r.slSegR (e y).val, it ∈ r.allItems := fun it hit => hmem it (by simp [hit])
  have hcw : ∀ l : List RItem, (l.map r.slItemFlag).flatMap (fun x => crossWord ws x.1 x.2) =
      (l.map fun it => crossWord ws (r.slItemFlag it).1 (r.slItemFlag it).2).flatten := by
    intro l; rw [List.flatMap_def, List.map_map]; rfl
  have hVs : itemsString ws (r.slV (e y).val) =
      itemsString ws ((r.slSegU (e y).val ++ r.slBs (e y).val).map r.slItemFlag) := by
    unfold itemsString
    rw [hcw, ← hV₁, List.flatMap_def, ← hV₂, List.flatten_flatten]
  have sV : itemsString ws (r.slV (e y).val) = (k.S₀.blK k.pl k.s).map k.S₀.ltr := by
    rw [hVs, (S _ mUB).1, readingLegs_append, p2, hltr]
  have hcups' : WordNode.dualWord (itemsString ws ((r.slTu₀ (e y).val).contour.drop (r.slCntU (e y).val))) ++
      WordNode.dualWord ((k.S₀.blK k.pl k.s).map k.S₀.ltr) =
        (k.pl.blC₁ k.s ++ (k.pl.blC₂ k.s).reverse).map k.S₀.ltr ++
          WordNode.dualWord ((k.S₀.blK k.pl k.s).map k.S₀.ltr) := by
    rw [← hcups, ← sV, show itemsString ws (dualList (r.slTu₀ (e y).val).contour) =
      WordNode.dualWord (itemsString ws (r.slTu₀ (e y).val).contour) from itemsString_dual _ _]
    rw [← List.take_append_drop (r.slCntU (e y).val) (r.slTu₀ (e y).val).contour, itemsString_append',
      dualWord_append_m2c, List.take_append_drop]
    rfl
  have hCw := List.append_cancel_right hcups'
  have e₁ : itemsString ws (r.slTh₀ (e y).val).contour =
      ((r.slSegR (e y).val ++ r.slA (e y).val).map fun it =>
        crossWord ws (r.slItemFlag it).1 (r.slItemFlag it).2).flatten ++ itemsString ws (r.slCfine (e y).val) := by
    unfold itemsString
    rw [List.flatMap_def, ← hB₂, ← List.flatten_flatten, hB₁, List.flatten_append, List.flatMap_def]
  have iS : ∀ l : List RItem, (l.map fun it => crossWord ws (r.slItemFlag it).1 (r.slItemFlag it).2).flatten =
      itemsString ws (l.map r.slItemFlag) := fun l => (hcw l).symm
  rw [e₁, hcf.2, hCw, List.map_append, List.flatten_append, iS, iS, (S _ mR).1, (S _ mA).1, p3, p1, hltr]
  simp only [List.map_append, List.append_assoc]

end SlAt

end SymPlGH.Paper.Section14Record
