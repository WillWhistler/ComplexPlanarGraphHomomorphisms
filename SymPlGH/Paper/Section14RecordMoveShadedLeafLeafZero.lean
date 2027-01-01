module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafBoxLeaf

/-!
# A closed tree of the shaded doubled leaf that fails the box test (Lemma 14.22, proof of Lemma 14.23)

When the box test returns `none` on the normal form of a closed tree, the closed tree has the value `0` at every
labelling of the legs of its contour that reads the string of the contour (`closed_zero_of_none`): the normal form has
the value `0` (Lemma 14.22 on records) and the crossings it removed factor out. For the closed tree of the leaf of a
valid case of the shaded doubled leaf, the sum over the colour of the root of the root tree `blT` times its graft
`blG` is then `0` (`SLCase.Valid.leaf_zero`).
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

/-- **A closed tree whose normal form fails the box test has the value `0`** (Lemma 14.22 on records): at the legs of
the contour of `t₀` labelled by `ℓ`, when these read the string of the contour. -/
theorem closed_zero_of_none (laws : KitLaws Kt letters decs)
    {test : Bool × RTree × WordProgram → Option ℕ} {scale : ℕ → ℕ}
    (hT : DetachedTestSpec K Kt letters decs test scale)
    (g : DartCode) (s : Bool) {t₀ : RTree} {σ : WordProgram × ℕ} (hBσ : Backward σ.1)
    (hb₀ : t₀.NodesBelow σ.1.length) (hk₀ : ∀ κ ∈ t₀.keys, κ < σ.2) (hf₀ : t₀.ReadoutsFit σ.1)
    (hkn : t₀.keys.Nodup) (nm₀ : Naming) (m : WordProgram) (nm' : Naming)
    (hnm : ∀ κ < (t₀.norm σ).2.1.2, nm' κ = normNaming (t₀.norm σ).2.2 nm₀ κ)
    (hB : Backward ((t₀.norm σ).2.1.1 ++ m))
    (hw : ∀ p < ((t₀.norm σ).2.1.1 ++ m).length, ((t₀.norm σ).2.1.1 ++ m).word p ≠ [])
    (hon : ∀ p < ((t₀.norm σ).2.1.1 ++ m).length, MagicBlocks.OnWord letters (((t₀.norm σ).2.1.1 ++ m).word p))
    (hrw₀ : t₀.ReadoutWords (Kt.strand s) ((t₀.norm σ).2.1.1 ++ m) nm')
    (hl : ((t₀.norm σ).1.toCTree ((t₀.norm σ).2.1.1 ++ m) nm').leaves = [])
    (hwf : ((t₀.norm σ).1.toCTree ((t₀.norm σ).2.1.1 ++ m) nm').WF (Kt.strand s) letters)
    (hd : ((t₀.norm σ).1.toCTree ((t₀.norm σ).2.1.1 ++ m) nm').DecsIn (decs s))
    (hnd : ((t₀.norm σ).1.toCTree ((t₀.norm σ).2.1.1 ++ m) nm').legs.Nodup)
    (hdep : ∀ y ∈ (t₀.norm σ).1.readoutLeaves, y.2.2.2 ≤ ((t₀.norm σ).2.1.1 ++ m).length)
    (hN : test (s, (t₀.norm σ).1, (t₀.norm σ).2.1.1 ++ m) = none) (ℓ : ℕ → ℕ)
    (hv : Valid Kt.dim (itemsString ((t₀.norm σ).2.1.1 ++ m) t₀.contour)
      ((readingLegs ((t₀.norm σ).2.1.1 ++ m) nm' t₀.ritems).map ℓ)) :
    closedTreeValue Kt s ((t₀.norm σ).2.1.1 ++ m) nm' t₀ ℓ = 0 := by
  set ws := (t₀.norm σ).2.1.1 ++ m with hwsdef
  set tu := (t₀.norm σ).1 with htu
  obtain ⟨hag, -, -, -⟩ := norm_agrees_ext Kt s hBσ hb₀ hk₀ hf₀ nm₀ m nm' hnm
  obtain ⟨hok, hb', -, hf', -⟩ := RTree.norm_spec Kt s t₀ σ hBσ hb₀ hk₀ hf₀
  obtain ⟨m₀, hm₀⟩ := hok.grow
  have hws : ws = σ.1 ++ (m₀ ++ m) := by simp only [ws, hm₀, List.append_assoc]
  have hbw : t₀.NodesBelow ws.length := RTree.nodesBelow_le (by simp [hws]) t₀ hb₀
  have hfw : t₀.ReadoutsFit ws := by rw [hws]; exact RTree.readoutsFit_of_append _ _ hBσ t₀ hb₀ hf₀
  have hbu : tu.NodesBelow ws.length := RTree.nodesBelow_le (by simp [ws]) tu hb'
  have hfu : tu.ReadoutsFit ws := RTree.readoutsFit_of_append _ _ hok.backward tu hb' hf'
  have hku : tu.keys.Nodup := (RTree.norm_keys t₀ σ hkn hk₀).1
  have hnu : tu.VertexNormal := by
    rcases RTree.norm_normal' t₀ σ with h | h
    · exact Or.inr h
    · exact Or.inl h
  -- peeling
  have hP := RTree.peel ws nm' t₀ [] []
  simp only [List.nil_append, List.append_nil] at hP
  set T := t₀.deadPeel ws nm' [] with hT'
  -- validity item by item
  have hzI : ZValid Kt.dim ws nm' ℓ t₀.zitems := by
    have := (valid_iff_zvalid Kt.dim ws nm' ℓ t₀.zitems (RTree.zitems_aligned t₀)).mp
    rw [RTree.zitems_snd, RTree.zitems_fst] at this
    exact this hv
  obtain ⟨hsubJ, hsubT⟩ := hP.sub
  have hzJ : ZValid Kt.dim ws nm' ℓ t₀.clearStubs.zitems := fun z hz => hzI z (hsubJ z hz)
  have hfc : t₀.clearStubs.ReadoutsFit ws := RTree.readoutsFit_clearStubs t₀ hfw
  have hlegs : readingLegs ws nm' (t₀.clearStubs.zitems.map Prod.fst) = (tu.toCTree ws nm').legs := by
    rw [RTree.zitems_fst, RTree.readingLegs_ritems ws nm' _ hfc, CTree.legs_eq_items, CTree.legs_eq_items, hag.1]
  have hword : (tu.toCTree ws nm').word (Kt.strand s) = itemsString ws (t₀.clearStubs.zitems.map Prod.snd) := by
    rw [hag.2.1, RTree.word_toCTree _ ws nm' _ (RTree.readoutWords_clearStubs t₀ hrw₀), RTree.zitems_snd]
  have hvu : Valid Kt.dim ((tu.toCTree ws nm').word (Kt.strand s)) ((tu.toCTree ws nm').legs.map ℓ) := by
    rw [hword, ← hlegs]
    exact (valid_iff_zvalid Kt.dim ws nm' ℓ _ (RTree.zitems_aligned _)).mpr hzJ
  have hbox := (hT s tu (oneBoxRecord g ws tu) nm' (runInv_oneBox K g hB hw hnu hbu hfu hku)
    (oneBox_mem_trees g ws tu) hl hwf hd hnd).1 hdep |>.mp hN ℓ hvu
  simp only [oneBoxRecord] at hbox
  -- the removed crossings
  have hdead : ∀ x ∈ t₀.deadCross, DeadOK (Kt.strand s) letters ws nm' ℓ x := by
    intro x hx
    rw [← RTree.deadPeel_fst ws nm' t₀ []] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hn, hf⟩ := hsubT y hy
    have vn := hzI _ hn
    have vf := hzI _ hf
    simp only [legs_nearItem, legs_farItem] at vn vf
    have hp : y.1.2.1 < ws.length := RTree.deadCross_node t₀ hbw y.1 (by
      rw [← RTree.deadPeel_fst ws nm' t₀ []]; exact List.mem_map_of_mem hy)
    refine ⟨onWord_crossWord (hon _ hp) _, ?_, vf⟩
    rw [crossWord_not_dual] at vn
    exact valid_dual_reverse vn
  have e : closedTreeValue Kt s ws nm' t₀ ℓ =
      closedTreeValue Kt s ws nm' tu ℓ * deadVal ws nm' ℓ t₀.deadCross := by
    unfold closedTreeValue
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [RTree.val_clearStubs (laws.magic s) (fun _ => 0) ℓ t₀ hdead p.val p.isLt, hag.2.2 p.val p.isLt]
  rw [e, hbox, zero_mul]


section Sides

variable {test : Bool × RTree × WordProgram → Option ℕ} {scale : ℕ → ℕ}

/-- **The closed tree of the leaf on the shore `L` whose normal form fails the box test has the value `0`.** -/
theorem sl_leaf_zero_false (laws : KitLaws Kt letters decs)
    (hT : DetachedTestSpec K Kt letters decs test scale)
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r)
    (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p))
    {ds : List D} (hp : st.pieces = [.face ds]) {c y : D} (spot : LiftSpot st ds c)
    (ha : Applies r .shadedLeaf (e y).val) (hside : r.graph.slSide (e y).val = false)
    (S₀ : OState D) (pl : BBPlan D) (e₀ : D) (hS : S₀.S = st.S) (hfr : S₀.fringes = st.fringes)
    (hbl : S₀.black = st.black) (he₁ : (e pl.e₁).val = r.graph.sbE₁ (e y).val)
    (hsh : st.C.shore pl.e₁ = false)
    (hw : (st.liftAt c).bbVX e₀ = ⟨S₀.bbRe₂ pl, [pl.e₁], pl.Tx⟩) (inv : StateInv Kt letters decs PM S₀)
    (hmem : (⟨S₀.bbRe₂ pl, [pl.e₁], pl.Tx⟩ : VRec D) ∈ S₀.verts) (bl : BLBase S₀ pl false)
    (hmk : ¬ S₀.markedP (S₀.blU pl false)) (fresh : BBFresh Kt S₀ pl)
    (hdep : ∀ o ∈ (r.slLeafTree (e y).val).readoutLeaves, o.2.2.2 ≤ (r.slProgram (e y).val).length)
    (hN : test (false, r.slLeafTree (e y).val, r.slProgram (e y).val) = none) (ℓ : ℕ → ℕ)
    (hv : Valid Kt.dim (itemsString (r.slProgram (e y).val) (r.slTu₀ (e y).val).contour)
      ((readingLegs (r.slProgram (e y).val) (slNaming r (e y).val nm pl.zpx pl.zpy pl.zLx pl.zLy)
        (r.slTu₀ (e y).val).ritems).map ℓ)) :
    ∑ q : Fin Kt.q, (pl.blT false).val (Kt.strand false) q.val (fun _ => 0) ℓ *
        (S₀.blG pl Kt false).val (Kt.strand false) q.val (fun _ => 0) ℓ = 0 := by
  set d := (e y).val with hdd
  set nm' := slNaming r d nm pl.zpx pl.zpy pl.zLx pl.zLy with hnm'
  have sh := slShape_of_denotes hd hu hrun ha
  have hc : r.graph.slClosedX d = true := by unfold DartCode.slClosedX; rw [hside]; rfl
  have htu : r.slTu₀ d = r.slTx d := Record.slTu₀_side_false r d hside
  have hlt : r.slLeafTree d = ((r.slTx d).norm ((r.sbParts d).sLL.2, 2 * r.sbKeyBound + 1 +
      (r.sbParts d).sL.1.length)).1 := by
    unfold Record.slLeafTree; rw [hside]; rfl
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
  -- the program
  have hne := sl_prog_ne_on hrun d hon
  have hB : Backward (r.slProgram d) := hy.backward
  -- readout leaves
  obtain ⟨hro, -⟩ := sl_end_readoutOk hd hu hrun ha he₁ hsh
  obtain ⟨mr, hmr⟩ := sl_program_ext hrun d
  have hrw : (r.slTx d).ReadoutWords (Kt.strand false) (r.slProgram d) nm' := by
    rw [hmr]; exact readoutWords_ext hrun.backward nm' hro
  -- the tree after its normal form
  obtain ⟨A, Sx, hA, hS', hAs, hSs, hmA⟩ := sl_leaf_x hd hu hrun hp spot ha hside S₀ pl e₀ hS hfr he₁ hw
    (by rw [← hbl]; exact inv.root_black hmem) (bl_cyc inv bl) fresh
  obtain ⟨hok, hb', hk', -, -⟩ := RTree.norm_spec Kt false (r.slTx d) ((r.sbParts d).sLL.2, 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length) hBσ hpre.1 hpre.2.1 hpre.2.2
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
  obtain ⟨hl, hwf, hdc, hnd⟩ := merged_closed_ok (K := Kt.strand false) (letters := letters) (ds := decs false)
    hmN hA hS' (bl.leavesU inv hmk) (BLBase.leaves_g (Kt := Kt) (pl := pl) (s := false) inv) hTw hGw hTd hGd (bl_closed_legs_nodup inv bl fresh)
  rw [← e₁] at hl hwf hdc hnd
  -- the value
  have hval := closed_zero_of_none laws hT r.graph false hBσ hpre.1 hpre.2.1 hpre.2.2
    (Record.sl_tx_nodup hrun sh hc) (sbNaming₀ r d nm pl.zpx pl.zpy pl.zLx pl.zLy) m nm' hnm
    (by rw [← hws]; exact hB) (by rw [← hws]; exact fun p hp => (hne p hp).1)
    (by rw [← hws]; exact fun p hp => (hne p hp).2) (by rw [← hws]; exact hrw)
    (by rw [← hws, ← hlt]; exact hl) (by rw [← hws, ← hlt]; exact hwf) (by rw [← hws, ← hlt]; exact hdc)
    (by rw [← hws, ← hlt]; exact hnd) (by rw [← hws, ← hlt]; exact hdep) (by rw [← hws, ← hlt]; exact hN) ℓ (by rw [← hws, ← htu]; exact hv)
  rw [← hws, ← htu] at hval
  rw [← hval]
  obtain ⟨hcv, -⟩ := sl_leaf_closed_false hd hu hrun hp spot ha hside S₀ pl e₀ hS hfr hbl he₁ hw inv hmem bl hmk
    fresh
  unfold closedTreeValue
  exact (Finset.sum_congr rfl fun q _ => hcv q.val q.isLt _ _).symm

/-- **The closed tree of the leaf on the shore `R` whose normal form fails the box test has the value `0`.** -/
theorem sl_leaf_zero_true (laws : KitLaws Kt letters decs)
    (hT : DetachedTestSpec K Kt letters decs test scale)
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r)
    (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p))
    {ds : List D} (hp : st.pieces = [.face ds]) {c y : D} (spot : LiftSpot st ds c)
    (ha : Applies r .shadedLeaf (e y).val) (hside : r.graph.slSide (e y).val = true)
    (S₀ : OState D) (pl : BBPlan D) (e₀ : D) (hS : S₀.S = st.S) (hfr : S₀.fringes = st.fringes)
    (hbl : S₀.black = st.black) (he₁ : (e pl.e₁).val = r.graph.sbE₁ (e y).val)
    (hsh : st.C.shore pl.e₁ = false)
    (hw : (st.liftAt c).bbVY e₀ = ⟨S₀.bbRe₁ pl, [S₀.bbE₂ pl], pl.Ty⟩) (inv : StateInv Kt letters decs PM S₀)
    (hmem : (⟨S₀.bbRe₁ pl, [S₀.bbE₂ pl], pl.Ty⟩ : VRec D) ∈ S₀.verts) (bl : BLBase S₀ pl true)
    (hmk : ¬ S₀.markedP (S₀.blU pl true)) (fresh : BBFresh Kt S₀ pl)
    (hdep : ∀ o ∈ (r.slLeafTree (e y).val).readoutLeaves, o.2.2.2 ≤ (r.slProgram (e y).val).length)
    (hN : test (true, r.slLeafTree (e y).val, r.slProgram (e y).val) = none) (ℓ : ℕ → ℕ)
    (hv : Valid Kt.dim (itemsString (r.slProgram (e y).val) (r.slTu₀ (e y).val).contour)
      ((readingLegs (r.slProgram (e y).val) (slNaming r (e y).val nm pl.zpx pl.zpy pl.zLx pl.zLy)
        (r.slTu₀ (e y).val).ritems).map ℓ)) :
    ∑ q : Fin Kt.q, (pl.blT true).val (Kt.strand true) q.val (fun _ => 0) ℓ *
        (S₀.blG pl Kt true).val (Kt.strand true) q.val (fun _ => 0) ℓ = 0 := by
  set d := (e y).val with hdd
  set nm' := slNaming r d nm pl.zpx pl.zpy pl.zLx pl.zLy with hnm'
  have sh := slShape_of_denotes hd hu hrun ha
  have hc : r.graph.slClosedY d = true := by unfold DartCode.slClosedY; rw [hside]; rfl
  have htu : r.slTu₀ d = r.slTy d := Record.slTu₀_side_true r d hside
  have hlt : r.slLeafTree d = ((r.slTy d).norm (r.slParts d).nx.2.1).1 := by
    unfold Record.slLeafTree; rw [hside]; rfl
  have hpre := Record.sl_pre_y hrun d
  have hBσ := (Record.sl_norm_x hrun d Kt false).backward
  have hy := Record.sl_norm_y hrun d Kt false
  have hws : r.slProgram d = ((r.slTy d).norm (r.slParts d).nx.2.1).2.1.1 ++ [] := by
    rw [List.append_nil]; rfl
  have hnm : ∀ κ < ((r.slTy d).norm (r.slParts d).nx.2.1).2.1.2, nm' κ =
      normNaming ((r.slTy d).norm (r.slParts d).nx.2.1).2.2
        (normNaming (r.slParts d).nx.2.2 (sbNaming₀ r d nm pl.zpx pl.zpy pl.zLx pl.zLy)) κ := by
    intro κ _
    rw [hnm']
    unfold slNaming SBParts.steps
    rw [normNaming_append]
    rfl
  -- the program
  have hne := sl_prog_ne_on hrun d hon
  have hB : Backward (r.slProgram d) := hy.backward
  -- readout leaves
  obtain ⟨-, hro⟩ := sl_end_readoutOk hd hu hrun ha he₁ hsh
  obtain ⟨mr, hmr⟩ := sl_program_ext hrun d
  have hrw : (r.slTy d).ReadoutWords (Kt.strand true) (r.slProgram d) nm' := by
    rw [hmr]; exact readoutWords_ext hrun.backward nm' hro
  -- the tree after its normal form
  obtain ⟨A, Sy, hA, hS', hAs, hSs, hmA⟩ := sl_leaf_y hd hu hrun hp spot ha hside S₀ pl e₀ hS hfr he₁ hw
    (by rw [← hbl]; exact inv.root_black hmem) (bl_cyc inv bl) fresh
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
  obtain ⟨hl, hwf, hdc, hnd⟩ := merged_closed_ok (K := Kt.strand true) (letters := letters) (ds := decs true)
    hmN hA hS' (bl.leavesU inv hmk) (BLBase.leaves_g (Kt := Kt) (pl := pl) (s := true) inv) hTw hGw hTd hGd
    (bl_closed_legs_nodup inv bl fresh)
  rw [← e₁] at hl hwf hdc hnd
  -- the value
  have hval := closed_zero_of_none laws hT r.graph true hBσ hpre.1 hpre.2.1 hpre.2.2
    (Record.sl_ty_nodup hrun sh hc) (normNaming (r.slParts d).nx.2.2 (sbNaming₀ r d nm pl.zpx pl.zpy pl.zLx pl.zLy))
    [] nm' hnm
    (by rw [← hws]; exact hB) (by rw [← hws]; exact fun p hp => (hne p hp).1)
    (by rw [← hws]; exact fun p hp => (hne p hp).2) (by rw [← hws]; exact hrw)
    (by rw [← hws, ← hlt]; exact hl) (by rw [← hws, ← hlt]; exact hwf) (by rw [← hws, ← hlt]; exact hdc)
    (by rw [← hws, ← hlt]; exact hnd) (by rw [← hws, ← hlt]; exact hdep) (by rw [← hws, ← hlt]; exact hN) ℓ (by rw [← hws, ← htu]; exact hv)
  rw [← hws, ← htu] at hval
  rw [← hval]
  obtain ⟨hcv, -⟩ := sl_leaf_closed_true hd hu hrun hp spot ha hside S₀ pl e₀ hS hfr hbl he₁ hw inv hmem bl hmk
    fresh
  unfold closedTreeValue
  exact (Finset.sum_congr rfl fun q _ => hcv q.val q.isLt _ _).symm

end Sides

/-- **The closed tree of the leaf of a valid case whose normal form fails the box test has the value `0`**: the sum
over the colour of the root of `blT` times `blG`, at labels reading the string of the contour. -/
theorem SLCase.Valid.leaf_zero {c y : D} {k : SLCase D} (h : SLCase.Valid Kt st c y k)
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r)
    {ds : List D} (hp : st.pieces = [.face ds]) (spot : LiftSpot st ds c) (hb : st.C.faceColour y = true)
    (move : LeafAt st.S st.OuterP (fun _ => False) y) (hcd : ¬ st.S.left.SameCycle c y)
    (ha : Applies r .shadedLeaf (e y).val) (laws : KitLaws Kt letters decs)
    (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p))
    {test : Bool × RTree × WordProgram → Option ℕ} {scale : ℕ → ℕ}
    (hT : DetachedTestSpec K Kt letters decs test scale)
    (hdep : ∀ o ∈ (r.slLeafTree (e y).val).readoutLeaves, o.2.2.2 ≤ (r.slProgram (e y).val).length)
    (hN : test (r.graph.slSide (e y).val, r.slLeafTree (e y).val, r.slProgram (e y).val) = none)
    (ℓ : ℕ → ℕ)
    (hv : Valid Kt.dim (itemsString (r.slProgram (e y).val) (r.slTu₀ (e y).val).contour)
      ((readingLegs (r.slProgram (e y).val) (slNaming r (e y).val nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)
        (r.slTu₀ (e y).val).ritems).map ℓ)) :
    readingLegs (r.slProgram (e y).val) (slNaming r (e y).val nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)
        (r.slTu₀ (e y).val).ritems = (k.pl.blT k.s).legs ++ (k.S₀.blG k.pl Kt k.s).legs ∧
    ∑ q : Fin Kt.q, (k.pl.blT k.s).val (Kt.strand k.s) q.val (fun _ => 0) ℓ *
        (k.S₀.blG k.pl Kt k.s).val (Kt.strand k.s) q.val (fun _ => 0) ℓ = 0 := by
  obtain ⟨-, -, hlegs⟩ := SLCase.Valid.leaf_closed h hd hu hrun hp spot hb move hcd ha
  refine ⟨by rw [RTree.readingLegs_ritems _ _ _ (sl_tu₀_fit hrun _)]; exact hlegs, ?_⟩
  have inv := SLCase.Valid.stateInv hu hp spot hb move hcd h
  have hsh := SLCase.Valid.shoreX h
  obtain ⟨he1, -⟩ := SLCase.Valid.e₁_enum h hd hu ha
  obtain ⟨-, hside⟩ := SLCase.Valid.hub_root h hd hu ha
  rw [hside] at hN
  cases h with
  | lx pl he fresh move₁ dat =>
    have hv' : ((st.liftAt c).blNorm y false).verts = (st.liftAt c).bbVX (blE (st.liftAt c).S y false) ::
        (st.liftAt c).bbVY (blE (st.liftAt c).S y false) :: (st.liftAt c).bbVRest₂ (blE (st.liftAt c).S y false) := rfl
    have hw := (List.cons.inj (hv'.symm.trans dat.verts)).1
    exact sl_leaf_zero_false laws hT hd hu hrun hon hp spot ha hside ((st.liftAt c).blNorm y false) pl _ rfl rfl rfl he1 hsh hw inv
      (by rw [dat.verts]; exact List.mem_cons_self) dat.toBDCore.toBL move₁.2.1 fresh hdep hN ℓ hv
  | lxo pl he fresh move₁ dat w L hWo =>
    have hv' : ((st.liftAt c).blNorm y false).verts = (st.liftAt c).bbVX (blE (st.liftAt c).S y false) ::
        (st.liftAt c).bbVY (blE (st.liftAt c).S y false) :: (st.liftAt c).bbVRest₂ (blE (st.liftAt c).S y false) := rfl
    have hw := (List.cons.inj (hv'.symm.trans dat.verts)).1
    exact sl_leaf_zero_false laws hT hd hu hrun hon hp spot ha hside ((st.liftAt c).blNorm y false) pl _ rfl rfl rfl he1 hsh hw inv
      (by rw [dat.verts]; exact List.mem_cons_self) dat.toBL move₁.2.1 fresh hdep hN ℓ hv
  | ly pl he fresh move₁ dat =>
    have hv' : ((st.liftAt c).blNorm y true).verts = (st.liftAt c).bbVX (blE (st.liftAt c).S y true) ::
        (st.liftAt c).bbVY (blE (st.liftAt c).S y true) :: (st.liftAt c).bbVRest₂ (blE (st.liftAt c).S y true) := rfl
    have hw := (List.cons.inj (List.cons.inj (hv'.symm.trans dat.verts)).2).1
    exact sl_leaf_zero_true laws hT hd hu hrun hon hp spot ha hside ((st.liftAt c).blNorm y true) pl _ rfl rfl rfl he1 hsh hw inv
      (by rw [dat.verts]; exact List.mem_cons_of_mem _ List.mem_cons_self) dat.toLYCore.toBL move₁.2.1 fresh hdep hN ℓ hv
  | lyo pl he fresh move₁ dat w L hWo =>
    have hv' : ((st.liftAt c).blNorm y true).verts = (st.liftAt c).bbVX (blE (st.liftAt c).S y true) ::
        (st.liftAt c).bbVY (blE (st.liftAt c).S y true) :: (st.liftAt c).bbVRest₂ (blE (st.liftAt c).S y true) := rfl
    have hw := (List.cons.inj (List.cons.inj (hv'.symm.trans dat.verts)).2).1
    exact sl_leaf_zero_true laws hT hd hu hrun hon hp spot ha hside ((st.liftAt c).blNorm y true) pl _ rfl rfl rfl he1 hsh hw inv
      (by rw [dat.verts]; exact List.mem_cons_of_mem _ List.mem_cons_self) dat.toBL move₁.2.1 fresh hdep hN ℓ hv
  | lyd pl he fresh move₁ dat =>
    have hv' : ((st.liftAt c).blNorm y true).verts = (st.liftAt c).bbVX (blE (st.liftAt c).S y true) ::
        (st.liftAt c).bbVY (blE (st.liftAt c).S y true) :: (st.liftAt c).bbVRest₂ (blE (st.liftAt c).S y true) := rfl
    have hw := (List.cons.inj (List.cons.inj (hv'.symm.trans dat.verts)).2).1
    exact sl_leaf_zero_true laws hT hd hu hrun hon hp spot ha hside ((st.liftAt c).blNorm y true) pl _ rfl rfl rfl he1 hsh hw inv
      (by rw [dat.verts]; exact List.mem_cons_of_mem _ List.mem_cons_self) dat.toBL move₁.2.1 fresh hdep hN ℓ hv


end SymPlGH.Paper.Section14Record
