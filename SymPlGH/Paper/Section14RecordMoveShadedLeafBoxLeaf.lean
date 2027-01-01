module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafBoxSide
public import SymPlGH.Paper.Section14RecordMoveShadedLeafBoxKeys
public import SymPlGH.Paper.Section14RecordMoveShadedLeafWords

/-!
# The box of the closed tree of the leaf, with its cups, against the state (Lemma 14.22, proof of Lemma 14.23)

For a valid case of the shaded doubled leaf, the box of the closed tree of the leaf in normal form on the wire `N`
that the box test returns, with the cups of the crossings that the normal forms removed, has at the legs of the
contour of the closed tree before its normal form, read in the opposite order, the value of the state's closed tree:
the sum over the colour of its root of the root tree `blT` of the leaf times its graft `blG`
(`SLCase.Valid.leaf_box_value`).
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

/-- Nonempty words on listed letters, kept by concatenations and duals. -/
theorem wordClosed_ne_on (letters : List ℕ) :
    WordClosed fun W : Word => W ≠ [] ∧ MagicBlocks.OnWord letters W := by
  refine ⟨fun W W' h h' => ⟨by simp [h.1], fun a ha => ?_⟩, fun W h => ⟨?_, fun a ha => ?_⟩⟩
  · rcases List.mem_append.mp ha with ha | ha
    · exact h.2 a ha
    · exact h'.2 a ha
  · simpa [WordNode.dualWord] using h.1
  · rw [dualWord_eq_map_flip] at ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ha)
    exact h.2 b hb

/-- The program after the normal forms has nonempty words on listed letters. -/
theorem sl_prog_ne_on (hrun : RunInv K r) (d : ℕ)
    (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p)) :
    ∀ p < (r.slProgram d).length, (r.slProgram d).word p ≠ [] ∧
      MagicBlocks.OnWord letters ((r.slProgram d).word p) :=
  Record.sl_progOn hrun d (wordClosed_ne_on letters) fun p hp => ⟨hrun.wordsNonempty p hp, hon p hp⟩

theorem sl_program_ext (hrun : RunInv K r) (d : ℕ) : ∃ more, r.slProgram d = r.program ++ more := by
  obtain ⟨m₀, e₀⟩ := (Record.sb_sLL_spec hrun d).1
  obtain ⟨a, ea⟩ := (Record.sl_norm_x hrun d shadedKit₀ false).grow
  obtain ⟨b, eb⟩ := (Record.sl_norm_y hrun d shadedKit₀ false).grow
  exact ⟨m₀ ++ a ++ b, by unfold Record.slProgram; rw [eb, ea]; simp [e₀]⟩

theorem readoutWords_ext {Ks : StrandKit} {t : RTree} {ws more : WordProgram} (hB : Backward ws) (nm' : Naming)
    (h : ∀ o ∈ t.readoutLeaves, o.2.2.1 < ws.length ∧ ReadoutOk Ks ws o) : t.ReadoutWords Ks (ws ++ more) nm' :=
  RTree.readoutWords_of_ok nm' t fun o ho => (h o ho).2.append more hB (h o ho).1

/-- The legs of the state's closed tree are distinct. -/
theorem bl_closed_legs_nodup {S₀ : OState D} (inv : StateInv Kt letters decs PM S₀) {pl : BBPlan D} {s : Bool}
    (bl : BLBase S₀ pl s) (fresh : BBFresh Kt S₀ pl) : ((pl.blT s).legs ++ (S₀.blG pl Kt s).legs).Nodup := by
  rw [bl.legs_closed inv fresh]
  have h := bl.blKc_nodup inv fresh
  unfold OState.blKc at h
  refine (List.Perm.nodup_iff ?_).mp h
  simp only [List.append_assoc]
  refine List.Perm.append_left _ ?_
  exact List.perm_append_comm.trans (List.Perm.append_left _ (List.reverse_perm _).symm)

/-! ## The two shores -/

section Sides

variable {Gen : NVal → Prop} {test : Bool × RTree × WordProgram → Option ℕ} {scale : ℕ → ℕ}

/-- **The box of the closed tree of the leaf on the shore `L`, with its cups.** -/
theorem sl_leaf_box_false (laws : KitLaws Kt letters decs)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) Gen)
    (hT : DetachedTestSpec K Kt letters decs test scale) (hBF : DetachedBoxForm K Kt letters decs test scale)
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r)
    (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p))
    {ds : List D} (hp : st.pieces = [.face ds]) {c y : D} (spot : LiftSpot st ds c)
    (ha : Applies r .shadedLeaf (e y).val) (hside : r.graph.slSide (e y).val = false)
    (S₀ : OState D) (pl : BBPlan D) (e₀ : D) (hS : S₀.S = st.S) (hfr : S₀.fringes = st.fringes)
    (hbl : S₀.black = st.black) (he₁ : (e pl.e₁).val = r.graph.sbE₁ (e y).val)
    (hsh : st.C.shore pl.e₁ = false)
    (hw : (st.liftAt c).bbVX e₀ = ⟨S₀.bbRe₂ pl, [pl.e₁], pl.Tx⟩) (inv : StateInv Kt letters decs PM S₀)
    (hmem : (⟨S₀.bbRe₂ pl, [pl.e₁], pl.Tx⟩ : VRec D) ∈ S₀.verts) (bl : BLBase S₀ pl false)
    (hmk : ¬ S₀.markedP (S₀.blU pl false)) (fresh : BBFresh Kt S₀ pl) {N : ℕ}
    (hN : test (false, r.slLeafTree (e y).val, r.slProgram (e y).val) = some N) (ℓ : ℕ → ℕ)
    (hv : Valid Kt.dim (itemsString (r.slProgram (e y).val) (r.slTu₀ (e y).val).contour)
      ((readingLegs (r.slProgram (e y).val) (slNaming r (e y).val nm pl.zpx pl.zpy pl.zLx pl.zLy)
        (r.slTu₀ (e y).val).ritems).map ℓ)) :
    (slCupVal K.A.dim (r.slProgram (e y).val) (slStubCups (r.slProgram (e y).val) (r.slTu₀ (e y).val)
        (r.slStubs (e y).val)) (slBoxVal K ops scale (r.slLeafTree (e y).val) (r.slProgram (e y).val) N)).f
      ((readingLegs (r.slProgram (e y).val) (slNaming r (e y).val nm pl.zpx pl.zpy pl.zLx pl.zLy)
        (r.slTu₀ (e y).val).ritems).map ℓ).reverse [] =
      ∑ q : Fin Kt.q, (pl.blT false).val (Kt.strand false) q.val (fun _ => 0) ℓ *
        (S₀.blG pl Kt false).val (Kt.strand false) q.val (fun _ => 0) ℓ := by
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
  have hval := closed_box_cups laws ops hT hBF r.graph false hBσ hpre.1 hpre.2.1 hpre.2.2
    (Record.sl_tx_nodup hrun sh hc) (sbNaming₀ r d nm pl.zpx pl.zpy pl.zLx pl.zLy) m nm' hnm
    (by rw [← hws]; exact hB) (by rw [← hws]; exact fun p hp => (hne p hp).1)
    (by rw [← hws]; exact fun p hp => (hne p hp).2) (by rw [← hws]; exact hrw)
    (by rw [← hws, ← hlt]; exact hl) (by rw [← hws, ← hlt]; exact hwf) (by rw [← hws, ← hlt]; exact hdc)
    (by rw [← hws, ← hlt]; exact hnd) (by rw [← hws, ← hlt]; exact hN) (r.slStubs d)
    (Record.sl_stubs_filter_x hrun sh) ℓ (by rw [← hws, ← htu]; exact hv)
  simp only at hval
  rw [← hws, ← hlt, ← htu] at hval
  rw [hval]
  obtain ⟨hcv, -⟩ := sl_leaf_closed_false hd hu hrun hp spot ha hside S₀ pl e₀ hS hfr hbl he₁ hw inv hmem bl hmk
    fresh
  unfold closedTreeValue
  exact Finset.sum_congr rfl fun q _ => hcv q.val q.isLt _ _

/-- **The box of the closed tree of the leaf on the shore `R`, with its cups.** -/
theorem sl_leaf_box_true (laws : KitLaws Kt letters decs)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) Gen)
    (hT : DetachedTestSpec K Kt letters decs test scale) (hBF : DetachedBoxForm K Kt letters decs test scale)
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r)
    (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p))
    {ds : List D} (hp : st.pieces = [.face ds]) {c y : D} (spot : LiftSpot st ds c)
    (ha : Applies r .shadedLeaf (e y).val) (hside : r.graph.slSide (e y).val = true)
    (S₀ : OState D) (pl : BBPlan D) (e₀ : D) (hS : S₀.S = st.S) (hfr : S₀.fringes = st.fringes)
    (hbl : S₀.black = st.black) (he₁ : (e pl.e₁).val = r.graph.sbE₁ (e y).val)
    (hsh : st.C.shore pl.e₁ = false)
    (hw : (st.liftAt c).bbVY e₀ = ⟨S₀.bbRe₁ pl, [S₀.bbE₂ pl], pl.Ty⟩) (inv : StateInv Kt letters decs PM S₀)
    (hmem : (⟨S₀.bbRe₁ pl, [S₀.bbE₂ pl], pl.Ty⟩ : VRec D) ∈ S₀.verts) (bl : BLBase S₀ pl true)
    (hmk : ¬ S₀.markedP (S₀.blU pl true)) (fresh : BBFresh Kt S₀ pl) {N : ℕ}
    (hN : test (true, r.slLeafTree (e y).val, r.slProgram (e y).val) = some N) (ℓ : ℕ → ℕ)
    (hv : Valid Kt.dim (itemsString (r.slProgram (e y).val) (r.slTu₀ (e y).val).contour)
      ((readingLegs (r.slProgram (e y).val) (slNaming r (e y).val nm pl.zpx pl.zpy pl.zLx pl.zLy)
        (r.slTu₀ (e y).val).ritems).map ℓ)) :
    (slCupVal K.A.dim (r.slProgram (e y).val) (slStubCups (r.slProgram (e y).val) (r.slTu₀ (e y).val)
        (r.slStubs (e y).val)) (slBoxVal K ops scale (r.slLeafTree (e y).val) (r.slProgram (e y).val) N)).f
      ((readingLegs (r.slProgram (e y).val) (slNaming r (e y).val nm pl.zpx pl.zpy pl.zLx pl.zLy)
        (r.slTu₀ (e y).val).ritems).map ℓ).reverse [] =
      ∑ q : Fin Kt.q, (pl.blT true).val (Kt.strand true) q.val (fun _ => 0) ℓ *
        (S₀.blG pl Kt true).val (Kt.strand true) q.val (fun _ => 0) ℓ := by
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
  have hval := closed_box_cups laws ops hT hBF r.graph true hBσ hpre.1 hpre.2.1 hpre.2.2
    (Record.sl_ty_nodup hrun sh hc) (normNaming (r.slParts d).nx.2.2 (sbNaming₀ r d nm pl.zpx pl.zpy pl.zLx pl.zLy))
    [] nm' hnm
    (by rw [← hws]; exact hB) (by rw [← hws]; exact fun p hp => (hne p hp).1)
    (by rw [← hws]; exact fun p hp => (hne p hp).2) (by rw [← hws]; exact hrw)
    (by rw [← hws, ← hlt]; exact hl) (by rw [← hws, ← hlt]; exact hwf) (by rw [← hws, ← hlt]; exact hdc)
    (by rw [← hws, ← hlt]; exact hnd) (by rw [← hws, ← hlt]; exact hN) (r.slStubs d)
    (Record.sl_stubs_filter_y hrun sh) ℓ (by rw [← hws, ← htu]; exact hv)
  simp only at hval
  rw [← hws, ← hlt, ← htu] at hval
  rw [hval]
  obtain ⟨hcv, -⟩ := sl_leaf_closed_true hd hu hrun hp spot ha hside S₀ pl e₀ hS hfr hbl he₁ hw inv hmem bl hmk
    fresh
  unfold closedTreeValue
  exact Finset.sum_congr rfl fun q _ => hcv q.val q.isLt _ _

end Sides

/-- The closed tree of the leaf has fitting readout leaves on the program after the normal forms. -/
theorem sl_tu₀_fit (hrun : RunInv K r) (d : ℕ) : (r.slTu₀ d).ReadoutsFit (r.slProgram d) := by
  have hx := Record.sl_norm_x hrun d shadedKit₀ false
  have hy := Record.sl_norm_y hrun d shadedKit₀ false
  cases hs : r.graph.slSide d
  · rw [Record.slTu₀_side_false r d hs]
    have hpre := Record.sl_pre_x hrun d
    obtain ⟨a, ea⟩ := hx.grow
    obtain ⟨b, eb⟩ := hy.grow
    have hw : r.slProgram d = (r.sbParts d).sLL.2 ++ (a ++ b) := by
      unfold Record.slProgram; rw [eb, ea, List.append_assoc]
    rw [hw]
    exact RTree.readoutsFit_of_append _ _ (Record.sb_sLL_spec hrun d).2.1 _ hpre.1 hpre.2.2
  · rw [Record.slTu₀_side_true r d hs]
    have hpre := Record.sl_pre_y hrun d
    obtain ⟨b, eb⟩ := hy.grow
    have hw : r.slProgram d = (r.slParts d).nx.2.1.1 ++ b := by unfold Record.slProgram; rw [eb]
    rw [hw]
    exact RTree.readoutsFit_of_append _ _ hx.backward _ hpre.1 hpre.2.2

/-- **The box of the closed tree of the leaf, with the cups of the removed crossings, has the value of the state's
closed tree** (Lemma 14.22, proof of Lemma 14.23): for a valid case of the shaded doubled leaf, on the program after
the normal forms and under the naming after the move, the legs of the contour of the closed tree of the leaf before
its normal form are those of the root tree `blT` of the leaf and of its graft `blG` in the state; and the box of the
closed tree in normal form on the wire `N` that the box test returns, with the cups `slStubCups` of the removed
crossings, has at these legs labelled by `ℓ`, read in the opposite order, when they read the string of the contour,
the sum over the colour of the root of `blT` times `blG`. -/
theorem SLCase.Valid.leaf_box_value {c y : D} {k : SLCase D} (h : SLCase.Valid Kt st c y k)
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r)
    {ds : List D} (hp : st.pieces = [.face ds]) (spot : LiftSpot st ds c) (hb : st.C.faceColour y = true)
    (move : LeafAt st.S st.OuterP (fun _ => False) y) (hcd : ¬ st.S.left.SameCycle c y)
    (ha : Applies r .shadedLeaf (e y).val) (laws : KitLaws Kt letters decs)
    (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p))
    {Gen : NVal → Prop} (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) Gen)
    {test : Bool × RTree × WordProgram → Option ℕ} {scale : ℕ → ℕ}
    (hT : DetachedTestSpec K Kt letters decs test scale) (hBF : DetachedBoxForm K Kt letters decs test scale)
    {N : ℕ} (hN : test (r.graph.slSide (e y).val, r.slLeafTree (e y).val, r.slProgram (e y).val) = some N)
    (ℓ : ℕ → ℕ)
    (hv : Valid Kt.dim (itemsString (r.slProgram (e y).val) (r.slTu₀ (e y).val).contour)
      ((readingLegs (r.slProgram (e y).val) (slNaming r (e y).val nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)
        (r.slTu₀ (e y).val).ritems).map ℓ)) :
    readingLegs (r.slProgram (e y).val) (slNaming r (e y).val nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)
        (r.slTu₀ (e y).val).ritems = (k.pl.blT k.s).legs ++ (k.S₀.blG k.pl Kt k.s).legs ∧
    (slCupVal K.A.dim (r.slProgram (e y).val) (slStubCups (r.slProgram (e y).val) (r.slTu₀ (e y).val)
        (r.slStubs (e y).val)) (slBoxVal K ops scale (r.slLeafTree (e y).val) (r.slProgram (e y).val) N)).f
      ((readingLegs (r.slProgram (e y).val) (slNaming r (e y).val nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)
        (r.slTu₀ (e y).val).ritems).map ℓ).reverse [] =
      ∑ q : Fin Kt.q, (k.pl.blT k.s).val (Kt.strand k.s) q.val (fun _ => 0) ℓ *
        (k.S₀.blG k.pl Kt k.s).val (Kt.strand k.s) q.val (fun _ => 0) ℓ := by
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
    exact sl_leaf_box_false laws ops hT hBF hd hu hrun hon hp spot ha hside ((st.liftAt c).blNorm y false) pl _ rfl rfl rfl he1 hsh hw inv
      (by rw [dat.verts]; exact List.mem_cons_self) dat.toBDCore.toBL move₁.2.1 fresh hN ℓ hv
  | lxo pl he fresh move₁ dat w L hWo =>
    have hv' : ((st.liftAt c).blNorm y false).verts = (st.liftAt c).bbVX (blE (st.liftAt c).S y false) ::
        (st.liftAt c).bbVY (blE (st.liftAt c).S y false) :: (st.liftAt c).bbVRest₂ (blE (st.liftAt c).S y false) := rfl
    have hw := (List.cons.inj (hv'.symm.trans dat.verts)).1
    exact sl_leaf_box_false laws ops hT hBF hd hu hrun hon hp spot ha hside ((st.liftAt c).blNorm y false) pl _ rfl rfl rfl he1 hsh hw inv
      (by rw [dat.verts]; exact List.mem_cons_self) dat.toBL move₁.2.1 fresh hN ℓ hv
  | ly pl he fresh move₁ dat =>
    have hv' : ((st.liftAt c).blNorm y true).verts = (st.liftAt c).bbVX (blE (st.liftAt c).S y true) ::
        (st.liftAt c).bbVY (blE (st.liftAt c).S y true) :: (st.liftAt c).bbVRest₂ (blE (st.liftAt c).S y true) := rfl
    have hw := (List.cons.inj (List.cons.inj (hv'.symm.trans dat.verts)).2).1
    exact sl_leaf_box_true laws ops hT hBF hd hu hrun hon hp spot ha hside ((st.liftAt c).blNorm y true) pl _ rfl rfl rfl he1 hsh hw inv
      (by rw [dat.verts]; exact List.mem_cons_of_mem _ List.mem_cons_self) dat.toLYCore.toBL move₁.2.1 fresh hN ℓ hv
  | lyo pl he fresh move₁ dat w L hWo =>
    have hv' : ((st.liftAt c).blNorm y true).verts = (st.liftAt c).bbVX (blE (st.liftAt c).S y true) ::
        (st.liftAt c).bbVY (blE (st.liftAt c).S y true) :: (st.liftAt c).bbVRest₂ (blE (st.liftAt c).S y true) := rfl
    have hw := (List.cons.inj (List.cons.inj (hv'.symm.trans dat.verts)).2).1
    exact sl_leaf_box_true laws ops hT hBF hd hu hrun hon hp spot ha hside ((st.liftAt c).blNorm y true) pl _ rfl rfl rfl he1 hsh hw inv
      (by rw [dat.verts]; exact List.mem_cons_of_mem _ List.mem_cons_self) dat.toBL move₁.2.1 fresh hN ℓ hv
  | lyd pl he fresh move₁ dat =>
    have hv' : ((st.liftAt c).blNorm y true).verts = (st.liftAt c).bbVX (blE (st.liftAt c).S y true) ::
        (st.liftAt c).bbVY (blE (st.liftAt c).S y true) :: (st.liftAt c).bbVRest₂ (blE (st.liftAt c).S y true) := rfl
    have hw := (List.cons.inj (List.cons.inj (hv'.symm.trans dat.verts)).2).1
    exact sl_leaf_box_true laws ops hT hBF hd hu hrun hon hp spot ha hside ((st.liftAt c).blNorm y true) pl _ rfl rfl rfl he1 hsh hw inv
      (by rw [dat.verts]; exact List.mem_cons_of_mem _ List.mem_cons_self) dat.toBL move₁.2.1 fresh hN ℓ hv

end SymPlGH.Paper.Section14Record
