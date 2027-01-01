module

public import SymPlGH.Paper.Section14RecordMoveShadedFacesCornersLegs
public import SymPlGH.Paper.Section14RecordMoveShadedFacesMergedValue
public import SymPlGH.Paper.Section14RecordMoveShadedCornersCases

/-!
# The value of the merged face after the shaded bigon with an opposite face outer (proof of Lemma 14.23)

When the first (or the second) face across the black bigon is the outer face, the merged face after the shaded bigon
is the outer face of the state after the move. Its legs are the legs left by the closings of the removed crossings on
the merged reading before the normal forms, and at every labelling valid on them its outer content is the content of
the closings of the record after the move (`sb_out₁_merged_value`, `sb_out₂_merged_value`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

/-! ## The merged face of the stripped state -/

section Reading

variable {D : Type} [Fintype D] [DecidableEq D] {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}

/-- **The legs of the merged face after the black bigon with the first opposite face outer**, the marks stripped. -/
theorem SBCase.out₁_reading {S₀ : OState D} (inv : StateInv Kt letters decs PM S₀) {pl : BBPlan D}
    (dat : BBOut₁ S₀ pl) (move₁ : BigonAt S₀.S S₀.OuterP pl.e₁) (fresh : BBFresh Kt S₀ pl) (om : List ℕ → ℂ) :
    itemLegs ((SBCase.next Kt ⟨S₀, pl, move₁, pl.restW, S₀.bbPieces₁ pl, om⟩).strip.frame.dc.reading
          (pullList (move₁.cut S₀.C).flag (pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂))) =
      S₀.bbA₂ pl ++ intervalLegs (S₀.bbJ pl) ++ pl.zpy ++ pl.zLy.reverse ++ S₀.bbA₁ pl ++
        intervalLegs (S₀.bbI pl) ++ pl.zLx ++ pl.zpx.reverse ++ itemLegs (S₀.seg (S₀.bbH₂ pl)) := by
  have hread : (SBCase.next Kt ⟨S₀, pl, move₁, pl.restW, S₀.bbPieces₁ pl, om⟩).strip.frame.dc.reading
        (pullList (move₁.cut S₀.C).flag (pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂)) =
      ((S₀.bbDeco pl Kt).reading (pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂)).filter notMark := by
    show ((SBCase.next Kt _).deco.stripSeg).reading _ = _
    rw [Deco.stripSeg_reading]
    congr 1
    show (S₀.onCut (move₁.cut S₀.C) (S₀.bbDataG pl Kt (move₁.cut S₀.C) _ _ _)).deco.reading _ = _
    rw [OState.onCut_reading _ _ _ rfl, pullList_map_of_surv _ fun x hx => dat.surv_merged inv move₁ hx]
    rfl
  rw [hread, itemLegs_filter_notMark, (dat.readings inv move₁).2.2]
  have hy := dat.toBBCore.toBase.yg_legs inv fresh
  have hx := fresh.xg_legs
  rw [CTree.legs_eq_items] at hy hx
  simp only [Decision.Even.Open.itemLegs_append, OState.bbA₁, OState.bbA₂]
  rw [show itemLegs (S₀.bbYg pl Kt).items = _ from hy, show itemLegs (S₀.bbXg pl Kt).items = _ from hx]
  simp only [List.append_assoc]

/-- **The legs of the merged face after the black bigon with the second opposite face outer**, the marks stripped. -/
theorem SBCase.out₂_reading {S₀ : OState D} (inv : StateInv Kt letters decs PM S₀) {pl : BBPlan D}
    (dat : BBOut₂ S₀ pl) (move₁ : BigonAt S₀.S S₀.OuterP pl.e₁) (fresh : BBFresh Kt S₀ pl) (om : List ℕ → ℂ) :
    itemLegs ((SBCase.next Kt ⟨S₀, pl, move₁, pl.restW, S₀.bbPieces₂ pl, om⟩).strip.frame.dc.reading
          (pullList (move₁.cut S₀.C).flag (pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂))) =
      S₀.bbA₂ pl ++ intervalLegs (S₀.bbJ pl) ++ pl.zpy ++ pl.zLy.reverse ++ S₀.bbA₁ pl ++
        intervalLegs (S₀.bbI pl) ++ pl.zLx ++ pl.zpx.reverse ++ itemLegs (S₀.seg (S₀.bbH₂ pl)) := by
  have hread : (SBCase.next Kt ⟨S₀, pl, move₁, pl.restW, S₀.bbPieces₂ pl, om⟩).strip.frame.dc.reading
        (pullList (move₁.cut S₀.C).flag (pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂)) =
      ((S₀.bbDeco pl Kt).reading (pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂)).filter notMark := by
    show ((SBCase.next Kt _).deco.stripSeg).reading _ = _
    rw [Deco.stripSeg_reading]
    congr 1
    show (S₀.onCut (move₁.cut S₀.C) (S₀.bbDataG pl Kt (move₁.cut S₀.C) _ _ _)).deco.reading _ = _
    rw [OState.onCut_reading _ _ _ rfl, pullList_map_of_surv _ fun x hx => dat.surv_merged inv move₁ hx]
    rfl
  rw [hread, itemLegs_filter_notMark, (dat.readings inv move₁).2.2]
  have hy := dat.toBBCore.toBase.yg_legs inv fresh
  have hx := fresh.xg_legs
  rw [CTree.legs_eq_items] at hy hx
  simp only [Decision.Even.Open.itemLegs_append, OState.bbA₁, OState.bbA₂]
  rw [show itemLegs (S₀.bbYg pl Kt).items = _ from hy, show itemLegs (S₀.bbXg pl Kt).items = _ from hx]
  simp only [List.append_assoc]

end Reading

/-! ## The cleaning inputs with an opposite face outer -/

section Clean

variable {D : Type} [Fintype D] [DecidableEq D] {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}

/-- **No fringe tree along a black face after the black bigon is or holds a ghost**, the normal form of the lift of a
clean state with either opposite face outer. -/
theorem SBCase.fringes_ghostFree_of {st : OState D} (hc : st.Clean) {c e₀ : D} (k : SBCase D)
    (hfx : k.S₀.fringes = st.fringes) (hb : k.S₀.blacks = (st.liftAt c).bbBlacksN e₀) (hcore : BBCore k.S₀ k.pl) :
    ∀ e ∈ (k.next Kt).strip.blacks.flatten, ∀ f ∈ (k.next Kt).strip.fringes e,
      f.2.hasGhost = false ∧ notGhostF f = true := by
  refine SBCase.fringes_ghostFree k hcore fun x hx => ?_
  rw [hfx]
  refine hc.1.2 x ?_
  rw [hb] at hx
  obtain ⟨L, hL, hxL⟩ := List.mem_flatten.mp hx
  rcases List.mem_cons.mp hL with rfl | hL
  · have hxL' := List.mem_rotate.mp hxL
    unfold OState.bbBface at hxL'
    by_cases hne : pick ((st.liftAt c).bbRerooted e₀).blacks (listHas e₀) [] = []
    · rw [hne] at hxL'; simp at hxL'
    · exact List.mem_flatten.mpr ⟨_, pick_mem_of_ne hne, hxL'⟩
  · exact List.mem_flatten.mpr ⟨L, (List.mem_filter.mp hL).1, hxL⟩

/-- **The other records after the black bigon of the lift of a clean state, the marks stripped, have legless
ghosts**, with either opposite face outer. -/
theorem SBCase.rest_legless_of {st : OState D} (hu : UInv Kt letters decs PM st) (hc : st.Clean) {c e₀ : D}
    (hcw : st.black c = false) (k : SBCase D) (hcore : BBCore ((st.liftAt c).bbNorm e₀) k.pl) :
    ∀ v ∈ k.pl.restV.filterMap (VRec.pullTo (k.move₁.cut k.S₀.C).flag), v.tree.stripMarks.LeglessGhosts := by
  intro v hv
  obtain ⟨v₀, hv₀, hpull⟩ := List.mem_filterMap.mp hv
  rw [VRec.pullTo_tree hpull]
  obtain ⟨u, hu', rfl⟩ := bbNorm_rest_lifted hu hcore v₀ hv₀
  exact lifted_strip_legless hu hc hcw hu'

end Clean

/-! ## The first opposite face outer -/

section Out₁

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c : D}

/-- **The case of the shaded bigon with the first opposite face outer.** -/
abbrev sbOut₁Case (S₀ : OState D) (pl : BBPlan D) (move₁ : BigonAt S₀.S S₀.OuterP pl.e₁) (p : ℕ) : SBCase D :=
  ⟨S₀, pl, move₁, pl.restW, S₀.bbPieces₁ pl, S₀.bbOuterMap₁ pl p⟩

/-- **The merged face after the shaded bigon with the first opposite face outer** is the outer face of the state
after the move: its one face piece lists the merged darts; its legs are the legs left by the closings of the removed
crossings on the merged reading before the normal forms; and at every labelling valid on them its outer map is the
content of the closings of the record after the move. -/
theorem sb_out₁_merged_value (laws : KitLaws Kt letters decs) (hK : K.DetachedLocal)
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hc : st.Clean)
    (hp : st.pieces = [.face ds]) (spot : LiftSpot st ds c) (hI : RunInv K r) (hs : StageInv K letters r) {d : ℕ}
    {e₀ : D} (hb : st.C.faceColour e₀ = true)
    (hout₁ : st.OuterP (st.S.right e₀))
    (hout₂ : ¬ st.OuterP (st.S.right (SymPlGH.Decision.Even.Open.facePerm st.S e₀))) {pl : BBPlan D}
    (move₁ : BigonAt ((st.liftAt c).bbNormO₁ e₀).S ((st.liftAt c).bbNormO₁ e₀).OuterP pl.e₁)
    (dat : BBOut₁ ((st.liftAt c).bbNormO₁ e₀) pl) (inv₁ : StateInv Kt letters decs PM ((st.liftAt c).bbNormO₁ e₀))
    (fresh : BBFresh Kt ((st.liftAt c).bbNormO₁ e₀) pl) (A B : List SymPlGH.Decision.Even.Open.Item)
    (ho : ((st.liftAt c).bbNormO₁ e₀).frame.outerReading = A ++ B)
    (ho' : (((st.liftAt c).bbNormO₁ e₀).frameD (move₁.cut ((st.liftAt c).bbNormO₁ e₀).C)
      (((st.liftAt c).bbNormO₁ e₀).bbDataG pl Kt (move₁.cut ((st.liftAt c).bbNormO₁ e₀).C) pl.restW
        (((st.liftAt c).bbNormO₁ e₀).bbPieces₁ pl)
        (((st.liftAt c).bbNormO₁ e₀).bbOuterMap₁ pl (itemLegs A).length))).outerReading =
      A ++ (((st.liftAt c).bbNormO₁ e₀).bbBlk₁ pl).map Sum.inl ++ B)
    (he : pl.e₁ = e₀) (he₀ : (e e₀).val = r.graph.sbE₁ d)
    (hnd : (((st.liftAt c).bbNorm e₀).bbA₂ pl ++ intervalLegs (((st.liftAt c).bbNorm e₀).bbJ pl) ++ pl.zpy ++
      pl.zLy.reverse ++ ((st.liftAt c).bbNorm e₀).bbA₁ pl ++ intervalLegs (((st.liftAt c).bbNorm e₀).bbI pl) ++
      pl.zLx ++ pl.zpx.reverse ++ itemLegs (((st.liftAt c).bbNorm e₀).seg (((st.liftAt c).bbNorm e₀).bbH₂ pl))).Nodup)
    (hS : SBShape r d) (hFS : SBFaceShape r d)
    (hR₁ : r.graph.R (r.graph.sbQ d) = r.graph.sbE₁ d) (hR₂ : r.graph.R (r.graph.sbP d) = r.graph.sbE₂ d)
    (hblk : ∀ i (hi : i < (NormStep.stubs (r.sbParts d).steps).length),
      CloseBlock (NormStep.stubs (r.sbParts d).steps)[i]
        (((NormStep.stubs (r.sbParts d).steps).take i).map Prod.fst) (r.sbReading₀ d))
    (k : SBCase D) (hk : k = sbOut₁Case ((st.liftAt c).bbNormO₁ e₀) pl move₁ (itemLegs A).length)
    (H : SBGraftIn Kt r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy (k.S₀.bbJ k.pl) (k.S₀.bbI k.pl))
    (X₀ Y₀ : CTree)
    (hX : CTree.Merged ((r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2.toCTree r.program nm) X₀.clean)
    (hY : CTree.Merged ((r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2.toCTree r.program nm) Y₀.clean)
    (hdisX : ∀ x ∈ ((r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2.toCTree r.program nm).legs,
      x ∉ stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I))
    (hdisY : ∀ x ∈ ((r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2.toCTree r.program nm).legs,
      x ∉ stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I))
    (hrootX : (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).1 ≠
        r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d)) →
      r.graph.sbCname (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d))) ∈
        (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2.cornerNames)
    (hrootY : (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).1 ≠
        r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d)) →
      r.graph.sbCname (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d))) ∈
        (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2.cornerNames)
    (hTx : k.pl.Tx.stripMarks.clean = (sbAx r.graph X₀ (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil))
      (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d)))).clean)
    (hTy : k.pl.Ty.stripMarks.clean = (sbAx r.graph Y₀ (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil))
      (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d)))).clean)
    (hcP : k.S₀.cname (k.S₀.bbRe₂ k.pl) = r.graph.sbCname (r.graph.sbP d))
    (hcQ : k.S₀.cname (k.S₀.bbRe₁ k.pl) = r.graph.sbCname (r.graph.sbQ d))
    (hmP : r.graph.sbCname (r.graph.sbP d) ≠ markOne ∧ r.graph.sbCname (r.graph.sbP d) ≠ markTwo)
    (hmQ : r.graph.sbCname (r.graph.sbQ d) ≠ markOne ∧ r.graph.sbCname (r.graph.sbQ d) ≠ markTwo)
    (hgX : markOne ∉ (k.S₀.bbXg k.pl Kt).leaves ∧ markTwo ∉ (k.S₀.bbXg k.pl Kt).leaves)
    (hgY : markOne ∉ (k.S₀.bbYg k.pl Kt).leaves ∧ markTwo ∉ (k.S₀.bbYg k.pl Kt).leaves)
    {a b : VRec k.Dart} (hpx : (k.S₀.bbX' k.pl Kt).pullTo (k.move₁.cut k.S₀.C).flag = some a)
    (hpy : (k.S₀.bbY' k.pl Kt).pullTo (k.move₁.cut k.S₀.C).flag = some b) :
    (k.final Kt).pieces = [.face (pullList (k.move₁.cut k.S₀.C).flag (pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂))] ∧
      itemLegs ((k.final Kt).deco.reading (pullList (k.move₁.cut k.S₀.C).flag (pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂))) =
        readingLegs (r.sb d).program (sbNaming r d nm pl.zpx pl.zpy pl.zLx pl.zLy) (r.sbCl d).2.1 ∧
      ∀ ℓ : ℕ → ℕ, (∀ n ∈ readingLegs (r.sb d).program (sbNaming r d nm pl.zpx pl.zpy pl.zLx pl.zLy) (r.sbCl d).2.1,
          ℓ n < K.A.dim (st.ltr n).1) →
        (k.final Kt).outerMap ((itemLegs (k.final Kt).frame.outerReading).map ℓ) =
          (nodeValue K (r.sb d) (r.sbCl d).2.2).f
            ((readingLegs (r.sb d).program (sbNaming r d nm pl.zpx pl.zpy pl.zLx pl.zLy) (r.sbCl d).2.1).map ℓ) [] := by
  subst hk
  set S₁ := (st.liftAt c).bbNormO₁ e₀ with hS₁
  set S₀ := (st.liftAt c).bbNorm e₀ with hS₀
  set k := sbOut₁Case S₁ pl move₁ (itemLegs A).length with hkdef
  set sbN := sbNaming r d nm pl.zpx pl.zpy pl.zLx pl.zLy with hsbN
  set Lm := pullList (move₁.cut S₁.C).flag (pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂) with hLm
  have C : SbCorners K r nm e st c e₀ pl := SbCorners.of_out₁ hd hu hp dat inv₁ he
  -- the pieces
  have hp₁ : S₁.pieces = st.pieces.map (Piece.rotateBy (bbTurn (st.liftAt c).S e₀)) := rfl
  rw [hp, pieces_rotateBy_face] at hp₁
  have hW₁ : ds.drop (bbTurn (st.liftAt c).S e₀ ds) ++ ds.take (bbTurn (st.liftAt c).S e₀ ds) =
      pl.w₁ :: pl.L₁ ++ [S₁.bbRe₁ pl] := by
    have := dat.piece
    rw [hp₁, List.mem_singleton, Piece.face.injEq] at this
    exact this.symm
  have hP : (k.next Kt).strip.pieces = [.face Lm] := by
    show (S₁.bbPieces₁ pl).map (Piece.pullTo _) = _
    unfold OState.bbPieces₁
    rw [hp₁, hW₁]
    simp [Piece.replaceFace, Piece.pullTo]
    rfl
  have hPf : (k.final Kt).pieces = [.face Lm] := by
    unfold SBCase.final
    rw [dropGhosts_pieces, wrapRoot_pieces, dropGhosts_pieces]
    exact hP
  obtain ⟨hU, -⟩ := bb_out₁_unmarked hu hp spot laws hb hout₁ hout₂ dat fresh move₁ ho ho'
  obtain ⟨ds', hps, hFV⟩ := SBCase.outer₁_final hu hp spot laws hb pl move₁ hout₁ hout₂ dat fresh A B ho ho'
    (fun _ => 0)
  have hds' : ds' = Lm := by
    have := hps.symm.trans hP
    simpa using this
  subst hds'
  -- the readings of the two faces across the bigon
  have hr₁ : itemLegs (st.deco.reading (pl.w₁ :: pl.L₁ ++ [S₀.bbRe₁ pl])) = intervalLegs (S₀.bbI pl) ++ S₀.bbA₁ pl := by
    rw [← itemLegs_liftAt_reading st c]
    show itemLegs (S₁.deco.reading (pl.w₁ :: pl.L₁ ++ [S₁.bbRe₁ pl])) = _
    rw [(dat.readings inv₁ move₁).1]
    simp only [Decision.Even.Open.itemLegs_append, itemLegs_map_inl, OState.bbA₁]
    rfl
  have hr₂ : itemLegs (st.deco.reading (pl.w₂ :: pl.L₂ ++ [S₀.bbRe₂ pl])) =
      intervalLegs (S₀.bbJ pl) ++ itemLegs (S₀.seg (S₀.bbH₂ pl)) ++ S₀.bbA₂ pl := by
    rw [← itemLegs_liftAt_reading st c]
    show itemLegs (S₁.deco.reading (pl.w₂ :: pl.L₂ ++ [S₁.bbRe₂ pl])) = _
    rw [(dat.readings inv₁ move₁).2.1]
    simp only [Decision.Even.Open.itemLegs_append, itemLegs_map_inl, OState.bbA₂]
    rfl
  have hFr : ∀ x, ∀ F ∈ S₀.fringes x, F.2.legs.map st.ltr = F.2.word (Kt.strand F.1) :=
    fun x F h => (inv₁.fringe_ok x F h).2.2.1.symm
  have fresh₀ : BBFresh Kt S₀ pl := ⟨fresh.len_px, fresh.len_py, fresh.len_Lx, fresh.len_Ly, fresh.nodup,
    fresh.fresh, fresh.letters_px, fresh.letters_py, fresh.letters_Lx, fresh.letters_Ly⟩
  have hyg : (S₀.bbYg pl Kt).legs = intervalLegs (S₀.bbJ pl) ++ pl.zpy ++ pl.zLy.reverse :=
    dat.toBBCore.toBase.yg_legs inv₁ fresh
  have H' : SBGraftIn Kt r d nm pl.zpx pl.zpy pl.zLx pl.zLy (S₀.bbJ pl) (S₀.bbI pl) := H
  obtain ⟨hf₁, hf₂, -, -, -, -, -, -, -, -⟩ := C.faces_legs hd hI hs he₀ hr₁ hr₂
  have h9 := C.reading₀_legs hd hI hs he₀ hr₁ hr₂ fresh₀ hyg H' hf₁ hf₂ hnd
  have hnd₀ : (readingLegs (r.sb d).program sbN (r.sbReading₀ d)).Nodup := by rw [h9]; exact hnd
  have hL := C.reading₀_letters hd hu hI hs he₀ hr₁ hr₂ hFr fresh₀ H' hnd hf₁ hf₂
  have hok := sb_closeOK_of_letters hI hS sbN st.ltr hL hblk
  have hdims := sb_pre_legDims hK hI hFS hR₁ hR₂ sbN st.ltr hL
  have hpre : readingLegs (r.sb d).program sbN (r.sbReading₀ d) = itemLegs ((k.next Kt).strip.deco.reading Lm) :=
    h9.trans (SBCase.out₁_reading inv₁ dat move₁ fresh _).symm
  -- the cleaning inputs
  have hcore₀ : BBCore S₀ pl := ⟨dat.verts, dat.blacks, dat.shoreX⟩
  have hfr := SBCase.fringes_ghostFree_of (Kt := Kt) hc k rfl rfl dat.toBBCore
  have hrest := SBCase.rest_legless_of hu hc spot.white k hcore₀
  have hL₀ : Lm ∈ (k.next Kt).strip.whites.map (·.ds) ++ facePieces (k.next Kt).strip.pieces := by
    rw [hP]; simp [facePieces]
  have hL₁ : Lm ∈ (k.final Kt).whites.map (·.ds) ++ facePieces (k.final Kt).pieces := by
    rw [hPf]; simp [facePieces]
  have hrg : (k.next Kt).strip.frame.ldim Kt = fun m => K.A.dim (st.ltr m).1 := by
    funext m
    show Kt.dim _ = _
    rw [hd.denotes.dim]
    rfl
  -- the old outer face and the absorbed face through the record
  have hd' := hd
  obtain ⟨-, ⟨-, -, -, -, -, -, -, outer, inner, hfaces, ⟨ds₀, hp₀, hmo⟩, -⟩, -⟩ := hd'
  rw [hp] at hp₀
  simp only [List.cons.injEq, Piece.face.injEq, and_true] at hp₀
  subst hp₀
  have hout_mem : outer ∈ r.faces := by rw [hfaces]; exact List.mem_cons_self
  have hQo : r.graph.sbQ d ∈ outer.1 := by
    have hx₁ : S₀.bbRe₁ pl = st.S.right e₀ := by show S₀.S.right pl.e₁ = _; rw [he]; rfl
    have hQ : (e (S₀.bbRe₁ pl)).val = r.graph.sbQ d := by rw [hx₁, hd.2.1.2.1, he₀]; rfl
    rw [← hQ]
    have hmem : S₀.bbRe₁ pl ∈ ds := by
      obtain ⟨j, hj⟩ := drop_append_take_rotate ds (bbTurn (st.liftAt c).S e₀ ds)
      have h1 : S₀.bbRe₁ pl ∈ ds.drop (bbTurn (st.liftAt c).S e₀ ds) ++ ds.take (bbTurn (st.liftAt c).S e₀ ds) := by
        rw [hW₁]; exact List.mem_append_right _ (List.mem_singleton_self _)
      rw [hj] at h1; exact List.mem_rotate.mp h1
    obtain ⟨-, j', t, hds, -, -⟩ := hmo
    rw [hds, List.mem_rotate] at hmem
    exact mem_face_of_dartsOf e hmem
  have hF₁ : r.sbF₁ d = outer := (faceOf_getD hI.facesNodup.1 hout_mem hQo).1
  have hW : S₁.whites = (st.liftAt c).bbW₂ e₀ :: (st.liftAt c).bbWRest₂ e₀ := rfl
  rw [dat.whites] at hW
  simp only [List.cons.injEq] at hW
  obtain ⟨h₂, -⟩ := hW
  have hm₂ : (st.liftAt c).bbW₂ e₀ ∈ (st.liftAt c).bbWRest₁ e₀ := pick_mem_of_ne (by
    show (st.liftAt c).bbW₂ e₀ ≠ _
    rw [← h₂]; exact ne_bbWDflt (by simp))
  rw [← h₂] at hm₂
  obtain ⟨w, hw, j₂, hj₂, hRw⟩ := bbWs_link st c e₀ (List.mem_filter.mp hm₂).1
  obtain ⟨f₂, hf₂', hm₂'⟩ := face_of_white hd hw
  have hF₂ : r.sbF₂ d = f₂ := by
    have hx₂ : S₀.bbRe₂ pl = st.S.right (SymPlGH.Decision.Even.Open.facePerm st.S e₀) := by
      show S₀.S.right (SymPlGH.Decision.Even.Open.facePerm S₀.S pl.e₁) = _; rw [he]; rfl
    have hP' : (e (S₀.bbRe₂ pl)).val = r.graph.sbP d := by
      rw [hx₂, hd.2.1.2.1, sb_enum_face hd.2.1.1 hd.2.1.2.1, he₀]; rfl
    have hmem : S₀.bbRe₂ pl ∈ w.ds := by
      have h1 : S₀.bbRe₂ pl ∈ (pl.w₂ :: pl.L₂ ++ [S₀.bbRe₂ pl]) := List.mem_append_right _ (List.mem_singleton_self _)
      rw [show (pl.w₂ :: pl.L₂ ++ [S₀.bbRe₂ pl]) = w.ds.rotate j₂ from hj₂] at h1
      exact List.mem_rotate.mp h1
    have hPf₂ : r.graph.sbP d ∈ f₂.1 := by
      rw [← hP']; obtain ⟨-, j', t, hds, -, -⟩ := hm₂'; rw [hds, List.mem_rotate] at hmem
      exact mem_face_of_dartsOf e hmem
    exact (faceOf_getD hI.facesNodup.1 hf₂' hPf₂).1
  obtain ⟨hold₁, hold₂⟩ := C.old_legs hd hI hs he₀ hr₁ hr₂
  -- the merged content before the closings is the value of the outer face before the cleaning
  have hF : ∀ ℓ' : ℕ → ℕ, (∀ n ∈ readingLegs (r.sb d).program sbN (r.sbReading₀ d), ℓ' n < K.A.dim (st.ltr n).1) →
      contentMap K (r.sb d) (r.exprs.length + 7) ((readingLegs (r.sb d).program sbN (r.sbReading₀ d)).map ℓ') =
        st.frame.outerVal Kt (fun _ => 0) ℓ' *
          pl.R₂ ((intervalLegs (S₁.bbJ pl) ++ itemLegs (S₁.seg (S₁.bbH₂ pl)) ++ S₁.bbA₂ pl).map ℓ') *
          (joinVal pl.zpx pl.zpy ℓ' * joinVal pl.zLx pl.zLy ℓ') := by
    intro ℓ' hv
    have hv₁ := valid_map_sb (dim := K.A.dim) (ltr := st.ltr) (ℓ := ℓ') fun n hn => hv n (by
      have := hold₁ n hn
      rw [h9]; simp only [List.mem_append] at this ⊢; rcases this with h | h <;> simp [h])
    have hv₂ := valid_map_sb (dim := K.A.dim) (ltr := st.ltr) (ℓ := ℓ') fun n hn => hv n (by
      have := hold₂ n hn
      rw [h9]; simp only [List.mem_append] at this ⊢; rcases this with (h | h) | h <;> simp [h])
    rw [C.pre_value hK hd hI hs he₀ hr₁ hr₂ fresh₀ hyg H' hnd ℓ']
    have c₁ : contentMap K r (r.sbF₁ d).2.2 ((readingLegs r.program nm (Record.faceReading (r.sbF₁ d))).map ℓ') =
        st.frame.outerVal Kt (fun _ => 0) ℓ' := by
      rw [outerVal_of_pieces Kt st hp, labelled_of_faceMatch hmo ℓ' (by rw [← hF₁]; exact hv₁), hF₁]
    have c₂ : contentMap K r (r.sbF₂ d).2.2 ((readingLegs r.program nm (Record.faceReading (r.sbF₂ d))).map ℓ') =
        pl.R₂ ((intervalLegs (S₁.bbJ pl) ++ itemLegs (S₁.seg (S₁.bbH₂ pl)) ++ S₁.bbA₂ pl).map ℓ') := by
      have h1 := hRw ℓ'
      rw [itemLegs_liftAt_reading st c, itemLegs_liftAt_reading st c] at h1
      have h2 : itemLegs (st.deco.reading (pl.w₂ :: pl.L₂ ++ [S₁.bbRe₂ pl])) =
          intervalLegs (S₁.bbJ pl) ++ itemLegs (S₁.seg (S₁.bbH₂ pl)) ++ S₁.bbA₂ pl := hr₂
      simp only at h1
      rw [h2] at h1
      have hv₂' := hv₂
      rw [hF₂] at hv₂' ⊢
      rw [h1]
      exact (labelled_of_faceMatch hm₂' ℓ' hv₂').symm
    rw [c₁, c₂]
    ring
  obtain ⟨hfl, hclL, hV⟩ := sb_merged_value_core hI k hU hP hfr hrest H X₀ Y₀ hX hY hdisX hdisY hrootX hrootY hTx hTy
    hcP hcQ hmP hmQ hgX hgY hpx hpy hL₀ hL₁ hFV st.ltr hrg hok hnd₀ hdims (fun n => by rw [hpre]) hF
  refine ⟨hPf, by rw [hfl, hclL, hpre], fun ℓ hℓ => ?_⟩
  rw [← outerVal_of_pieces Kt _ hPf (fun _ => 0) ℓ]
  exact hV ℓ hℓ

end Out₁

/-! ## The second opposite face outer -/

section Out₂

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c : D}

/-- **The case of the shaded bigon with the second opposite face outer.** -/
abbrev sbOut₂Case (S₀ : OState D) (pl : BBPlan D) (move₁ : BigonAt S₀.S S₀.OuterP pl.e₁) (p : ℕ) : SBCase D :=
  ⟨S₀, pl, move₁, pl.restW, S₀.bbPieces₂ pl, S₀.bbOuterMap₂ pl p⟩

/-- **The merged face after the shaded bigon with the second opposite face outer** is the outer face of the state
after the move: its one face piece lists the merged darts; its legs are the legs left by the closings of the removed
crossings on the merged reading before the normal forms; and at every labelling valid on them its outer map is the
content of the closings of the record after the move. -/
theorem sb_out₂_merged_value (laws : KitLaws Kt letters decs) (hK : K.DetachedLocal)
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hc : st.Clean)
    (hp : st.pieces = [.face ds]) (spot : LiftSpot st ds c) (hI : RunInv K r) (hs : StageInv K letters r) {d : ℕ}
    {e₀ : D} (hb : st.C.faceColour e₀ = true)
    (hout₁ : ¬ st.OuterP (st.S.right e₀))
    (hout₂ : st.OuterP (st.S.right (SymPlGH.Decision.Even.Open.facePerm st.S e₀))) {pl : BBPlan D}
    (move₁ : BigonAt ((st.liftAt c).bbNormO₂ e₀).S ((st.liftAt c).bbNormO₂ e₀).OuterP pl.e₁)
    (dat : BBOut₂ ((st.liftAt c).bbNormO₂ e₀) pl) (inv₁ : StateInv Kt letters decs PM ((st.liftAt c).bbNormO₂ e₀))
    (fresh : BBFresh Kt ((st.liftAt c).bbNormO₂ e₀) pl) (A B : List SymPlGH.Decision.Even.Open.Item)
    (ho : ((st.liftAt c).bbNormO₂ e₀).frame.outerReading = A ++ B)
    (ho' : (((st.liftAt c).bbNormO₂ e₀).frameD (move₁.cut ((st.liftAt c).bbNormO₂ e₀).C)
      (((st.liftAt c).bbNormO₂ e₀).bbDataG pl Kt (move₁.cut ((st.liftAt c).bbNormO₂ e₀).C) pl.restW
        (((st.liftAt c).bbNormO₂ e₀).bbPieces₂ pl)
        (((st.liftAt c).bbNormO₂ e₀).bbOuterMap₂ pl (itemLegs A).length))).outerReading =
      A ++ (((st.liftAt c).bbNormO₂ e₀).bbBlk₂ pl).map Sum.inl ++ B)
    (he : pl.e₁ = e₀) (he₀ : (e e₀).val = r.graph.sbE₁ d)
    (hnd : (((st.liftAt c).bbNorm e₀).bbA₂ pl ++ intervalLegs (((st.liftAt c).bbNorm e₀).bbJ pl) ++ pl.zpy ++
      pl.zLy.reverse ++ ((st.liftAt c).bbNorm e₀).bbA₁ pl ++ intervalLegs (((st.liftAt c).bbNorm e₀).bbI pl) ++
      pl.zLx ++ pl.zpx.reverse ++ itemLegs (((st.liftAt c).bbNorm e₀).seg (((st.liftAt c).bbNorm e₀).bbH₂ pl))).Nodup)
    (hS : SBShape r d) (hFS : SBFaceShape r d)
    (hR₁ : r.graph.R (r.graph.sbQ d) = r.graph.sbE₁ d) (hR₂ : r.graph.R (r.graph.sbP d) = r.graph.sbE₂ d)
    (hblk : ∀ i (hi : i < (NormStep.stubs (r.sbParts d).steps).length),
      CloseBlock (NormStep.stubs (r.sbParts d).steps)[i]
        (((NormStep.stubs (r.sbParts d).steps).take i).map Prod.fst) (r.sbReading₀ d))
    (k : SBCase D) (hk : k = sbOut₂Case ((st.liftAt c).bbNormO₂ e₀) pl move₁ (itemLegs A).length)
    (H : SBGraftIn Kt r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy (k.S₀.bbJ k.pl) (k.S₀.bbI k.pl))
    (X₀ Y₀ : CTree)
    (hX : CTree.Merged ((r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2.toCTree r.program nm) X₀.clean)
    (hY : CTree.Merged ((r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2.toCTree r.program nm) Y₀.clean)
    (hdisX : ∀ x ∈ ((r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2.toCTree r.program nm).legs,
      x ∉ stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I))
    (hdisY : ∀ x ∈ ((r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2.toCTree r.program nm).legs,
      x ∉ stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I))
    (hrootX : (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).1 ≠
        r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d)) →
      r.graph.sbCname (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d))) ∈
        (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2.cornerNames)
    (hrootY : (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).1 ≠
        r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d)) →
      r.graph.sbCname (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d))) ∈
        (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2.cornerNames)
    (hTx : k.pl.Tx.stripMarks.clean = (sbAx r.graph X₀ (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil))
      (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d)))).clean)
    (hTy : k.pl.Ty.stripMarks.clean = (sbAx r.graph Y₀ (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil))
      (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d)))).clean)
    (hcP : k.S₀.cname (k.S₀.bbRe₂ k.pl) = r.graph.sbCname (r.graph.sbP d))
    (hcQ : k.S₀.cname (k.S₀.bbRe₁ k.pl) = r.graph.sbCname (r.graph.sbQ d))
    (hmP : r.graph.sbCname (r.graph.sbP d) ≠ markOne ∧ r.graph.sbCname (r.graph.sbP d) ≠ markTwo)
    (hmQ : r.graph.sbCname (r.graph.sbQ d) ≠ markOne ∧ r.graph.sbCname (r.graph.sbQ d) ≠ markTwo)
    (hgX : markOne ∉ (k.S₀.bbXg k.pl Kt).leaves ∧ markTwo ∉ (k.S₀.bbXg k.pl Kt).leaves)
    (hgY : markOne ∉ (k.S₀.bbYg k.pl Kt).leaves ∧ markTwo ∉ (k.S₀.bbYg k.pl Kt).leaves)
    {a b : VRec k.Dart} (hpx : (k.S₀.bbX' k.pl Kt).pullTo (k.move₁.cut k.S₀.C).flag = some a)
    (hpy : (k.S₀.bbY' k.pl Kt).pullTo (k.move₁.cut k.S₀.C).flag = some b) :
    (k.final Kt).pieces = [.face (pullList (k.move₁.cut k.S₀.C).flag (pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂))] ∧
      itemLegs ((k.final Kt).deco.reading (pullList (k.move₁.cut k.S₀.C).flag (pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂))) =
        readingLegs (r.sb d).program (sbNaming r d nm pl.zpx pl.zpy pl.zLx pl.zLy) (r.sbCl d).2.1 ∧
      ∀ ℓ : ℕ → ℕ, (∀ n ∈ readingLegs (r.sb d).program (sbNaming r d nm pl.zpx pl.zpy pl.zLx pl.zLy) (r.sbCl d).2.1,
          ℓ n < K.A.dim (st.ltr n).1) →
        (k.final Kt).outerMap ((itemLegs (k.final Kt).frame.outerReading).map ℓ) =
          (nodeValue K (r.sb d) (r.sbCl d).2.2).f
            ((readingLegs (r.sb d).program (sbNaming r d nm pl.zpx pl.zpy pl.zLx pl.zLy) (r.sbCl d).2.1).map ℓ) [] := by
  subst hk
  set S₁ := (st.liftAt c).bbNormO₂ e₀ with hS₁
  set S₀ := (st.liftAt c).bbNorm e₀ with hS₀
  set k := sbOut₂Case S₁ pl move₁ (itemLegs A).length with hkdef
  set sbN := sbNaming r d nm pl.zpx pl.zpy pl.zLx pl.zLy with hsbN
  set Lm := pullList (move₁.cut S₁.C).flag (pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂) with hLm
  have C : SbCorners K r nm e st c e₀ pl := SbCorners.of_out₂ hd hu hp dat inv₁ he
  -- the pieces
  have hp₁ : S₁.pieces = st.pieces.map (Piece.rotateBy (bbTurn (st.liftAt c).S e₀)) := rfl
  rw [hp, pieces_rotateBy_face] at hp₁
  have hW₁ : ds.drop (bbTurn (st.liftAt c).S e₀ ds) ++ ds.take (bbTurn (st.liftAt c).S e₀ ds) =
      pl.w₂ :: pl.L₂ ++ [S₁.bbRe₂ pl] := by
    have := dat.piece
    rw [hp₁, List.mem_singleton, Piece.face.injEq] at this
    exact this.symm
  have hP : (k.next Kt).strip.pieces = [.face Lm] := by
    show (S₁.bbPieces₂ pl).map (Piece.pullTo _) = _
    unfold OState.bbPieces₂
    rw [hp₁, hW₁]
    simp [Piece.replaceFace, Piece.pullTo]
    rfl
  have hPf : (k.final Kt).pieces = [.face Lm] := by
    unfold SBCase.final
    rw [dropGhosts_pieces, wrapRoot_pieces, dropGhosts_pieces]
    exact hP
  obtain ⟨hU, -⟩ := bb_out₂_unmarked hu hp spot laws hb hout₁ hout₂ dat fresh move₁ ho ho'
  obtain ⟨ds', hps, hFV⟩ := SBCase.outer₂_final hu hp spot laws hb pl move₁ hout₁ hout₂ dat fresh A B ho ho'
    (fun _ => 0)
  have hds' : ds' = Lm := by
    have := hps.symm.trans hP
    simpa using this
  subst hds'
  -- the readings of the two faces across the bigon
  have hr₁ : itemLegs (st.deco.reading (pl.w₁ :: pl.L₁ ++ [S₀.bbRe₁ pl])) = intervalLegs (S₀.bbI pl) ++ S₀.bbA₁ pl := by
    rw [← itemLegs_liftAt_reading st c]
    show itemLegs (S₁.deco.reading (pl.w₁ :: pl.L₁ ++ [S₁.bbRe₁ pl])) = _
    rw [(dat.readings inv₁ move₁).1]
    simp only [Decision.Even.Open.itemLegs_append, itemLegs_map_inl, OState.bbA₁]
    rfl
  have hr₂ : itemLegs (st.deco.reading (pl.w₂ :: pl.L₂ ++ [S₀.bbRe₂ pl])) =
      intervalLegs (S₀.bbJ pl) ++ itemLegs (S₀.seg (S₀.bbH₂ pl)) ++ S₀.bbA₂ pl := by
    rw [← itemLegs_liftAt_reading st c]
    show itemLegs (S₁.deco.reading (pl.w₂ :: pl.L₂ ++ [S₁.bbRe₂ pl])) = _
    rw [(dat.readings inv₁ move₁).2.1]
    simp only [Decision.Even.Open.itemLegs_append, itemLegs_map_inl, OState.bbA₂]
    rfl
  have hFr : ∀ x, ∀ F ∈ S₀.fringes x, F.2.legs.map st.ltr = F.2.word (Kt.strand F.1) :=
    fun x F h => (inv₁.fringe_ok x F h).2.2.1.symm
  have fresh₀ : BBFresh Kt S₀ pl := ⟨fresh.len_px, fresh.len_py, fresh.len_Lx, fresh.len_Ly, fresh.nodup,
    fresh.fresh, fresh.letters_px, fresh.letters_py, fresh.letters_Lx, fresh.letters_Ly⟩
  have hyg : (S₀.bbYg pl Kt).legs = intervalLegs (S₀.bbJ pl) ++ pl.zpy ++ pl.zLy.reverse :=
    dat.toBBCore.toBase.yg_legs inv₁ fresh
  have H' : SBGraftIn Kt r d nm pl.zpx pl.zpy pl.zLx pl.zLy (S₀.bbJ pl) (S₀.bbI pl) := H
  obtain ⟨hf₁, hf₂, -, -, -, -, -, -, -, -⟩ := C.faces_legs hd hI hs he₀ hr₁ hr₂
  have h9 := C.reading₀_legs hd hI hs he₀ hr₁ hr₂ fresh₀ hyg H' hf₁ hf₂ hnd
  have hnd₀ : (readingLegs (r.sb d).program sbN (r.sbReading₀ d)).Nodup := by rw [h9]; exact hnd
  have hL := C.reading₀_letters hd hu hI hs he₀ hr₁ hr₂ hFr fresh₀ H' hnd hf₁ hf₂
  have hok := sb_closeOK_of_letters hI hS sbN st.ltr hL hblk
  have hdims := sb_pre_legDims hK hI hFS hR₁ hR₂ sbN st.ltr hL
  have hpre : readingLegs (r.sb d).program sbN (r.sbReading₀ d) = itemLegs ((k.next Kt).strip.deco.reading Lm) :=
    h9.trans (SBCase.out₂_reading inv₁ dat move₁ fresh _).symm
  -- the cleaning inputs
  have hcore₀ : BBCore S₀ pl := ⟨dat.verts, dat.blacks, dat.shoreX⟩
  have hfr := SBCase.fringes_ghostFree_of (Kt := Kt) hc k rfl rfl dat.toBBCore
  have hrest := SBCase.rest_legless_of hu hc spot.white k hcore₀
  have hL₀ : Lm ∈ (k.next Kt).strip.whites.map (·.ds) ++ facePieces (k.next Kt).strip.pieces := by
    rw [hP]; simp [facePieces]
  have hL₁ : Lm ∈ (k.final Kt).whites.map (·.ds) ++ facePieces (k.final Kt).pieces := by
    rw [hPf]; simp [facePieces]
  have hrg : (k.next Kt).strip.frame.ldim Kt = fun m => K.A.dim (st.ltr m).1 := by
    funext m
    show Kt.dim _ = _
    rw [hd.denotes.dim]
    rfl
  -- the old outer face and the absorbed face through the record
  have hd' := hd
  obtain ⟨-, ⟨-, -, -, -, -, -, -, outer, inner, hfaces, ⟨ds₀, hp₀, hmo⟩, -⟩, -⟩ := hd'
  rw [hp] at hp₀
  simp only [List.cons.injEq, Piece.face.injEq, and_true] at hp₀
  subst hp₀
  have hout_mem : outer ∈ r.faces := by rw [hfaces]; exact List.mem_cons_self
  have hx₂ : S₀.bbRe₂ pl = st.S.right (SymPlGH.Decision.Even.Open.facePerm st.S e₀) := by
    show S₀.S.right (SymPlGH.Decision.Even.Open.facePerm S₀.S pl.e₁) = _; rw [he]; rfl
  have hP' : (e (S₀.bbRe₂ pl)).val = r.graph.sbP d := by
    rw [hx₂, hd.2.1.2.1, sb_enum_face hd.2.1.1 hd.2.1.2.1, he₀]; rfl
  have hPo : r.graph.sbP d ∈ outer.1 := by
    rw [← hP']
    have hmem : S₀.bbRe₂ pl ∈ ds := by
      obtain ⟨j, hj⟩ := drop_append_take_rotate ds (bbTurn (st.liftAt c).S e₀ ds)
      have h1 : S₀.bbRe₂ pl ∈ ds.drop (bbTurn (st.liftAt c).S e₀ ds) ++ ds.take (bbTurn (st.liftAt c).S e₀ ds) := by
        rw [hW₁]; exact List.mem_append_right _ (List.mem_singleton_self _)
      rw [hj] at h1; exact List.mem_rotate.mp h1
    obtain ⟨-, j', t, hds, -, -⟩ := hmo
    rw [hds, List.mem_rotate] at hmem
    exact mem_face_of_dartsOf e hmem
  have hF₂ : r.sbF₂ d = outer := (faceOf_getD hI.facesNodup.1 hout_mem hPo).1
  have hW : S₁.whites = (st.liftAt c).bbW₁ e₀ :: (st.liftAt c).bbWRest₁ e₀ := rfl
  rw [dat.whites] at hW
  simp only [List.cons.injEq] at hW
  obtain ⟨h₁, -⟩ := hW
  have hm₁ : (st.liftAt c).bbW₁ e₀ ∈ (st.liftAt c).bbWs e₀ := pick_mem_of_ne (by
    show (st.liftAt c).bbW₁ e₀ ≠ _
    rw [← h₁]; exact ne_bbWDflt (by simp))
  rw [← h₁] at hm₁
  obtain ⟨w, hw, j₁, hj₁, hRw⟩ := bbWs_link st c e₀ hm₁
  obtain ⟨f₁, hf₁', hm₁'⟩ := face_of_white hd hw
  have hF₁ : r.sbF₁ d = f₁ := by
    have hx₁ : S₀.bbRe₁ pl = st.S.right e₀ := by show S₀.S.right pl.e₁ = _; rw [he]; rfl
    have hQ : (e (S₀.bbRe₁ pl)).val = r.graph.sbQ d := by rw [hx₁, hd.2.1.2.1, he₀]; rfl
    have hmem : S₀.bbRe₁ pl ∈ w.ds := by
      have h1 : S₀.bbRe₁ pl ∈ (pl.w₁ :: pl.L₁ ++ [S₀.bbRe₁ pl]) := List.mem_append_right _ (List.mem_singleton_self _)
      rw [show (pl.w₁ :: pl.L₁ ++ [S₀.bbRe₁ pl]) = w.ds.rotate j₁ from hj₁] at h1
      exact List.mem_rotate.mp h1
    have hQf₁ : r.graph.sbQ d ∈ f₁.1 := by
      rw [← hQ]; obtain ⟨-, j', t, hds, -, -⟩ := hm₁'; rw [hds, List.mem_rotate] at hmem
      exact mem_face_of_dartsOf e hmem
    exact (faceOf_getD hI.facesNodup.1 hf₁' hQf₁).1
  obtain ⟨hold₁, hold₂⟩ := C.old_legs hd hI hs he₀ hr₁ hr₂
  -- the merged content before the closings is the value of the outer face before the cleaning
  have hF : ∀ ℓ' : ℕ → ℕ, (∀ n ∈ readingLegs (r.sb d).program sbN (r.sbReading₀ d), ℓ' n < K.A.dim (st.ltr n).1) →
      contentMap K (r.sb d) (r.exprs.length + 7) ((readingLegs (r.sb d).program sbN (r.sbReading₀ d)).map ℓ') =
        st.frame.outerVal Kt (fun _ => 0) ℓ' *
          pl.R₁ ((intervalLegs (S₁.bbI pl) ++ S₁.bbA₁ pl).map ℓ') *
          (joinVal pl.zpx pl.zpy ℓ' * joinVal pl.zLx pl.zLy ℓ') := by
    intro ℓ' hv
    have hv₁ := valid_map_sb (dim := K.A.dim) (ltr := st.ltr) (ℓ := ℓ') fun n hn => hv n (by
      have := hold₁ n hn
      rw [h9]; simp only [List.mem_append] at this ⊢; rcases this with h | h <;> simp [h])
    have hv₂ := valid_map_sb (dim := K.A.dim) (ltr := st.ltr) (ℓ := ℓ') fun n hn => hv n (by
      have := hold₂ n hn
      rw [h9]; simp only [List.mem_append] at this ⊢; rcases this with (h | h) | h <;> simp [h])
    rw [C.pre_value hK hd hI hs he₀ hr₁ hr₂ fresh₀ hyg H' hnd ℓ']
    have c₂ : contentMap K r (r.sbF₂ d).2.2 ((readingLegs r.program nm (Record.faceReading (r.sbF₂ d))).map ℓ') =
        st.frame.outerVal Kt (fun _ => 0) ℓ' := by
      rw [outerVal_of_pieces Kt st hp, labelled_of_faceMatch hmo ℓ' (by rw [← hF₂]; exact hv₂), hF₂]
    have c₁ : contentMap K r (r.sbF₁ d).2.2 ((readingLegs r.program nm (Record.faceReading (r.sbF₁ d))).map ℓ') =
        pl.R₁ ((intervalLegs (S₁.bbI pl) ++ S₁.bbA₁ pl).map ℓ') := by
      have h1 := hRw ℓ'
      rw [itemLegs_liftAt_reading st c, itemLegs_liftAt_reading st c] at h1
      have h2 : itemLegs (st.deco.reading (pl.w₁ :: pl.L₁ ++ [S₁.bbRe₁ pl])) =
          intervalLegs (S₁.bbI pl) ++ S₁.bbA₁ pl := hr₁
      simp only at h1
      rw [h2] at h1
      have hv₁' := hv₁
      rw [hF₁] at hv₁' ⊢
      rw [h1]
      exact (labelled_of_faceMatch hm₁' ℓ' hv₁').symm
    rw [c₁, c₂]
  obtain ⟨hfl, hclL, hV⟩ := sb_merged_value_core hI k hU hP hfr hrest H X₀ Y₀ hX hY hdisX hdisY hrootX hrootY hTx hTy
    hcP hcQ hmP hmQ hgX hgY hpx hpy hL₀ hL₁ hFV st.ltr hrg hok hnd₀ hdims (fun n => by rw [hpre]) hF
  refine ⟨hPf, by rw [hfl, hclL, hpre], fun ℓ hℓ => ?_⟩
  rw [← outerVal_of_pieces Kt _ hPf (fun _ => 0) ℓ]
  exact hV ℓ hℓ

end Out₂

end SymPlGH.Paper.Section14Record
