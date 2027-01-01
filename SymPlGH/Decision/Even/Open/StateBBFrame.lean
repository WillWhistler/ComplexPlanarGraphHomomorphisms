module

public import SymPlGH.Decision.Even.Open.StateBBGeo

/-!
# The frame after a black bigon at the original addresses

Lemma 14.9 (the shaded bigon): for the data of a black bigon in a state
(`BBCore`), the darts of the records apart from the bigon and its mates survive the cut, and the frame of the state
after the move, moved back to the original darts (`OState.frameD`), lists `x` and `y` with the grafts in place of the
corner leaves, the other black faces, the merged face of `W₁` and `W₂` with the other inner white faces, and the
pieces
of the state (`BBCore.frameD_verts`, `BBCore.frameD_blacks`, `BBData.frameD_whites`, `BBData.frameD_pieces`). The
survival of the darts of an end of degree at least four, of the other records and of the other black faces is proved
for the parts of these data (`BBXBig.surv_x`, `BBYBig.surv_y`, `BBEnds.surv_rest`, `BBBase.surv_restB`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

/-- If `r :: (l ++ [a, b, c])` has no duplicates, its listed entries are pairwise distinct. -/
theorem nodup_root_tail3 {α : Type*} {r a b c : α} {l : List α} (h : (r :: (l ++ [a, b, c])).Nodup) :
    r ∉ l ∧ r ≠ a ∧ r ≠ b ∧ r ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∀ z ∈ l, z ≠ a ∧ z ≠ b ∧ z ≠ c := by
  obtain ⟨hr, hl⟩ := List.nodup_cons.mp h
  obtain ⟨-, habc, hsep⟩ := List.nodup_append.mp hl
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at habc
  refine ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, habc.1.1, habc.1.2, habc.2.1, fun z hz => ⟨?_, ?_, ?_⟩⟩
  · exact hsep z hz a (by simp)
  · exact hsep z hz b (by simp)
  · exact hsep z hz c (by simp)

variable {D : Type} [Fintype D] [DecidableEq D]

section FrameBase

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : BBBase st pl)
  {K : OpenCut st.S st.C} (hK : st.BBCut pl K)

include hK in
/-- A dart other than the two darts of the bigon and their mates survives. -/
theorem BBCore.surv_of {z : D} (h₁ : z ≠ pl.e₁) (h₂ : z ≠ st.bbE₂ pl) (h₃ : z ≠ st.bbRe₁ pl)
    (h₄ : z ≠ st.bbRe₂ pl) : ∃ e, K.flag e = z :=
  (hK z).mpr ⟨h₁, h₂, h₃, h₄⟩

include inv dat in
/-- A dart of a white face is no dart of the bigon. -/
theorem BBBase.not_bigon {z : D} (hz : st.C.faceColour z = false) : z ≠ pl.e₁ ∧ z ≠ st.bbE₂ pl := by
  refine ⟨fun e => ?_, fun e => ?_⟩
  · rw [e, (dat.bigonCycle inv).2.1] at hz; exact absurd hz (by decide)
  · rw [e, (dat.bigonCycle inv).2.2] at hz; exact absurd hz (by decide)

include inv dat in
/-- The darts of the other black faces lie off the bigon. -/
theorem BBBase.restB_apart {L : List D} (hL : L ∈ pl.restB) {z : D} (hz : z ∈ L) : z ∉ [pl.e₁, st.bbE₂ pl] := by
  have flat : st.blacks.flatten.Nodup := by
    have h := inv.records.faceNodup
    rw [List.flatten_append, List.flatten_append] at h
    exact (List.nodup_append.mp (List.nodup_append.mp h).1).1
  rw [dat.blacks, List.flatten_cons] at flat
  have hz' : z ∈ pl.restB.flatten := List.mem_flatten.mpr ⟨L, hL, hz⟩
  exact fun h => (List.nodup_append.mp flat).2.2 z h z hz' rfl

include inv dat hK in
/-- **The darts of the other black faces survive.** -/
theorem BBBase.surv_restB {L : List D} (hL : L ∈ pl.restB) {z : D} (hz : z ∈ L) : ∃ e, K.flag e = z := by
  have nB := dat.restB_apart inv hL hz
  have col := (inv.records.blackCycle _ (dat.memRestB hL)).2 z hz
  have c₁ := dat.white_re₁ inv
  have c₂ := dat.white_re₂ inv
  refine BBCore.surv_of hK (fun e => nB (by rw [e]; simp)) (fun e => nB (by rw [e]; simp)) (fun e => ?_) (fun e => ?_)
  · rw [e, c₁] at col; exact absurd col (by decide)
  · rw [e, c₂] at col; exact absurd col (by decide)

include inv dat hK in
/-- **The black faces after the move at the original addresses**: the bigon gone, the others kept. -/
theorem BBBase.frameD_blacks {ws : List (WRec D)} {ps : List (Piece D)} {om : List ℕ → ℂ} :
    (st.frameD K (st.bbDataG pl Kt K ws ps om)).blacks = pl.restB := by
  show ((pl.restB.map (pullList K.flag)).map (·.map K.flag)) = _
  rw [List.map_map]
  conv_rhs => rw [← List.map_id pl.restB]
  exact List.map_congr_left fun L hL => pullList_map_of_surv _ fun x hx => dat.surv_restB inv hK hL hx

end FrameBase

section FrameEnds

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} {recX recY : VRec D}
  (dat : BBEnds st pl recX recY) {K : OpenCut st.S st.C} (hK : st.BBCut pl K)

include inv dat in
/-- A dart of `x` or `y` is no dart of another record. -/
theorem BBEnds.rest_apart {z : D} (hz : z ∈ (recX.root :: recX.ds) ++ (recY.root :: recY.ds))
    (hr : z ∈ pl.restV.flatMap fun v => v.root :: v.ds) : False := by
  have h : ((recX.root :: recX.ds) ++ ((recY.root :: recY.ds) ++
      pl.restV.flatMap fun v => v.root :: v.ds)).Nodup := by
    have h := inv.records.vertNodup
    rw [List.flatMap_map, dat.verts] at h
    simpa only [List.flatMap_cons] using h
  rw [← List.append_assoc] at h
  exact (List.nodup_append.mp h).2.2 z hz z hr rfl

include inv dat hK in
/-- **The darts of the other records survive.** -/
theorem BBEnds.surv_rest {v : VRec D} (hv : v ∈ pl.restV) {z : D} (hz : z ∈ v.root :: v.ds) :
    ∃ e, K.flag e = z := by
  have hr : z ∈ pl.restV.flatMap fun v => v.root :: v.ds := List.mem_flatMap.mpr ⟨v, hv, hz⟩
  refine BBCore.surv_of hK (fun e => ?_) (fun e => ?_) (fun e => ?_) (fun e => ?_)
  · exact dat.rest_apart inv (List.mem_append_left _ (e ▸ dat.hasX.1)) hr
  · exact dat.rest_apart inv (List.mem_append_right _ (e ▸ dat.hasY.1)) hr
  · exact dat.rest_apart inv (List.mem_append_right _ (e ▸ dat.hasY.2)) hr
  · exact dat.rest_apart inv (List.mem_append_left _ (e ▸ dat.hasX.2)) hr

end FrameEnds

section FrameX

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : BBXBig st pl)
  {K : OpenCut st.S st.C} (hK : st.BBCut pl K)

include inv dat hK in
/-- **The darts of `x` other than `e₁` and `P_x` survive.** -/
theorem BBXBig.surv_x {z : D} (hz : z ∈ st.bbRx pl :: (pl.dsX ++ [st.bbH₂ pl])) :
    ∃ e, K.flag e = z := by
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈⟩ := nodup_root_tail3 (dat.cycX inv).nodup
  have hX : z ∈ st.bbRx pl :: (pl.dsX ++ [pl.e₁, st.bbRe₂ pl, st.bbH₂ pl]) := by
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz ⊢
    tauto
  have ne₁ : z ≠ pl.e₁ ∧ z ≠ st.bbRe₂ pl := by
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | h | rfl
    · exact ⟨n₂, n₃⟩
    · exact ⟨(n₈ z h).1, (n₈ z h).2.1⟩
    · exact ⟨fun e => n₆ e.symm, fun e => n₇ e.symm⟩
  have sz := dat.shore_x inv hX
  refine BBCore.surv_of hK ne₁.1 (fun e => ?_) (fun e => ?_) ne₁.2
  · rw [e, dat.shore_e₂] at sz; exact absurd sz (by decide)
  · rw [e, dat.shore_re₁] at sz; exact absurd sz (by decide)

end FrameX

section FrameY

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : BBYBig st pl)
  {K : OpenCut st.S st.C} (hK : st.BBCut pl K)

include inv dat hK in
/-- **The darts of `y` other than `e₂` and `Q_y` survive.** -/
theorem BBYBig.surv_y {z : D} (hz : z ∈ st.bbRy pl :: (pl.dsY ++ [st.bbH₁ pl])) :
    ∃ e, K.flag e = z := by
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈⟩ := nodup_root_tail3 (dat.cycY inv).nodup
  have hY : z ∈ st.bbRy pl :: (pl.dsY ++ [st.bbE₂ pl, st.bbRe₁ pl, st.bbH₁ pl]) := by
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz ⊢
    tauto
  have ne₁ : z ≠ st.bbE₂ pl ∧ z ≠ st.bbRe₁ pl := by
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | h | rfl
    · exact ⟨n₂, n₃⟩
    · exact ⟨(n₈ z h).1, (n₈ z h).2.1⟩
    · exact ⟨fun e => n₆ e.symm, fun e => n₇ e.symm⟩
  have sz := dat.shore_y inv hY
  refine BBCore.surv_of hK (fun e => ?_) ne₁.1 ne₁.2 (fun e => ?_)
  · rw [e, dat.shoreX] at sz; exact absurd sz (by decide)
  · rw [e, dat.shore_re₂ inv] at sz; exact absurd sz (by decide)

end FrameY

section Frame

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : BBCore st pl)

include inv dat in
/-- The darts of the records of `x`, `y` and the other records are distinct. -/
theorem BBCore.darts_nodup : ((st.bbRx pl :: (pl.dsX ++ [pl.e₁, st.bbRe₂ pl, st.bbH₂ pl])) ++
    ((st.bbRy pl :: (pl.dsY ++ [st.bbE₂ pl, st.bbRe₁ pl, st.bbH₁ pl])) ++
      pl.restV.flatMap fun v => v.root :: v.ds)).Nodup := by
  have h := inv.records.vertNodup
  rw [List.flatMap_map, dat.verts] at h
  simpa only [List.flatMap_cons] using h

include inv dat in
/-- A dart of `x` is no dart of `y`. -/
theorem BBCore.xy_apart {z : D} (hx : z ∈ st.bbRx pl :: (pl.dsX ++ [pl.e₁, st.bbRe₂ pl, st.bbH₂ pl]))
    (hy : z ∈ st.bbRy pl :: (pl.dsY ++ [st.bbE₂ pl, st.bbRe₁ pl, st.bbH₁ pl])) : False :=
  (List.nodup_append.mp (dat.darts_nodup inv)).2.2 z hx z (List.mem_append_left _ hy) rfl

include inv dat in
/-- A dart of `x` or `y` is no dart of another record. -/
theorem BBCore.rest_apart {z : D}
    (hz : z ∈ (st.bbRx pl :: (pl.dsX ++ [pl.e₁, st.bbRe₂ pl, st.bbH₂ pl])) ++
      (st.bbRy pl :: (pl.dsY ++ [st.bbE₂ pl, st.bbRe₁ pl, st.bbH₁ pl])))
    (hr : z ∈ pl.restV.flatMap fun v => v.root :: v.ds) : False :=
  dat.toEnds.rest_apart inv hz hr

variable {K : OpenCut st.S st.C} (hK : st.BBCut pl K)

include inv dat hK in
/-- Every dart of the reduced vertex `x` survives the cut. -/
theorem BBCore.surv_x {z : D} (hz : z ∈ st.bbRx pl :: (pl.dsX ++ [st.bbH₂ pl])) : ∃ e, K.flag e = z :=
  dat.toXBig.surv_x inv hK hz

include inv dat hK in
/-- Every dart of the reduced vertex `y` survives the cut. -/
theorem BBCore.surv_y {z : D} (hz : z ∈ st.bbRy pl :: (pl.dsY ++ [st.bbH₁ pl])) : ∃ e, K.flag e = z :=
  dat.toYBig.surv_y inv hK hz

include inv dat hK in
/-- Every dart of the remaining vertices survives the cut. -/
theorem BBCore.surv_rest {v : VRec D} (hv : v ∈ pl.restV) {z : D} (hz : z ∈ v.root :: v.ds) :
    ∃ e, K.flag e = z :=
  dat.toEnds.surv_rest inv hK hv hz

include inv dat in
/-- No dart of a white face is a dart of the bigon. -/
theorem BBCore.not_bigon {z : D} (hz : st.C.faceColour z = false) : z ≠ pl.e₁ ∧ z ≠ st.bbE₂ pl :=
  dat.toBase.not_bigon inv hz

include inv dat in
/-- The remaining black faces avoid the bigon darts. -/
theorem BBCore.restB_apart {L : List D} (hL : L ∈ pl.restB) {z : D} (hz : z ∈ L) : z ∉ [pl.e₁, st.bbE₂ pl] :=
  dat.toBase.restB_apart inv hL hz

include inv dat hK in
/-- Every dart of the remaining black faces survives the cut. -/
theorem BBCore.surv_restB {L : List D} (hL : L ∈ pl.restB) {z : D} (hz : z ∈ L) : ∃ e, K.flag e = z :=
  dat.toBase.surv_restB inv hK hL hz

include inv dat hK in
/-- **The records after the move at the original addresses**: `x` and `y` with the grafts in place of the corner
leaves, the other records kept. -/
theorem BBCore.frameD_verts {ws : List (WRec D)} {ps : List (Piece D)} {om : List ℕ → ℂ} :
    (st.frameD K (st.bbDataG pl Kt K ws ps om)).verts = st.bbX' pl Kt :: st.bbY' pl Kt :: pl.restV := by
  show ((st.bbX' pl Kt :: st.bbY' pl Kt :: pl.restV).filterMap (VRec.pullTo K.flag)).map
    (fun v => (⟨K.flag v.root, v.ds.map K.flag, v.tree⟩ : VRec D)) = _
  refine filterMap_pullTo_back _ _ fun v hv x hx => ?_
  rcases List.mem_cons.mp hv with rfl | hv
  · exact dat.surv_x inv hK hx
  · rcases List.mem_cons.mp hv with rfl | hv
    · exact dat.surv_y inv hK hx
    · exact dat.surv_rest inv hK hv hx

include inv dat hK in
/-- The black faces of the framed state are the remaining black faces. -/
theorem BBCore.frameD_blacks {ws : List (WRec D)} {ps : List (Piece D)} {om : List ℕ → ℂ} :
    (st.frameD K (st.bbDataG pl Kt K ws ps om)).blacks = pl.restB :=
  dat.toBase.frameD_blacks inv hK

end Frame

/-! ### The readings -/

/-- Away from the two re-entry darts, the black-black segment is the original segment. -/
theorem OState.bbSeg_off (st : OState D) (pl : BBPlan D) (Kt : OpenKit) {w w' : D}
    (h : facePerm st.S w' = w) (h₁ : w ≠ st.bbRe₁ pl) (h₂ : w ≠ st.bbRe₂ pl) :
    st.bbSeg pl Kt (st.S.right w') = st.seg (st.S.right w') := by
  have n₁ : st.S.right w' ≠ st.bbH₁ pl := fun e => h₁ (by
    rw [← h]
    show st.S.left (st.S.right w') = _
    rw [e, OState.bb_left_h₁])
  have n₂ : st.S.right w' ≠ st.bbH₂ pl := fun e => h₂ (by
    rw [← h]
    show st.S.left (st.S.right w') = _
    rw [e, OState.bb_left_h₂])
  unfold OState.bbSeg
  rw [Function.update_of_ne n₂, Function.update_of_ne n₁]

section FrameInner

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : BBData st pl)
  (move : BigonAt st.S st.OuterP pl.e₁)

include inv in
/-- **A face without `re₁` and `re₂` reads as before the move.** -/
theorem StateInv.bbReading_same {L : List D} (hL : L ∈ st.whites.map (·.ds) ++ facePieces st.pieces)
    (h₁ : st.bbRe₁ pl ∉ L) (h₂ : st.bbRe₂ pl ∉ L) : (st.bbDeco pl Kt).reading L = st.deco.reading L := by
  obtain ⟨cyc, -⟩ := inv.white_face hL
  have e₁ : st.deco.reading L = st.deco.chain (L.getLast cyc.ne_nil) L := by
    simp only [Deco.reading, List.getLast?_eq_some_getLast cyc.ne_nil]
  have e₂ : (st.bbDeco pl Kt).reading L = (st.bbDeco pl Kt).chain (L.getLast cyc.ne_nil) L := by
    simp only [Deco.reading, List.getLast?_eq_some_getLast cyc.ne_nil]
  rw [e₁, e₂]
  have step := pairsOf_step cyc
  refine Deco.chain_congr_pairs st.deco (st.bbDeco pl Kt) _ L fun pr hpr => ?_
  have hm := mem_pairsOf_fst hpr
  show (st.deco.fringeLegs (st.S.right pr.1)).map Sum.inl ++ st.bbSeg pl Kt (st.S.right pr.2) =
    (st.deco.fringeLegs (st.S.right pr.1)).map Sum.inl ++ st.seg (st.S.right pr.2)
  rw [OState.bbSeg_off st pl Kt (step pr hpr) (fun e => h₁ (e ▸ hm)) (fun e => h₂ (e ▸ hm))]

include inv dat move in
/-- **The two opposite faces are distinct**: `re₁` and `re₂` lie on distinct faces. -/
theorem BBData.faces_apart : pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl] ≠ pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl] := by
  intro h
  have cyc := (inv.records.whiteCycle _ dat.memW₁).1
  have h₁ : st.bbRe₁ pl ∈ pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl] := by simp
  have h₂ : st.bbRe₂ pl ∈ pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl] := by rw [h]; simp
  exact move.2.2 (cyc.sameCycle_of_mem h₁ h₂)

include inv dat in
/-- The darts of the first white side are white. -/
theorem BBData.white_of_W₁ {z : D} (hz : z ∈ pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl]) : st.C.faceColour z = false :=
  (inv.records.whiteCycle _ dat.memW₁).2 z hz

include inv dat in
/-- The darts of the second white side are white. -/
theorem BBData.white_of_W₂ {z : D} (hz : z ∈ pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl]) : st.C.faceColour z = false :=
  (inv.records.whiteCycle _ dat.memW₂).2 z hz

include dat in
/-- The first white face is among the faces of the state. -/
theorem BBData.memFaces_W₁ :
    pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl] ∈ st.blacks ++ st.whites.map (·.ds) ++ facePieces st.pieces :=
  List.mem_append_left _ (List.mem_append_right _ dat.memW₁)

include dat in
/-- The second white face is among the faces of the state. -/
theorem BBData.memFaces_W₂ :
    pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl] ∈ st.blacks ++ st.whites.map (·.ds) ++ facePieces st.pieces :=
  List.mem_append_left _ (List.mem_append_right _ dat.memW₂)

include inv dat move in
/-- **The darts of `W₁` other than `re₁` survive.** -/
theorem BBData.surv_W₁ {z : D} (hz : z ∈ pl.w₁ :: pl.L₁) : ∃ e, (move.cut st.C).flag e = z := by
  have hW : z ∈ pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl] := List.mem_append_left _ hz
  have nd := (inv.records.whiteCycle _ dat.memW₁).1.nodup
  have hne₁ : z ≠ st.bbRe₁ pl := fun e => (List.nodup_append.mp nd).2.2 z hz _ (List.mem_singleton_self _) e
  obtain ⟨n₁, n₂⟩ := dat.not_bigon inv (dat.white_of_W₁ inv hW)
  refine BBCore.surv_of move.bbCut n₁ n₂ hne₁ fun e => dat.faces_apart inv move ?_
  exact inv.face_eq dat.memFaces_W₁ dat.memFaces_W₂ hW (by rw [e]; simp)

include inv dat move in
/-- **The darts of `W₂` other than `re₂` survive.** -/
theorem BBData.surv_W₂ {z : D} (hz : z ∈ pl.w₂ :: pl.L₂) : ∃ e, (move.cut st.C).flag e = z := by
  have hW : z ∈ pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl] := List.mem_append_left _ hz
  have nd := (inv.records.whiteCycle _ dat.memW₂).1.nodup
  have hne₂ : z ≠ st.bbRe₂ pl := fun e => (List.nodup_append.mp nd).2.2 z hz _ (List.mem_singleton_self _) e
  obtain ⟨n₁, n₂⟩ := dat.not_bigon inv (dat.white_of_W₂ inv hW)
  refine BBCore.surv_of move.bbCut n₁ n₂ (fun e => dat.faces_apart inv move ?_) hne₂
  exact inv.face_eq dat.memFaces_W₁ dat.memFaces_W₂ (by rw [← e]; simp) hW

include inv dat in
/-- The darts of the other inner white faces lie on neither opposite face. -/
theorem BBData.restW_apart {w : WRec D} (hw : w ∈ pl.restW) {z : D} (hz : z ∈ w.ds) :
    z ∉ pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl] ∧ z ∉ pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl] := by
  have nd := inv.face_parts.1
  rw [dat.whites] at nd
  simp only [List.map_cons, List.flatten_cons] at nd
  have hz' : z ∈ (pl.restW.map (·.ds)).flatten := List.mem_flatten.mpr ⟨w.ds, List.mem_map.mpr ⟨w, hw, rfl⟩, hz⟩
  exact ⟨fun h => (List.nodup_append.mp nd).2.2 z h z (List.mem_append_right _ hz') rfl,
    fun h => (List.nodup_append.mp (List.nodup_append.mp nd).2.1).2.2 z h z hz' rfl⟩

include inv dat move in
/-- **The darts of the other inner white faces survive.** -/
theorem BBData.surv_restW {w : WRec D} (hw : w ∈ pl.restW) {z : D} (hz : z ∈ w.ds) :
    ∃ e, (move.cut st.C).flag e = z := by
  obtain ⟨a₁, a₂⟩ := dat.restW_apart inv hw hz
  obtain ⟨n₁, n₂⟩ := dat.not_bigon inv ((inv.records.whiteCycle _ (dat.memRestW hw)).2 z hz)
  exact BBCore.surv_of move.bbCut n₁ n₂ (fun e => a₁ (by rw [e]; simp)) (fun e => a₂ (by rw [e]; simp))

include inv dat in
/-- The darts of the outer faces lie on neither opposite face. -/
theorem BBData.piece_apart {L : List D} (hL : L ∈ facePieces st.pieces) {z : D} (hz : z ∈ L) :
    z ≠ st.bbRe₁ pl ∧ z ≠ st.bbRe₂ pl := by
  have hz' : z ∈ (facePieces st.pieces).flatten := List.mem_flatten.mpr ⟨L, hL, hz⟩
  have w₁m : st.bbRe₁ pl ∈ (st.whites.map (·.ds)).flatten := List.mem_flatten.mpr ⟨_, dat.memW₁, by simp⟩
  have w₂m : st.bbRe₂ pl ∈ (st.whites.map (·.ds)).flatten := List.mem_flatten.mpr ⟨_, dat.memW₂, by simp⟩
  exact ⟨fun e => inv.face_parts.2.2.2 _ w₁m (e ▸ hz'), fun e => inv.face_parts.2.2.2 _ w₂m (e ▸ hz')⟩

include inv dat move in
/-- **The darts of the outer faces survive.** -/
theorem BBData.surv_piece {L : List D} (hL : L ∈ facePieces st.pieces) {z : D} (hz : z ∈ L) :
    ∃ e, (move.cut st.C).flag e = z := by
  obtain ⟨n₁, n₂⟩ := dat.not_bigon inv ((inv.records.outerCycle _ hL).2 z hz)
  obtain ⟨n₃, n₄⟩ := dat.piece_apart inv hL hz
  exact BBCore.surv_of move.bbCut n₁ n₂ n₃ n₄

include inv dat move in
/-- **The inner white faces after the move at the original addresses**: `W₁` and `W₂` merged, the others kept. -/
theorem BBData.frameD_whites : (st.frameD (move.cut st.C) (st.bbData Kt move)).whites =
    ⟨pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂, st.bbMap pl⟩ :: pl.restW := by
  show (((⟨pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂, st.bbMap pl⟩ : WRec D) :: pl.restW).map
    (fun w => (⟨pullList (move.cut st.C).flag w.ds, w.R⟩ : WRec _))).map
    (fun w => (⟨w.ds.map (move.cut st.C).flag, w.R⟩ : WRec D)) = _
  rw [List.map_map]
  conv_rhs => rw [← List.map_id ((⟨pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂, st.bbMap pl⟩ : WRec D) :: pl.restW)]
  refine List.map_congr_left fun w hw => ?_
  have surv : ∀ x ∈ w.ds, ∃ e, (move.cut st.C).flag e = x := by
    intro x hx
    rcases List.mem_cons.mp hw with rfl | hw
    · rcases List.mem_append.mp hx with h | h
      · exact dat.surv_W₁ inv move h
      · exact dat.surv_W₂ inv move h
    · exact dat.surv_restW inv move hw hx
  simp only [Function.comp_apply, id]
  rw [pullList_map_of_surv _ surv]

include inv dat move in
/-- **The outer pieces after the move at the original addresses** are kept. -/
theorem BBData.frameD_pieces : (st.frameD (move.cut st.C) (st.bbData Kt move)).pieces = st.pieces := by
  show (st.pieces.map (Piece.pullTo (move.cut st.C).flag)).map (Piece.map (move.cut st.C).flag) = _
  rw [List.map_map]
  conv_rhs => rw [← List.map_id st.pieces]
  refine List.map_congr_left fun P hP => ?_
  cases P with
  | face L =>
      simp only [Function.comp_apply, Piece.pullTo, Piece.map, id]
      rw [pullList_map_of_surv _ fun x hx => dat.surv_piece inv move (mem_facePieces hP) hx]
  | tree m t => rfl

include inv dat move in
/-- **The outer reading is kept** when both opposite faces are inner. -/
theorem BBData.frameD_outerReading :
    (st.frameD (move.cut st.C) (st.bbData Kt move)).outerReading = st.frame.outerReading := by
  refine Frame.outerReading_congr_pieces (dat.frameD_pieces inv move) fun P hP => ?_
  rw [dat.frameD_pieces inv move] at hP
  cases P with
  | face L =>
      show (st.bbDeco pl Kt).reading L = st.deco.reading L
      have hL := mem_facePieces hP
      exact inv.bbReading_same (List.mem_append_right _ hL) (fun h => (dat.piece_apart inv hL h).1 rfl)
        (fun h => (dat.piece_apart inv hL h).2 rfl)
  | tree m t => rfl

end FrameInner

end SymPlGH.Decision.Even.Open
