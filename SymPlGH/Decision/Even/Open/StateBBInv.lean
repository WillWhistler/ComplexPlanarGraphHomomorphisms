module

public import SymPlGH.Decision.Even.Open.StateBBStep
public import SymPlGH.Decision.Even.Open.StateMergeInv

/-!
# The records and the names after a black bigon

Theorem 42.1 and Lemma 14.9 (the shaded bigon): the state after a
black bigon with both opposite faces inner (`OState.bbNext`) lists the vertices and the faces of the cut of the bigon
(`BigonAt.recInv` with `O₁ = W₁` and `O₂ = W₂`, `BBData.bb_records`): `x` and `y` lose the two darts of the bigon and
their black corners at its ends, `W₁` and `W₂` merge, the bigon vanishes, and every other list restricts. The corner
names are kept, so the black corners after the move have distinct names, never marks, and the summed names are the
names of the corners of the black faces after the move (`BBData.bb_cname_inj`, `BBData.bb_cname_mark`,
`BBData.bb_corners`). The black faces and the summed names after the move need only the black faces of the bigon
(`BBBase.bb_blacks_eq`, `BBBase.bb_corners`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

section RecordsBase

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : BBBase st pl)

include inv dat in
/-- The two corners at the ends of the bigon lie on white faces. -/
theorem BBBase.mates_white : st.C.faceColour (st.bbRe₁ pl) = false ∧ st.C.faceColour (st.bbRe₂ pl) = false :=
  ⟨dat.white_re₁ inv, dat.white_re₂ inv⟩

include inv dat in
/-- **The black faces after the move** are the black faces of the cut. -/
theorem BBBase.bb_blacks_eq (move : BigonAt st.S st.OuterP pl.e₁) (O₁ O₂ : List D) (outers : List (List D))
    {ws : List (WRec D)} {ps : List (Piece D)} {om : List ℕ → ℂ} :
    (st.bbDataG pl Kt (move.cut st.C) ws ps om).blacks = st.blacks.flatMap (move.facesAfter st.C O₁ O₂ outers) := by
  obtain ⟨c₁, c₂⟩ := dat.mates_white inv
  have off : ∀ L ∈ st.blacks, st.S.right pl.e₁ ∉ L ∧ st.S.right (facePerm st.S pl.e₁) ∉ L := fun L hL =>
    ⟨fun h => by
      have := (inv.records.blackCycle L hL).2 _ h
      rw [show st.C.faceColour (st.S.right pl.e₁) = false from c₁] at this
      exact absurd this (by decide),
    fun h => by
      have := (inv.records.blackCycle L hL).2 _ h
      rw [show st.C.faceColour (st.S.right (facePerm st.S pl.e₁)) = false from c₂] at this
      exact absurd this (by decide)⟩
  rw [List.flatMap_congr fun L hL => move.facesAfter_other st.C (off L hL).1 (off L hL).2, dat.blacks,
    List.flatMap_cons]
  have bigon : nonemptyPull (move.cut st.C).flag [pl.e₁, st.bbE₂ pl] = [] := by
    unfold nonemptyPull
    rw [move.pullList_bigon st.C (dat.bigonCycle inv).1 List.mem_cons_self, ite_eq_left rfl]
  rw [bigon, List.nil_append, flatMap_nonemptyPull_eq_map _ fun L hL =>
    pullList_ne_nil_of_all _ (inv.records.blackCycle L (dat.memRestB hL)).1.ne_nil fun x hx =>
      dat.surv_restB inv move.bbCut hL hx]
  rfl

end RecordsBase

section Records

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : BBCore st pl)
  {K : OpenCut st.S st.C} (hK : st.BBCut pl K)

include inv dat in
/-- The faces of both re-entry darts are white. -/
theorem BBCore.mates_white : st.C.faceColour (st.bbRe₁ pl) = false ∧ st.C.faceColour (st.bbRe₂ pl) = false :=
  dat.toBase.mates_white inv

include inv dat in
/-- The black faces after the black-black move are the pulled-back black faces after the bigon
    move. -/
theorem BBCore.bb_blacks_eq (move : BigonAt st.S st.OuterP pl.e₁) (O₁ O₂ : List D) (outers : List (List D))
    {ws : List (WRec D)} {ps : List (Piece D)} {om : List ℕ → ℂ} :
    (st.bbDataG pl Kt (move.cut st.C) ws ps om).blacks = st.blacks.flatMap (move.facesAfter st.C O₁ O₂ outers) :=
  dat.toBase.bb_blacks_eq inv move O₁ O₂ outers

include hK in
/-- The darts of the record of `x` after the move are its old darts without the bigon and the corner `P_x`. -/
theorem BBCore.pull_x : pullList K.flag (st.bbRx pl :: (pl.dsX ++ [pl.e₁, st.bbRe₂ pl, st.bbH₂ pl])) =
    pullList K.flag ((st.bbX' pl Kt).root :: (st.bbX' pl Kt).ds) := by
  have out₁ : ∀ e, K.flag e ≠ pl.e₁ := fun e h => ((hK _).mp ⟨e, h⟩).1 rfl
  have out₂ : ∀ e, K.flag e ≠ st.bbRe₂ pl := fun e h =>
    ((hK _).mp ⟨e, h⟩).2.2.2 rfl
  show pullList K.flag (st.bbRx pl :: (pl.dsX ++ [pl.e₁, st.bbRe₂ pl, st.bbH₂ pl])) =
    pullList K.flag (st.bbRx pl :: (pl.dsX ++ [st.bbH₂ pl]))
  rw [← List.cons_append, ← List.cons_append, pullList_append, pullList_append, pullList_cons_out _ out₁,
    pullList_cons_out _ out₂]

include hK in
/-- The darts of the record of `y` after the move are its old darts without the bigon and the corner `Q_y`. -/
theorem BBCore.pull_y :
    pullList K.flag (st.bbRy pl :: (pl.dsY ++ [st.bbE₂ pl, st.bbRe₁ pl, st.bbH₁ pl])) =
      pullList K.flag ((st.bbY' pl Kt).root :: (st.bbY' pl Kt).ds) := by
  have out₁ : ∀ e, K.flag e ≠ st.bbE₂ pl := fun e h => ((hK _).mp ⟨e, h⟩).2.1 rfl
  have out₂ : ∀ e, K.flag e ≠ st.bbRe₁ pl := fun e h =>
    ((hK _).mp ⟨e, h⟩).2.2.1 rfl
  show pullList K.flag (st.bbRy pl :: (pl.dsY ++ [st.bbE₂ pl, st.bbRe₁ pl, st.bbH₁ pl])) =
    pullList K.flag (st.bbRy pl :: (pl.dsY ++ [st.bbH₁ pl]))
  rw [← List.cons_append, ← List.cons_append, pullList_append, pullList_append, pullList_cons_out _ out₁,
    pullList_cons_out _ out₂]

include inv dat hK in
/-- **The vertex records after the move** are the records of the cut, rooted at their first darts. -/
theorem BBCore.bb_verts_eq {ws : List (WRec D)} {ps : List (Piece D)} {om : List ℕ → ℂ} :
    (st.bbDataG pl Kt K ws ps om).verts.map (fun v => (v.root, v.ds)) =
      K.rootVerts
        (restrictLists K.flag (vertLists (st.verts.map fun v => (v.root, v.ds)))) := by
  obtain ⟨ex, hex⟩ := dat.surv_x inv hK (List.mem_cons_self (a := st.bbRx pl) (l := pl.dsX ++ [st.bbH₂ pl]))
  obtain ⟨ey, hey⟩ := dat.surv_y inv hK (List.mem_cons_self (a := st.bbRy pl) (l := pl.dsY ++ [st.bbH₁ pl]))
  have lists : restrictLists K.flag (vertLists (st.verts.map fun v => (v.root, v.ds))) =
      (st.bbX' pl Kt :: st.bbY' pl Kt :: pl.restV).map fun v => pullList K.flag (v.root :: v.ds) := by
    rw [restrictLists, vertLists, List.map_map, flatMap_nonemptyPull_eq_map _ fun L hL => ?_, List.map_map,
      dat.verts]
    · simp only [List.map_cons, Function.comp_apply]
      rw [BBCore.pull_x hK, BBCore.pull_y hK]
      rfl
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hL
      rw [dat.verts] at hv
      rcases List.mem_cons.mp hv with h | h
      · rw [h]
        exact pullList_ne_nil_of_mem K.flag List.mem_cons_self hex
      rcases List.mem_cons.mp h with h | h
      · rw [h]
        exact pullList_ne_nil_of_mem K.flag List.mem_cons_self hey
      · obtain ⟨e, he⟩ := dat.surv_rest inv hK h List.mem_cons_self
        exact pullList_ne_nil_of_mem K.flag List.mem_cons_self he
  rw [lists, OpenCut.rootVerts, vertsOf_of_heads]
  · simp only [OState.bbDataG, List.map_filterMap, pullTo_map, List.filterMap_map]
    rfl
  · intro l hl r rest' hl'
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hl
    replace hl' : pullList K.flag (v.root :: v.ds) = r :: rest' := hl'
    have head : st.black (K.flag r) = true := by
      rcases List.mem_cons.mp hv with h | h
      · rw [h] at hl'
        change pullList K.flag (st.bbRx pl :: (pl.dsX ++ [st.bbH₂ pl])) = r :: rest' at hl'
        rw [← hex, pullList_cons_image] at hl'
        obtain ⟨rfl, -⟩ := List.cons.inj hl'
        rw [hex]
        exact inv.root_black dat.memX
      rcases List.mem_cons.mp h with h | h
      · rw [h] at hl'
        change pullList K.flag (st.bbRy pl :: (pl.dsY ++ [st.bbH₁ pl])) = r :: rest' at hl'
        rw [← hey, pullList_cons_image] at hl'
        obtain ⟨rfl, -⟩ := List.cons.inj hl'
        rw [hey]
        exact inv.root_black dat.memY
      · obtain ⟨e, he⟩ := dat.surv_rest inv hK h List.mem_cons_self
        rw [← he, pullList_cons_image] at hl'
        obtain ⟨rfl, -⟩ := List.cons.inj hl'
        rw [he]
        exact inv.root_black (dat.memRest h)
    show (!K.colouring.faceColour r) = true
    rw [K.faceColour r, st.root_colour head]
    rfl

end Records

section RecordsInner

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : BBData st pl)
  (move : BigonAt st.S st.OuterP pl.e₁)

include inv dat in
/-- The ends of the bigon are not the last darts of the runs of `W₁` and `W₂`. -/
theorem BBData.runs_off : st.bbRe₁ pl ∉ pl.w₁ :: pl.L₁ ∧ st.bbRe₂ pl ∉ pl.w₂ :: pl.L₂ :=
  ⟨fun h => (List.nodup_append.mp (inv.records.whiteCycle _ dat.memW₁).1.nodup).2.2 _ h _
      (List.mem_singleton_self _) rfl,
    fun h => (List.nodup_append.mp (inv.records.whiteCycle _ dat.memW₂).1.nodup).2.2 _ h _
      (List.mem_singleton_self _) rfl⟩

include inv dat move in
/-- The merged face of the cut is the run of `W₁` followed by the run of `W₂`. -/
theorem BBData.bb_mergedFace : move.mergedFace st.C (pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl])
    (pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl]) = pullList (move.cut st.C).flag (pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂) := by
  unfold BigonAt.mergedFace
  rw [show st.S.right pl.e₁ = st.bbRe₁ pl from rfl, show st.S.right (facePerm st.S pl.e₁) = st.bbRe₂ pl from rfl,
    cutAt_last (dat.runs_off inv).1, cutAt_last (dat.runs_off inv).2]

include inv dat move in
/-- **The inner white faces after the move** are the inner white faces of the cut. -/
theorem BBData.bb_whites_eq :
    (st.bbData Kt move).whites.map (·.ds) = (st.whites.map (·.ds)).flatMap (move.facesAfter st.C
      (pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl]) (pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl]) (facePieces st.pieces)) := by
  have w₂m : st.bbRe₂ pl ∈ (st.whites.map (·.ds)).flatten :=
    List.mem_flatten.mpr ⟨_, dat.memW₂, List.mem_append_right _ (List.mem_singleton_self _)⟩
  have notOut : st.S.right (facePerm st.S pl.e₁) ∉ (facePieces st.pieces).flatten := inv.face_parts.2.2.2 _ w₂m
  have a₁ : st.S.right pl.e₁ ∈ pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl] := List.mem_append_right _ (List.mem_singleton_self _)
  have b₂ : st.S.right (facePerm st.S pl.e₁) ∈ pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl] :=
    List.mem_append_right _ (List.mem_singleton_self _)
  have a₂ : st.S.right pl.e₁ ∉ pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl] := fun h =>
    dat.faces_apart inv move (inv.face_eq dat.memFaces_W₁ dat.memFaces_W₂ a₁ h)
  have hrest : ∀ L ∈ pl.restW.map (·.ds), move.facesAfter st.C (pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl])
      (pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl]) (facePieces st.pieces) L = [pullList (move.cut st.C).flag L] := by
    intro L hL
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hL
    rw [move.facesAfter_other st.C (fun h => (dat.restW_apart inv hw h).1 a₁)
      (fun h => (dat.restW_apart inv hw h).2 b₂)]
    unfold nonemptyPull
    rw [ite_eq_right (pullList_ne_nil_of_all _ (inv.records.whiteCycle _ (dat.memRestW hw)).1.ne_nil fun x hx =>
      dat.surv_restW inv move hw hx)]
  rw [dat.whites, List.map_cons, List.map_cons, List.flatMap_cons, List.flatMap_cons, move.facesAfter_first st.C a₁,
    ite_eq_right notOut, move.facesAfter_second st.C a₂ b₂, ite_eq_right notOut, List.flatMap_congr hrest,
    dat.bb_mergedFace inv move]
  simp only [OState.bbData, OState.bbDataG, List.map_cons, List.map_map, List.singleton_append,
    List.nil_append]
  congr 1
  induction pl.restW with
  | nil => rfl
  | cons w ws ih => simp only [List.map_cons, List.flatMap_cons, List.singleton_append, ih, Function.comp_apply]

include inv dat move in
/-- **The outer faces after the move** are the outer faces of the cut. -/
theorem BBData.bb_outers_eq :
    facePieces (st.bbData Kt move).pieces = (facePieces st.pieces).flatMap (move.facesAfter st.C
      (pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl]) (pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl]) (facePieces st.pieces)) := by
  rw [List.flatMap_congr fun L hL => move.facesAfter_other st.C (fun h => (dat.piece_apart inv hL h).1 rfl)
      (fun h => (dat.piece_apart inv hL h).2 rfl),
    flatMap_nonemptyPull_eq_map _ fun L hL => pullList_ne_nil_of_all _ (inv.records.outerCycle L hL).1.ne_nil
      fun x hx => dat.surv_piece inv move hL hx]
  exact facePieces_map_pullTo _ _

include inv dat move in
/-- **The records after the move.** -/
theorem BBData.bb_records : RecInv (move.cut st.C).map (move.cut st.C).colouring
    ((st.bbData Kt move).verts.map fun v => (v.root, v.ds)) (st.bbData Kt move).blacks
    ((st.bbData Kt move).whites.map (·.ds)) (facePieces (st.bbData Kt move).pieces) := by
  rw [dat.bb_verts_eq inv move.bbCut, dat.bb_blacks_eq inv move (pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl])
    (pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl]) (facePieces st.pieces), dat.bb_whites_eq inv move, dat.bb_outers_eq inv move]
  exact move.recInv st.C inv.records dat.memFaces_W₁ (List.mem_append_right _ (List.mem_singleton_self _))
    dat.memFaces_W₂ (List.mem_append_right _ (List.mem_singleton_self _))

end RecordsInner

/-! ### The names after the move -/

section Names

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : BBBase st pl)
  {K : OpenCut st.S st.C} (hK : st.BBCut pl K)

include inv in
/-- **The black corners after the move have distinct names**: the names are kept. -/
theorem BBCore.bb_cname_inj {ws : List (WRec D)} {ps : List (Piece D)} {om : List ℕ → ℂ} :
    ∀ e e', (st.bbNextG pl Kt K ws ps om).black e = true → (st.bbNextG pl Kt K ws ps om).black e' = true →
      (st.bbNextG pl Kt K ws ps om).cname e = (st.bbNextG pl Kt K ws ps om).cname e' → e = e' := by
  intro e e' he he' h
  rw [OState.bbNextG, OState.onCut_black] at he he'
  exact K.flag.injective (inv.cname_inj _ _ he he' h)

include inv in
/-- **The black corners after the move are not named as marks.** -/
theorem BBCore.bb_cname_mark {ws : List (WRec D)} {ps : List (Piece D)} {om : List ℕ → ℂ} :
    ∀ e, (st.bbNextG pl Kt K ws ps om).black e = true →
      (st.bbNextG pl Kt K ws ps om).cname e ≠ markOne ∧ (st.bbNextG pl Kt K ws ps om).cname e ≠ markTwo := by
  intro e he
  rw [OState.bbNextG, OState.onCut_black] at he
  exact inv.cname_mark _ he

include inv dat hK in
/-- **The summed names after the move** are the names of the corners of the black faces after the move. -/
theorem BBBase.bb_corners {ws : List (WRec D)} {ps : List (Piece D)} {om : List ℕ → ℂ} :
    (st.bbNextG pl Kt K ws ps om).corners.Perm ((st.bbNextG pl Kt K ws ps om).blacks.flatten.map
      fun e => (st.bbNextG pl Kt K ws ps om).cname ((st.bbNextG pl Kt K ws ps om).S.right e)) := by
  have survB : ∀ x ∈ pl.restB.flatten, ∃ e, K.flag e = x := fun x hx => by
    obtain ⟨L, hL, hxL⟩ := List.mem_flatten.mp hx
    exact dat.surv_restB inv hK hL hxL
  have rhs : (st.bbNextG pl Kt K ws ps om).blacks.flatten.map (fun e => (st.bbNextG pl Kt K ws ps om).cname
      ((st.bbNextG pl Kt K ws ps om).S.right e)) = pl.restB.flatten.map fun x => st.cname (st.S.right x) := by
    change ((pl.restB.map (pullList K.flag)).flatten.map
      fun e => st.cname (K.flag (K.map.right e))) = _
    rw [flatten_map_pullList, ← map_pullList_of_surv K.flag (fun x => st.cname (st.S.right x)) survB]
    refine List.map_congr_left fun e _ => ?_
    rw [K.mate e]
  rw [rhs]
  change ((st.corners.erase (st.cname (st.bbRe₂ pl))).erase (st.cname (st.bbRe₁ pl))).Perm _
  have old : st.corners.Perm (st.cname (st.bbRe₁ pl) :: st.cname (st.bbRe₂ pl) ::
      pl.restB.flatten.map fun x => st.cname (st.S.right x)) := by
    have h := inv.corners
    rw [dat.blacks] at h
    simp only [List.flatten_cons, List.cons_append, List.nil_append, List.map_cons] at h
    exact h
  have ne := dat.names_re inv
  have e₂ : ((st.cname (st.bbRe₁ pl) :: st.cname (st.bbRe₂ pl) :: pl.restB.flatten.map fun x =>
      st.cname (st.S.right x)).erase (st.cname (st.bbRe₂ pl))).erase (st.cname (st.bbRe₁ pl)) =
      pl.restB.flatten.map fun x => st.cname (st.S.right x) := by
    rw [List.erase_cons_tail (by simpa using fun h => ne h.symm), List.erase_cons_head, List.erase_cons_head]
  exact ((old.erase _).erase _).trans (List.Perm.of_eq e₂)

end Names

section NamesCore

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : BBCore st pl)
  {K : OpenCut st.S st.C} (hK : st.BBCut pl K)

include inv dat hK in
/-- After the black-black move, the corners are a permutation of the corner names of the black
    faces. -/
theorem BBCore.bb_corners {ws : List (WRec D)} {ps : List (Piece D)} {om : List ℕ → ℂ} :
    (st.bbNextG pl Kt K ws ps om).corners.Perm ((st.bbNextG pl Kt K ws ps om).blacks.flatten.map
      fun e => (st.bbNextG pl Kt K ws ps om).cname ((st.bbNextG pl Kt K ws ps om).S.right e)) :=
  dat.toBase.bb_corners inv hK

end NamesCore

end SymPlGH.Decision.Even.Open
