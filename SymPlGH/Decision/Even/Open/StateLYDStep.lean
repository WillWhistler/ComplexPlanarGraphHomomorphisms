module

public import SymPlGH.Decision.Even.Open.StateLYD
public import SymPlGH.Decision.Even.Open.StateBDNorm

/-!
# A black leaf petal whose two ends have degree two, as a step between frames

Lemma 14.9 (the shaded leaf: the hub of degree two carries a mark and becomes a detached tree, and the
scalar is retained) and Theorem 42.1 (a detached marked tree is retained), with the data `LYDCore`. The outer
region holds `W` alone or with one other piece (`LYDCore.pieces_cases`); `x` carries the mark of the slot of `W`
(`OState.bdMark_of_one`, `OState.bdMark_of_not_one`). After the move the outer pieces are `W` replaced by the detached
tree of `x` (`OState.lydPieces`), read from the marks as the old outer reading with the block of the closed tree of `y`
replaced by the new legs of the graft at `P_x` (`LYDCore.lyd_outer_replace`), and the outer map retires the closed tree
of `y` (`OState.lydOM`). The regions after the move are the detached tree times the old regions with the closed tree
retired (`LYDCore.lyd_region`, from `bl_region_outer_mul`), so the frame of the state and the frame after the move form
the step `LPStepYD` (`LYDCore.lydStep`), and at mark colours below `q` the move divides the value by `q`
(`OState.value_lydNext`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

namespace OState

variable (st : OState D) (pl : BBPlan D) (Kt : OpenKit) (K : OpenCut st.S st.C)

/-- **The outer map after a black leaf petal whose two ends have degree two**: the closed tree of `y` retired into
the old outer map, read by the names of the legs of the outer readings before and after the move. -/
def lydOM : List ℕ → ℂ :=
  st.blOuterMap pl Kt true (itemLegs st.frame.outerReading)
    (itemLegs (st.blNext pl Kt true K st.whites (st.lydPieces pl Kt) st.outerMap).frame.outerReading) st.outerMap

variable {pl}

/-- **The state after a black leaf petal whose two ends have degree two**: the records of the other vertices, the
detached tree of `x` in place of `W`, the closed tree of `y` retired into the outer map. -/
abbrev lydNext (move : LeafAt st.S st.OuterP st.markedP (st.blU pl true)) : OState (move.cut st.C).Dart :=
  st.blNext pl Kt true (move.cut st.C) st.whites (st.lydPieces pl Kt) (st.lydOM pl Kt (move.cut st.C))

end OState

/-- The face replaced in a list of pieces gives the new pieces. -/
theorem Piece.splitFace_self {E : Type} [DecidableEq E] (old : List E) (new : List (Piece E)) :
    Piece.splitFace old new (Piece.face old) = new := by
  simp [Piece.splitFace]

/-- A piece other than the face replaced is kept. -/
theorem Piece.splitFace_ne {E : Type} [DecidableEq E] {old : List E} {new : List (Piece E)} {P : Piece E}
    (h : P ≠ Piece.face old) : Piece.splitFace old new P = [P] := by
  cases P with
  | face L =>
      simp only [Piece.splitFace]
      rw [ite_eq_right fun e => h (by rw [e])]
  | tree m t => rfl

/-- **The mark of `x` is `markOne`** when its white corner reads it. -/
theorem OState.bdMark_of_one {st : OState D} {pl : BBPlan D} (h : Sum.inr markOne ∈ st.seg pl.e₁) :
    st.bdMark pl = markOne := by
  unfold OState.bdMark OState.bdFirst
  rw [ite_eq_left (decide_eq_true h)]

/-- **The mark of `x` is `markTwo`** when its white corner does not read `markOne`. -/
theorem OState.bdMark_of_not_one {st : OState D} {pl : BBPlan D} (h : Sum.inr markOne ∉ st.seg pl.e₁) :
    st.bdMark pl = markTwo := by
  unfold OState.bdMark OState.bdFirst
  rw [ite_eq_right fun h' => h (of_decide_eq_true h')]

/-! ### The outer pieces -/

section Pieces

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : LYDCore st pl)

include inv dat in
/-- **The outer pieces of the digon**: `W` alone, reading both marks, or `W` and one other piece, in either order. -/
theorem LYDCore.pieces_cases :
    (st.pieces = [Piece.face [st.bbRe₂ pl, st.bbRe₁ pl]] ∧
      Sum.inr markOne ∈ st.deco.pieceReading (Piece.face [st.bbRe₂ pl, st.bbRe₁ pl]) ∧
      Sum.inr markTwo ∈ st.deco.pieceReading (Piece.face [st.bbRe₂ pl, st.bbRe₁ pl])) ∨
    (∃ P₂, st.pieces = [Piece.face [st.bbRe₂ pl, st.bbRe₁ pl], P₂] ∧
      P₂ ≠ Piece.face [st.bbRe₂ pl, st.bbRe₁ pl] ∧
      Sum.inr markOne ∈ st.deco.pieceReading (Piece.face [st.bbRe₂ pl, st.bbRe₁ pl]) ∧
      Sum.inr markTwo ∈ st.deco.pieceReading P₂) ∨
    (∃ P₁, st.pieces = [P₁, Piece.face [st.bbRe₂ pl, st.bbRe₁ pl]] ∧
      P₁ ≠ Piece.face [st.bbRe₂ pl, st.bbRe₁ pl] ∧
      Sum.inr markOne ∈ st.deco.pieceReading P₁ ∧
      Sum.inr markTwo ∈ st.deco.pieceReading (Piece.face [st.bbRe₂ pl, st.bbRe₁ pl])) := by
  have hW := dat.piece
  rcases inv.pieces_shape with ⟨P, h, h₁, h₂⟩ | ⟨P₁, P₂, h, h₁, h₂⟩
  · rw [h, List.mem_singleton] at hW
    subst hW
    exact .inl ⟨h, h₁, h₂⟩
  · have nfaces := inv.records.faces_nodup
    rw [h] at nfaces
    rw [h] at hW
    rcases List.mem_cons.mp hW with e | e
    · subst e
      refine .inr (.inl ⟨P₂, h, fun e => ?_, h₁, h₂⟩)
      subst e
      exact not_nodup_of_pair nfaces
    · rw [List.mem_singleton] at e
      subst e
      refine .inr (.inr ⟨P₁, h, fun e => ?_, h₁, h₂⟩)
      subst e
      exact not_nodup_of_pair nfaces

include inv dat in
/-- The inner white faces are not `W`. -/
theorem LYDCore.white_ne_W {L' : List D} (hL' : L' ∈ st.whites.map (·.ds)) : L' ≠ [st.bbRe₂ pl, st.bbRe₁ pl] := by
  intro e
  rw [e] at hL'
  exact inv.face_parts.2.2.2 (st.bbRe₂ pl) (List.mem_flatten.mpr ⟨_, hL', List.mem_cons_self⟩)
    (List.mem_flatten.mpr ⟨_, mem_facePieces dat.piece, List.mem_cons_self⟩)

variable {K : OpenCut st.S st.C} (hK : st.BBCut pl K)

include inv dat hK in
/-- **The darts of a face other than `W` survive the cut.** -/
theorem LYDCore.surv_face {L' : List D} (hL' : L' ∈ st.whites.map (·.ds) ++ facePieces st.pieces)
    (hne : L' ≠ [st.bbRe₂ pl, st.bbRe₁ pl]) : ∀ z ∈ L', ∃ e, K.flag e = z :=
  dat.toBL.surv_face_of_mem inv dat.memW (st.lyd_memU pl) (st.lyd_memR pl) hK hL' hne

include inv dat in
/-- **A face other than `W` reads as before the move.** -/
theorem LYDCore.reading_other {L' : List D} (hL' : L' ∈ st.whites.map (·.ds) ++ facePieces st.pieces)
    (hne : L' ≠ [st.bbRe₂ pl, st.bbRe₁ pl]) : (st.bbDeco pl Kt).reading L' = st.deco.reading L' :=
  inv.bl_reading_other_of_mem dat.memW (st.lyd_memU pl) (st.lyd_memR pl) hL' hne

include inv dat hK in
/-- **The inner white faces after the move at the original addresses** are kept. -/
theorem LYDCore.frameD_whites {ps : List (Piece D)} {om : List ℕ → ℂ} :
    (st.frameD K (st.blData pl Kt true K st.whites ps om)).whites = st.whites := by
  show (st.whites.map (fun w => (⟨pullList K.flag w.ds, w.R⟩ : WRec _))).map
    (fun w => (⟨w.ds.map K.flag, w.R⟩ : WRec D)) = _
  rw [List.map_map]
  conv_rhs => rw [← List.map_id st.whites]
  refine List.map_congr_left fun w' hw' => ?_
  have hL' : w'.ds ∈ st.whites.map (·.ds) := List.mem_map_of_mem hw'
  simp only [Function.comp_apply, id]
  rw [pullList_map_of_surv _ (dat.surv_face inv hK (List.mem_append_left _ hL') (dat.white_ne_W inv hL'))]

include inv dat hK in
/-- **A piece other than `W` reads as before the move.** -/
theorem LYDCore.pieceReading_other {ws : List (WRec D)} {om : List ℕ → ℂ} {P : Piece D} (hP : P ∈ st.pieces)
    (hne : P ≠ Piece.face [st.bbRe₂ pl, st.bbRe₁ pl]) :
    (st.blNext pl Kt true K ws (st.lydPieces pl Kt) om).deco.pieceReading (P.pullTo K.flag) =
      st.deco.pieceReading P := by
  rw [OState.blNext, OState.onCut_pieceReading _ _ _ rfl]
  cases P with
  | face L' =>
      have hL' : L' ∈ facePieces st.pieces := mem_facePieces hP
      have hne' : L' ≠ [st.bbRe₂ pl, st.bbRe₁ pl] := fun e => hne (by rw [e])
      simp only [Piece.pullTo, Piece.map]
      rw [pullList_map_of_surv _ (dat.surv_face inv hK (List.mem_append_right _ hL') hne')]
      exact dat.reading_other inv (List.mem_append_right _ hL') hne'
  | tree m t => rfl

end Pieces

/-! ### The outer reading after the move -/

section OuterRead

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : LYDCore st pl)
  {K : OpenCut st.S st.C} (hK : st.BBCut pl K)

include inv dat in
/-- **The reading of `W` around the block** of the closed tree of `y`: the fringes of `e₁` before it, the white corner
of `x` after it. -/
theorem LYDCore.reading_W_block (hm : ¬ st.markedP (st.blU pl true)) :
    st.deco.pieceReading (Piece.face [st.bbRe₂ pl, st.bbRe₁ pl]) =
      (st.deco.fringeLegs pl.e₁).map Sum.inl ++ (st.blK pl true).map Sum.inl ++ st.seg pl.e₁ := by
  have hy : st.seg (st.bbE₂ pl) = (itemLegs (st.seg (st.bbE₂ pl))).map Sum.inl := dat.toBL.seg_u_legs inv hm
  show st.deco.reading [st.bbRe₂ pl, st.bbRe₁ pl] = _
  rw [st.lyd_reading_W pl, hy]
  simp only [OState.blK, List.map_append, List.append_assoc]
  rfl

include inv dat hK in
/-- **The outer reading after the move**: read from the marks, the block of the closed tree of `y` replaced by the
new legs of the graft at `P_x`, away from the marks. -/
theorem LYDCore.lyd_outer_replace (fresh : BBFresh Kt st pl) (hm : ¬ st.markedP (st.blU pl true))
    (hmo : st.MarksOnce) {om : List ℕ → ℂ} :
    ∃ A B, st.frame.outerReading = A ++ (st.blK pl true).map Sum.inl ++ B ∧
      (st.blNext pl Kt true K st.whites (st.lydPieces pl Kt) om).frame.outerReading =
        A ++ (pl.blC₁ true ++ (pl.blC₂ true).reverse).map Sum.inl ++ B := by
  have h₁ := dat.reading_W_block inv hm
  have markOff : ∀ k, Sum.inr k ∈ st.deco.pieceReading (Piece.face [st.bbRe₂ pl, st.bbRe₁ pl]) →
      Sum.inr k ∈ (st.deco.fringeLegs pl.e₁).map Sum.inl ++ st.seg pl.e₁ :=
    fun k hk => List.mem_append_right _ (dat.marks_W inv hm hk)
  have tree : ∀ n, st.bdMark pl = n →
      (st.blNext pl Kt true K st.whites (st.lydPieces pl Kt) om).deco.pieceReading
          ((Piece.tree (st.bdMark pl) (st.bdTree pl Kt)).pullTo K.flag) =
        (st.bdTree pl Kt).items ++ [Sum.inr n] := fun n hn => by
    rw [← hn]
    rfl
  have rd : ∀ n, st.bdMark pl = n →
      afterMark ((st.bdTree pl Kt).items ++ [Sum.inr n]) n =
        afterMark ((st.deco.fringeLegs pl.e₁).map Sum.inl ++ (pl.blC₁ true ++ (pl.blC₂ true).reverse).map Sum.inl ++
          st.seg pl.e₁) n := fun n hn => by
    rw [← hn]
    exact dat.bdTree_reading inv fresh hm
  have hp : (st.blNext pl Kt true K st.whites (st.lydPieces pl Kt) om).frame.pieces =
      (st.lydPieces pl Kt).map (Piece.pullTo K.flag) := rfl
  have flatW : ∀ ps : List (Piece D), (Piece.face [st.bbRe₂ pl, st.bbRe₁ pl] :: ps).flatMap
      (Piece.splitFace [st.bbRe₂ pl, st.bbRe₁ pl] [Piece.tree (st.bdMark pl) (st.bdTree pl Kt)]) =
        Piece.tree (st.bdMark pl) (st.bdTree pl Kt) ::
          ps.flatMap (Piece.splitFace [st.bbRe₂ pl, st.bbRe₁ pl]
            [Piece.tree (st.bdMark pl) (st.bdTree pl Kt)]) := fun ps => by
    rw [List.flatMap_cons, Piece.splitFace_self]
    rfl
  rcases dat.pieces_cases inv with ⟨h, hm₁, -⟩ | ⟨P₂, h, hne, hm₁, -⟩ | ⟨P₁, h, hne, hP₁m, hm₂⟩
  · have e₁ := OState.bdMark_of_one (dat.marks_W inv hm hm₁)
    have hl : st.lydPieces pl Kt = [Piece.tree (st.bdMark pl) (st.bdTree pl Kt)] := by
      unfold OState.lydPieces
      rw [h, flatW]
      rfl
    obtain ⟨A', B', r₁, r₂⟩ := afterMark_replace ((st.deco.fringeLegs pl.e₁).map Sum.inl) (st.seg pl.e₁)
      ((st.blK pl true).map Sum.inl) ((pl.blC₁ true ++ (pl.blC₂ true).reverse).map Sum.inl) markOne
      (markOff _ hm₁) (inr_not_mem_map_inl _ _) (inr_not_mem_map_inl _ _)
    refine ⟨A', B', ?_, ?_⟩
    · rw [Frame.outerReading_one (fr := st.frame) h]
      show afterMark (st.deco.pieceReading (Piece.face [st.bbRe₂ pl, st.bbRe₁ pl])) markOne = _
      rw [h₁, r₁]
    · rw [Frame.outerReading_one (show (st.blNext pl Kt true K st.whites (st.lydPieces pl Kt) om).frame.pieces =
        [(Piece.tree (st.bdMark pl) (st.bdTree pl Kt)).pullTo K.flag] by rw [hp, hl, List.map_cons, List.map_nil])]
      show afterMark ((st.blNext pl Kt true K st.whites (st.lydPieces pl Kt) om).deco.pieceReading
        ((Piece.tree (st.bdMark pl) (st.bdTree pl Kt)).pullTo K.flag)) markOne = _
      rw [tree markOne e₁, rd markOne e₁, r₂]
  · have e₁ := OState.bdMark_of_one (dat.marks_W inv hm hm₁)
    have hl : st.lydPieces pl Kt = [Piece.tree (st.bdMark pl) (st.bdTree pl Kt), P₂] := by
      unfold OState.lydPieces
      rw [h, flatW, List.flatMap_cons, Piece.splitFace_ne hne]
      rfl
    have hP₂ : P₂ ∈ st.pieces := by rw [h]; exact List.mem_cons_of_mem _ List.mem_cons_self
    obtain ⟨A', B', r₁, r₂⟩ := afterMark_replace ((st.deco.fringeLegs pl.e₁).map Sum.inl) (st.seg pl.e₁)
      ((st.blK pl true).map Sum.inl) ((pl.blC₁ true ++ (pl.blC₂ true).reverse).map Sum.inl) markOne
      (markOff _ hm₁) (inr_not_mem_map_inl _ _) (inr_not_mem_map_inl _ _)
    refine ⟨A', B' ++ afterMark (st.deco.pieceReading P₂) markTwo, ?_, ?_⟩
    · rw [Frame.outerReading_two (fr := st.frame) h]
      show afterMark (st.deco.pieceReading (Piece.face [st.bbRe₂ pl, st.bbRe₁ pl])) markOne ++
        afterMark (st.deco.pieceReading P₂) markTwo = _
      rw [h₁, r₁]
      simp only [List.append_assoc]
    · rw [Frame.outerReading_two (show (st.blNext pl Kt true K st.whites (st.lydPieces pl Kt) om).frame.pieces =
        [(Piece.tree (st.bdMark pl) (st.bdTree pl Kt)).pullTo K.flag, P₂.pullTo K.flag] by
          rw [hp, hl, List.map_cons, List.map_cons, List.map_nil])]
      show afterMark ((st.blNext pl Kt true K st.whites (st.lydPieces pl Kt) om).deco.pieceReading
          ((Piece.tree (st.bdMark pl) (st.bdTree pl Kt)).pullTo K.flag)) markOne ++
        afterMark ((st.blNext pl Kt true K st.whites (st.lydPieces pl Kt) om).deco.pieceReading
          (P₂.pullTo K.flag)) markTwo = _
      rw [tree markOne e₁, rd markOne e₁, r₂, dat.pieceReading_other inv hK hP₂ hne]
      simp only [List.append_assoc]
  · have hP₁ : P₁ ∈ st.pieces := by rw [h]; exact List.mem_cons_self
    have notOne : Sum.inr markOne ∉ st.seg pl.e₁ := fun hin => by
      have nd : (itemRights st.frame.outerReading).Nodup := hmo.nodup_iff.mpr (by decide)
      rw [Frame.outerReading_two (fr := st.frame) h, itemRights_append] at nd
      have a : markOne ∈ itemRights (afterMark (st.deco.pieceReading P₁) markOne) :=
        (itemRights_afterMark _ _).mem_iff.mpr (mem_itemRights.mpr hP₁m)
      have b : markOne ∈ itemRights (afterMark (st.deco.pieceReading
          (Piece.face [st.bbRe₂ pl, st.bbRe₁ pl])) markTwo) :=
        (itemRights_afterMark _ _).mem_iff.mpr (mem_itemRights.mpr (by rw [h₁]; exact List.mem_append_right _ hin))
      exact (List.nodup_append.mp nd).2.2 _ a _ b rfl
    have e₂ := OState.bdMark_of_not_one notOne
    have hl : st.lydPieces pl Kt = [P₁, Piece.tree (st.bdMark pl) (st.bdTree pl Kt)] := by
      unfold OState.lydPieces
      rw [h, List.flatMap_cons, Piece.splitFace_ne hne, flatW]
      rfl
    obtain ⟨A', B', r₁, r₂⟩ := afterMark_replace ((st.deco.fringeLegs pl.e₁).map Sum.inl) (st.seg pl.e₁)
      ((st.blK pl true).map Sum.inl) ((pl.blC₁ true ++ (pl.blC₂ true).reverse).map Sum.inl) markTwo
      (markOff _ hm₂) (inr_not_mem_map_inl _ _) (inr_not_mem_map_inl _ _)
    refine ⟨afterMark (st.deco.pieceReading P₁) markOne ++ A', B', ?_, ?_⟩
    · rw [Frame.outerReading_two (fr := st.frame) h]
      show afterMark (st.deco.pieceReading P₁) markOne ++
        afterMark (st.deco.pieceReading (Piece.face [st.bbRe₂ pl, st.bbRe₁ pl])) markTwo = _
      rw [h₁, r₁]
      simp only [List.append_assoc]
    · rw [Frame.outerReading_two (show (st.blNext pl Kt true K st.whites (st.lydPieces pl Kt) om).frame.pieces =
        [P₁.pullTo K.flag, (Piece.tree (st.bdMark pl) (st.bdTree pl Kt)).pullTo K.flag] by
          rw [hp, hl, List.map_cons, List.map_cons, List.map_nil])]
      show afterMark ((st.blNext pl Kt true K st.whites (st.lydPieces pl Kt) om).deco.pieceReading
          (P₁.pullTo K.flag)) markOne ++
        afterMark ((st.blNext pl Kt true K st.whites (st.lydPieces pl Kt) om).deco.pieceReading
          ((Piece.tree (st.bdMark pl) (st.bdTree pl Kt)).pullTo K.flag)) markTwo = _
      rw [tree markTwo e₂, rd markTwo e₂, r₂, dat.pieceReading_other inv hK hP₁ hne]
      simp only [List.append_assoc]

end OuterRead

/-! ### The regions after the move and the step -/

section Region

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : LYDCore st pl)
  {K : OpenCut st.S st.C} (hK : st.BBCut pl K)

include inv dat in
/-- **The tensors of the outer pieces after the move**: the detached tree in place of `W`, the others kept. -/
theorem LYDCore.lyd_pieceVals {om : List ℕ → ℂ} (κ ℓ : ℕ → ℕ) :
    ((st.frameD K (st.blData pl Kt true K st.whites (st.lydPieces pl Kt) om)).pieces.map
        fun Q => pieceVal Kt Q κ ℓ).prod =
      (st.bdTree pl Kt).val (Kt.strand false) (κ (st.bdMark pl)) κ ℓ *
        (st.pieces.map fun Q => pieceVal Kt Q κ ℓ).prod := by
  have hv : ∀ P : Piece D, pieceVal Kt ((P.pullTo K.flag).map K.flag) κ ℓ = pieceVal Kt P κ ℓ := fun P => by
    cases P <;> rfl
  have e : (((st.lydPieces pl Kt).map (Piece.pullTo K.flag)).map (Piece.map K.flag)).map
      (fun Q => pieceVal Kt Q κ ℓ) = (st.lydPieces pl Kt).map fun Q => pieceVal Kt Q κ ℓ := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun P _ => hv P
  show ((((st.lydPieces pl Kt).map (Piece.pullTo K.flag)).map (Piece.map K.flag)).map
    fun Q => pieceVal Kt Q κ ℓ).prod = _
  rw [e]
  have flatW : ∀ ps : List (Piece D), (Piece.face [st.bbRe₂ pl, st.bbRe₁ pl] :: ps).flatMap
      (Piece.splitFace [st.bbRe₂ pl, st.bbRe₁ pl] [Piece.tree (st.bdMark pl) (st.bdTree pl Kt)]) =
        Piece.tree (st.bdMark pl) (st.bdTree pl Kt) ::
          ps.flatMap (Piece.splitFace [st.bbRe₂ pl, st.bbRe₁ pl]
            [Piece.tree (st.bdMark pl) (st.bdTree pl Kt)]) := fun ps => by
    rw [List.flatMap_cons, Piece.splitFace_self]
    rfl
  have hW : pieceVal Kt (Piece.face [st.bbRe₂ pl, st.bbRe₁ pl] : Piece D) κ ℓ = 1 := rfl
  have hT : pieceVal Kt (Piece.tree (st.bdMark pl) (st.bdTree pl Kt) : Piece D) κ ℓ =
      (st.bdTree pl Kt).val (Kt.strand false) (κ (st.bdMark pl)) κ ℓ := rfl
  unfold OState.lydPieces
  rcases dat.pieces_cases inv with ⟨h, -, -⟩ | ⟨P₂, h, hne, -, -⟩ | ⟨P₁, h, hne, -, -⟩
  · rw [h, flatW]
    simp only [List.flatMap_nil, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hW, hT]
    ring
  · rw [h, flatW, List.flatMap_cons, Piece.splitFace_ne hne]
    simp only [List.flatMap_nil, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.cons_append,
      List.nil_append, hW, hT]
    ring
  · rw [h, List.flatMap_cons, Piece.splitFace_ne hne, flatW]
    simp only [List.flatMap_nil, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.cons_append,
      List.nil_append, hW, hT]
    ring

include inv dat hK in
/-- **The regions after a black leaf petal whose two ends have degree two** (the field `region` of `LPStepYD`): the
detached tree of `x` times the old regions with the closed tree of `y` retired into the outer map. -/
theorem LYDCore.lyd_region (fresh : BBFresh Kt st pl) (hm : ¬ st.markedP (st.blU pl true)) (hmo : st.MarksOnce)
    (κ ℓ' : ℕ → ℕ) :
    (st.frameD K (st.blData pl Kt true K st.whites (st.lydPieces pl Kt) (st.lydOM pl Kt K))).regionProd ℓ' *
      (st.frameD K (st.blData pl Kt true K st.whites (st.lydPieces pl Kt) (st.lydOM pl Kt K))).outerVal Kt κ ℓ' =
    (st.bdTree pl Kt).val (Kt.strand false) (κ (st.bdMark pl)) κ ℓ' *
      sumVars ((st.frameD K (st.blData pl Kt true K st.whites (st.lydPieces pl Kt) (st.lydOM pl Kt K))).ldim Kt)
        (st.blKc pl true)
        (fun ℓ'' => (∑ c : Fin Kt.q, (pl.blT true).val (Kt.strand true) c.val κ ℓ'' *
            (st.blG pl Kt true).val (Kt.strand true) c.val κ ℓ'') *
          (st.frame.regionProd ℓ'' * st.frame.outerVal Kt κ ℓ'' *
            (joinVal pl.zpx pl.zpy ℓ'' * joinVal pl.zLx pl.zLy ℓ''))) ℓ' := by
  obtain ⟨A, B, e₁, e₂⟩ := dat.lyd_outer_replace inv hK fresh hm hmo (om := st.outerMap)
  obtain ⟨hnd, hout⟩ := dat.toBL.outer_legs_around inv fresh e₁
  have hj : ∀ ℓ'' : ℕ → ℕ, joinVal pl.zpx pl.zpy ℓ'' * joinVal pl.zLx pl.zLy ℓ'' =
      joinVal (pl.blD₁ true) (pl.blC₁ true) ℓ'' * joinVal (pl.blD₂ true) (pl.blC₂ true) ℓ'' :=
    fun ℓ'' => (pl.bl_joins true ℓ'').symm
  simp only [hj]
  have hO : itemLegs st.frame.outerReading = itemLegs A ++ st.blK pl true ++ itemLegs B := by
    rw [e₁, itemLegs_append, itemLegs_append, itemLegs_map_inl]
  have hN : itemLegs (st.blNext pl Kt true K st.whites (st.lydPieces pl Kt) st.outerMap).frame.outerReading =
      itemLegs A ++ pl.blC₁ true ++ (pl.blC₂ true).reverse ++ itemLegs B := by
    rw [e₂, itemLegs_append, itemLegs_append, itemLegs_map_inl]
    simp only [List.append_assoc]
  have hR : (st.frameD K (st.blData pl Kt true K st.whites (st.lydPieces pl Kt) (st.lydOM pl Kt K))).outerReading =
      (st.blNext pl Kt true K st.whites (st.lydPieces pl Kt) st.outerMap).frame.outerReading :=
    Frame.outerReading_withDarts _ _ _ (OState.onCut_deco _ _ _) (OState.onCut_mate _ _ _ rfl)
  have hlegsC := dat.toBL.legs_closed inv fresh
  have inKc : ∀ n ∈ (pl.blT true).legs ++ (st.blG pl Kt true).legs, n ∈ st.blKc pl true := fun n hn => by
    rw [hlegsC] at hn
    unfold OState.blKc
    simp only [List.mem_append, List.mem_reverse] at hn ⊢
    tauto
  refine bl_region_outer_mul (Kt.strand true) κ ℓ' (itemLegs A) (st.blK pl true) (itemLegs B) (pl.blC₁ true)
    (pl.blC₂ true) (pl.blD₁ true) (pl.blD₂ true) (pl.blT true) (st.blG pl Kt true)
    ((st.bdTree pl Kt).val (Kt.strand false) (κ (st.bdMark pl)) κ ℓ') (dat.frameD_whites inv hK)
    (fun w' hw' => ⟨?_, ?_⟩) ?_ hO (by rw [hR, hN]) (dat.lyd_pieceVals inv κ ℓ') ?_
    (dat.toBL.blKc_nodup inv fresh) hout ?_ (dat.toBL.leavesU inv hm) (BLBase.leaves_g inv)
    (fun n hn => inKc n (List.mem_append_left _ hn)) (fun n hn => inKc n (List.mem_append_right _ hn))
  · have hL' : w'.ds ∈ st.whites.map (·.ds) := List.mem_map_of_mem hw'
    exact dat.reading_other inv (List.mem_append_left _ hL') (dat.white_ne_W inv hL')
  · have hL' : w'.ds ∈ st.whites.map (·.ds) := List.mem_map_of_mem hw'
    exact dat.toBL.Kc_off_face_of_mem inv fresh dat.memW (st.lyd_memU pl) (List.mem_append_left _ hL')
      (dat.white_ne_W inv hL')
  · show st.lydOM pl Kt K ((itemLegs (st.frameD K (st.blData pl Kt true K st.whites (st.lydPieces pl Kt)
      (st.lydOM pl Kt K))).outerReading).map ℓ') = _
    rw [hR, hN]
    unfold OState.lydOM
    rw [hO, hN]
    exact dat.toBL.blOuterMap_split inv fresh st.outerMap hnd hout (by simp only [List.length_map])
  · intro ℓ'' h
    show (st.pieces.map fun Q => pieceVal Kt Q κ ℓ'').prod = (st.pieces.map fun Q => pieceVal Kt Q κ ℓ').prod
    congr 1
    refine List.map_congr_left fun P hP => ?_
    cases P with
    | face L' => rfl
    | tree m t =>
        show t.val (Kt.strand false) (κ m) κ ℓ'' = t.val (Kt.strand false) (κ m) κ ℓ'
        exact CTree.val_congr_legs t _ κ fun n hn => h n (dat.toBL.Kc_off_piece inv fresh hP n hn)
  · have h := fresh.letters_c₁ true
    show (pl.blC₁ true).map (fun n => (st.ltr n).1) = (pl.blD₁ true).map (fun n => (st.ltr n).1)
    have e₁' : (pl.blC₁ true).map (fun n => (st.ltr n).1) = ((pl.blC₁ true).map st.ltr).map Prod.fst := by
      rw [List.map_map]; rfl
    have e₂' : (pl.blD₁ true).map (fun n => (st.ltr n).1) =
        (((pl.blD₁ true).map st.ltr).map flipLetter).map Prod.fst := by
      rw [List.map_map, List.map_map]; rfl
    rw [e₁', e₂', h]

include inv dat in
/-- The record of `x` is not the record of `y`. -/
theorem LYDCore.x_ne_y : (⟨st.bbRe₂ pl, [pl.e₁], pl.Tx⟩ : VRec D) ≠
    ⟨st.blR pl true, [st.blU pl true], pl.blT true⟩ := by
  intro e
  have nd := inv.verts_nodup
  rw [dat.verts] at nd
  exact (List.nodup_cons.mp nd).1 (by rw [e]; exact List.mem_cons_self)

include inv dat in
/-- The other records are not the record of `y`. -/
theorem LYDCore.rest_ne_y {v : VRec D} (hv : v ∈ pl.restV) : v ≠ ⟨st.blR pl true, [st.blU pl true], pl.blT true⟩ := by
  intro e
  have nd := inv.verts_nodup
  rw [dat.verts] at nd
  have e' : (⟨st.bbRe₁ pl, [st.bbE₂ pl], pl.Ty⟩ : VRec D) = v := e.symm
  exact (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 (by rw [e']; exact hv)

include inv dat in
/-- **The legs of the detached tree are no summed legs of the closed tree of `y`**: they are legs of `x` and of the
graft at `P_x`. -/
theorem LYDCore.bdTree_legs_off (fresh : BBFresh Kt st pl) (hm : ¬ st.markedP (st.blU pl true)) :
    ∀ n ∈ (st.bdTree pl Kt).legs, n ∉ st.blKc pl true := by
  intro n hn
  obtain ⟨P, Q, hPQ, -, -⟩ := dat.seg_x_split inv hm
  have il : ∀ t : CTree, t.legs = itemLegs t.items := CTree.legs_eq_items
  have hx : ∀ n ∈ itemLegs P ++ itemLegs Q, n ∉ st.blKc pl true := fun n hn' =>
    dat.toBL.Kc_off_tree inv fresh dat.memX (dat.x_ne_y inv) n (by
      rw [il, dat.itemsX inv, hPQ, itemLegs_append]
      rcases List.mem_append.mp hn' with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ h)
  rw [il, dat.bdTree_items inv hm hPQ, itemLegs_append, itemLegs_append] at hn
  rcases List.mem_append.mp hn with hn | hn
  · rcases List.mem_append.mp hn with hn | hn
    · exact hx n (List.mem_append_right _ hn)
    · exact dat.toBL.Kc_off_hub inv fresh n (by rw [il]; exact hn)
  · exact hx n (List.mem_append_left _ hn)

variable (move : LeafAt st.S st.OuterP st.markedP (st.blU pl true))

include inv dat move in
/-- **A black leaf petal whose two ends have degree two as a step between the frame of the state and the frame after
the move** (for Lemma 14.9). -/
def LYDCore.lydStep (fresh : BBFresh Kt st pl) (hm : ¬ st.markedP (st.blU pl true)) (hmo : st.MarksOnce) :
    LPStepYD Kt st.frame (st.frameD (move.cut st.C) (st.blData pl Kt true (move.cut st.C) st.whites
      (st.lydPieces pl Kt) (st.lydOM pl Kt (move.cut st.C)))) where
  e₁ := pl.e₁
  e₂ := st.bbE₂ pl
  re₁ := st.bbRe₁ pl
  re₂ := st.bbRe₂ pl
  m := st.bdMark pl
  restB := pl.restB
  restV := pl.restV
  dsx := [pl.e₁]
  dsu := [st.bbE₂ pl]
  Tx := pl.Tx
  Tu := pl.Ty
  Kc := st.blKc pl true
  nm := fresh.names
  verts := dat.verts
  verts' := dat.frameD_verts inv (dat.toBL.leafCut inv move) (ws := st.whites) (ps := st.lydPieces pl Kt)
    (om := st.lydOM pl Kt (move.cut st.C))
  blacks := dat.blacks
  blacks' := dat.toBBBase.frameD_blacks inv (dat.toBL.leafCut inv move) (ws := st.whites) (ps := st.lydPieces pl Kt)
    (om := st.lydOM pl Kt (move.cut st.C))
  right_e₁ := rfl
  right_e₂ := rfl
  shore_re₁ := dat.shore_re₁
  shore_re₂ := dat.shore_re₂ inv
  right' := rfl
  shore' := rfl
  cname' := rfl
  fringes_rest := fun _ _ => rfl
  corners := dat.toBBBase.step_corners inv
  cornersNodup := inv.corners_nodup
  legs := dat.toBL.bl_legs inv fresh
  legsNodup := fresh.legs_nodup inv
  ltr_old := fun _ _ => rfl
  zI_legs := inv.fringe_legs dat.bigon_flat.1
  zJ_legs := inv.fringe_legs dat.bigon_flat.2
  zI_dims := inv.interval_dims pl.e₁
  zJ_dims := inv.interval_dims (st.bbE₂ pl)
  mark_x := dat.leaves_x inv hm
  mark_is := st.bdMark_is pl
  mark_free := fun h => inv.mark_not_corner (st.bdMark_is pl) (List.mem_of_mem_erase (List.mem_of_mem_erase h))
  leaves_u := dat.toBL.leavesU inv hm
  fringe_leaves := fun e f hf => (inv.fringe_ok e f hf).1
  rest_verts := fun v hv => by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := dat.toEnds.rest_verts inv fresh v hv
    exact ⟨h₁, h₂, h₃, fun n hn => ⟨h₄ n hn, dat.toBL.Kc_off_tree inv fresh (dat.toEnds.memRest hv)
      (dat.rest_ne_y inv hv) n hn⟩⟩
  rest_host := fun e he => by
    obtain ⟨h₁, h₂, h₃⟩ := dat.toBBBase.rest_host inv fresh e he
    obtain ⟨L, hL, heL⟩ := he
    have eflat : e ∈ st.blacks.flatten := List.mem_flatten.mpr ⟨L, dat.memRestB hL, heL⟩
    have ne : e ≠ st.blU pl true := fun h => dat.restB_apart inv hL heL (by
      rw [h]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    exact ⟨h₁, h₂, fun n hn => ⟨h₃ n hn, dat.toBL.Kc_off_fringe inv fresh eflat ne n hn⟩⟩
  legs_u := fun n hn => fresh.fresh n (inv.tree_legs dat.memY n hn)
  legs_x := fun n hn => fresh.fresh n (inv.tree_legs dat.memX n hn)
  tree_legs := dat.bdTree_legs_off inv fresh hm
  outer_colours := fun κ ℓ c c' => inv.outerVal_update (dat.black_re₂ inv) (dat.black_re₁ inv) κ ℓ c c'
  old_fresh := fun κ ℓ ℓ' h => inv.content_congr (fun n hn => h n (fresh.fresh n hn)) κ
  region := dat.lyd_region inv (dat.toBL.leafCut inv move) fresh hm hmo

include inv dat move in
/-- **A black leaf petal whose two ends have degree two divides the value by `q`** at mark colours below `q`
(Lemma 14.9; the scalar is retained). -/
theorem OState.value_lydNext (laws : KitLaws Kt letters decs) (fresh : BBFresh Kt st pl)
    (hm : ¬ st.markedP (st.blU pl true)) (hmo : st.MarksOnce) {m₁ m₂ : ℕ} (hm₁ : m₁ < Kt.q) (hm₂ : m₂ < Kt.q) :
    st.value Kt m₁ m₂ = (Kt.q : ℂ)⁻¹ * (st.lydNext Kt move).value Kt m₁ m₂ := by
  obtain ⟨gI, gJ, hI, hJI, hmateR, hmateL⟩ := inv.bb_fringe_laws (pl := pl) laws
  obtain ⟨hwf, -, -⟩ := inv.tree_ok _ dat.memX
  change pl.Tx.WF (Kt.strand (st.C.shore (st.bbRe₂ pl))) letters at hwf
  rw [dat.shore_re₂ inv] at hwf
  rw [OState.lydNext, OState.blNext, OState.onCut_value _ _ _ Kt rfl rfl]
  exact (dat.lydStep inv move fresh hm hmo).value_eq laws.hadamard laws.q_ne hwf (laws.mate false) gI gJ hI hJI
    (fun f hf _ => dat.fringe_nodup inv f hf) hmateR hmateL hm₁ hm₂

end Region

end SymPlGH.Decision.Even.Open
