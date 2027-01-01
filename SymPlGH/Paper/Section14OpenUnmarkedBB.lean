module

public import SymPlGH.Paper.Section14OpenUnmarkedM2

/-!
# Lemma 14.9(a) (the shaded bigon) on the unmarked state

The shaded bigon at its dart `e` on the shore `L`, its two opposite faces distinct, on the unmarked state: the marks are
put at any place `c` (`exists_spot`), the library's black bigon is applied to the lift, and the marks are stripped.
Both opposite faces inner: `((st.liftAt c).bbNorm e).bbNext Kt move` (`bb_inner_unmarked`); the first or the second
opposite face outer: `bbNextG` of `bbNormO₁`, `bbNormO₂` with the outer map `bbOuterMap₁`, `bbOuterMap₂` at the
position `(itemLegs A).length` of the outer reading (`bb_out₁_unmarked`, `bb_out₂_unmarked`). Each strip has the
invariant `UInv`, four darts fewer, one black face fewer and `q⁻¹` times the value of the state.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

/-- One face piece stays one face piece when a face is replaced. -/
theorem pieces_replaceFace_face {old new ds : List D} :
    ∃ ds', [Piece.face ds].map (Piece.replaceFace old new) = [Piece.face ds'] := by
  simp only [List.map_cons, List.map_nil, Piece.replaceFace]
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

section BB

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ} {st : OState D}
  (hu : UInv Kt letters decs PM st) {ds : List D} (hp : st.pieces = [.face ds]) {c : D}
  (spot : LiftSpot st ds c)

include hu hp spot in
/-- **Lemma 14.9(a), the shaded bigon with both opposite faces inner, on the unmarked state**: the strip of the
library's state after the black bigon of the lift. -/
theorem bb_inner_unmarked (laws : KitLaws Kt letters decs) {e : D} (move : BigonAt st.S st.OuterP e)
    (hb : st.C.faceColour e = true) (hout₁ : ¬ st.OuterP (st.S.right e))
    (hout₂ : ¬ st.OuterP (st.S.right (facePerm st.S e))) {pl : BBPlan D}
    (dat : BBData ((st.liftAt c).bbNorm e) pl) (fresh : BBFresh Kt ((st.liftAt c).bbNorm e) pl)
    (move₁ : BigonAt ((st.liftAt c).bbNorm e).S ((st.liftAt c).bbNorm e).OuterP pl.e₁) :
    UInv Kt letters decs PM (((st.liftAt c).bbNorm e).bbNext Kt move₁).strip ∧
      Fintype.card (move₁.cut ((st.liftAt c).bbNorm e).C).Dart < Fintype.card D ∧
      (((st.liftAt c).bbNorm e).bbNext Kt move₁).strip.blacks.length + 1 = st.blacks.length ∧
      ∀ m₁ m₂ : ℕ, st.value Kt m₁ m₂ = (Kt.q : ℂ)⁻¹ * (((st.liftAt c).bbNorm e).bbNext Kt move₁).strip.value Kt m₁ m₂ := by
  have hst := OState.openInv_liftAt hu hp spot
  have mv : BigonAt (st.liftAt c).S (st.liftAt c).OuterP e := move
  have inv₁ := hst.inv.bbNorm mv hb hout₁ hout₂
  have hs : OpenInv Kt letters decs PM (((st.liftAt c).bbNorm e).bbNext Kt move₁) :=
    ⟨inv₁.bbNext dat move₁ laws fresh, OState.MarksOnce.bbNext inv₁ dat move₁ (OState.MarksOnce.bbNorm hst.marks),
      OState.RootsFirst.bbNext move₁ (OState.RootsFirst.bbNorm hst.roots), hst.supply⟩
  have hps : (((st.liftAt c).bbNorm e).bbNext Kt move₁).pieces =
      st.pieces.map (Piece.pullTo (move₁.cut ((st.liftAt c).bbNorm e).C).flag) := rfl
  rw [hp] at hps
  have hval : ∀ m₁ m₂ : ℕ, m₁ < Kt.q → m₂ < Kt.q → (st.liftAt c).value Kt m₁ m₂ =
      ((Kt.q : ℂ)⁻¹) ^ 1 * (((st.liftAt c).bbNorm e).bbNext Kt move₁).value Kt m₁ m₂ := by
    intro m₁ m₂ _ _
    rw [pow_one, ← OState.value_bbNorm hst.inv mv hb hout₁ hout₂ laws, OState.value_bbNext inv₁ dat move₁ laws fresh]
  obtain ⟨hU, hV⟩ := OState.step_strip hu hp spot hs hps 1 hval
  refine ⟨hU, ?_, ?_, fun m₁ m₂ => by rw [hV m₁ m₂, pow_one]⟩
  · have := (move₁.cut ((st.liftAt c).bbNorm e).C).card
    omega
  · show (((st.liftAt c).bbNorm e).bbNext Kt move₁).blacks.length + 1 = (st.liftAt c).blacks.length
    rw [dat.bb_blacks_length, hst.inv.bbNorm_blacks_length hb]

include hu hp spot in
/-- **Lemma 14.9(a), the shaded bigon with its first opposite face outer, on the unmarked state**: the strip of the
library's state after the black bigon of the lift, the inner opposite face absorbed into the outer map at the position
`(itemLegs A).length` of the outer reading. -/
theorem bb_out₁_unmarked (laws : KitLaws Kt letters decs) {e : D} (hb : st.C.faceColour e = true)
    (hout₁ : st.OuterP (st.S.right e)) (hout₂ : ¬ st.OuterP (st.S.right (facePerm st.S e))) {pl : BBPlan D}
    (dat : BBOut₁ ((st.liftAt c).bbNormO₁ e) pl) (fresh : BBFresh Kt ((st.liftAt c).bbNormO₁ e) pl)
    (move₁ : BigonAt ((st.liftAt c).bbNormO₁ e).S ((st.liftAt c).bbNormO₁ e).OuterP pl.e₁) {A B : List Item}
    (ho : ((st.liftAt c).bbNormO₁ e).frame.outerReading = A ++ B)
    (ho' : (((st.liftAt c).bbNormO₁ e).frameD (move₁.cut ((st.liftAt c).bbNormO₁ e).C)
      (((st.liftAt c).bbNormO₁ e).bbDataG pl Kt (move₁.cut ((st.liftAt c).bbNormO₁ e).C) pl.restW
        (((st.liftAt c).bbNormO₁ e).bbPieces₁ pl)
        (((st.liftAt c).bbNormO₁ e).bbOuterMap₁ pl (itemLegs A).length))).outerReading =
      A ++ (((st.liftAt c).bbNormO₁ e).bbBlk₁ pl).map Sum.inl ++ B) :
    UInv Kt letters decs PM (((st.liftAt c).bbNormO₁ e).bbNextG pl Kt (move₁.cut ((st.liftAt c).bbNormO₁ e).C)
      pl.restW (((st.liftAt c).bbNormO₁ e).bbPieces₁ pl)
      (((st.liftAt c).bbNormO₁ e).bbOuterMap₁ pl (itemLegs A).length)).strip ∧
      Fintype.card (move₁.cut ((st.liftAt c).bbNormO₁ e).C).Dart < Fintype.card D ∧
      (((st.liftAt c).bbNormO₁ e).bbNextG pl Kt (move₁.cut ((st.liftAt c).bbNormO₁ e).C)
        pl.restW (((st.liftAt c).bbNormO₁ e).bbPieces₁ pl)
        (((st.liftAt c).bbNormO₁ e).bbOuterMap₁ pl (itemLegs A).length)).strip.blacks.length + 1 =
        st.blacks.length ∧
      ∀ m₁ m₂ : ℕ, st.value Kt m₁ m₂ = (Kt.q : ℂ)⁻¹ *
        (((st.liftAt c).bbNormO₁ e).bbNextG pl Kt (move₁.cut ((st.liftAt c).bbNormO₁ e).C)
          pl.restW (((st.liftAt c).bbNormO₁ e).bbPieces₁ pl)
          (((st.liftAt c).bbNormO₁ e).bbOuterMap₁ pl (itemLegs A).length)).strip.value Kt m₁ m₂ := by
  have hst := OState.openInv_liftAt hu hp spot
  have inv₁ := hst.inv.bbNormO₁ hb hout₁ hout₂
  have hs : OpenInv Kt letters decs PM (((st.liftAt c).bbNormO₁ e).bbNextG pl Kt
      (move₁.cut ((st.liftAt c).bbNormO₁ e).C) pl.restW (((st.liftAt c).bbNormO₁ e).bbPieces₁ pl)
      (((st.liftAt c).bbNormO₁ e).bbOuterMap₁ pl (itemLegs A).length)) :=
    ⟨inv₁.bbOut₁ dat move₁ laws fresh ho ho',
      OState.MarksOnce.bbOut₁ move₁ (OState.MarksOnce.bbNormO₁ hst.inv hb hout₁ hout₂ hst.marks) ho ho',
      OState.RootsFirst.bbNextG (OState.RootsFirst.bbNormO₁ hst.roots) fun _ ht => mem_tree_of_replaceFace ht,
      hst.supply⟩
  have hp₁ : ((st.liftAt c).bbNormO₁ e).pieces =
      st.pieces.map (Piece.rotateBy (bbTurn (st.liftAt c).S e)) := rfl
  rw [hp, pieces_rotateBy_face] at hp₁
  obtain ⟨ds', hds'⟩ := pieces_replaceFace_face (old := pl.w₁ :: pl.L₁ ++ [((st.liftAt c).bbNormO₁ e).bbRe₁ pl])
    (new := pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂) (ds := _)
  have hps : (((st.liftAt c).bbNormO₁ e).bbNextG pl Kt (move₁.cut ((st.liftAt c).bbNormO₁ e).C)
      pl.restW (((st.liftAt c).bbNormO₁ e).bbPieces₁ pl)
      (((st.liftAt c).bbNormO₁ e).bbOuterMap₁ pl (itemLegs A).length)).pieces =
      [.face (pullList (move₁.cut ((st.liftAt c).bbNormO₁ e).C).flag ds')] := by
    show (((st.liftAt c).bbNormO₁ e).bbPieces₁ pl).map (Piece.pullTo _) = _
    unfold OState.bbPieces₁
    rw [hp₁, hds']
    rfl
  have hval : ∀ m₁ m₂ : ℕ, m₁ < Kt.q → m₂ < Kt.q → (st.liftAt c).value Kt m₁ m₂ =
      ((Kt.q : ℂ)⁻¹) ^ 1 * (((st.liftAt c).bbNormO₁ e).bbNextG pl Kt (move₁.cut ((st.liftAt c).bbNormO₁ e).C)
        pl.restW (((st.liftAt c).bbNormO₁ e).bbPieces₁ pl)
        (((st.liftAt c).bbNormO₁ e).bbOuterMap₁ pl (itemLegs A).length)).value Kt m₁ m₂ := by
    intro m₁ m₂ _ _
    rw [pow_one, ← OState.value_bbNormO₁ hst.inv hb hout₁ hout₂ laws,
      dat.toBBCore.value_bbNextG inv₁ move₁.bbCut laws fresh (dat.region inv₁ move₁ fresh ho ho')]
  obtain ⟨hU, hV⟩ := OState.step_strip hu hp spot hs hps 1 hval
  refine ⟨hU, ?_, ?_, fun m₁ m₂ => by rw [hV m₁ m₂, pow_one]⟩
  · have := (move₁.cut ((st.liftAt c).bbNormO₁ e).C).card
    omega
  · show (((st.liftAt c).bbNormO₁ e).bbNextG pl Kt (move₁.cut ((st.liftAt c).bbNormO₁ e).C)
      pl.restW (((st.liftAt c).bbNormO₁ e).bbPieces₁ pl)
      (((st.liftAt c).bbNormO₁ e).bbOuterMap₁ pl (itemLegs A).length)).blacks.length + 1 =
      (st.liftAt c).blacks.length
    rw [dat.bb_blacks_length, hst.inv.bbNormO₁_blacks_length hb]

include hu hp spot in
/-- **Lemma 14.9(a), the shaded bigon with its second opposite face outer, on the unmarked state.** -/
theorem bb_out₂_unmarked (laws : KitLaws Kt letters decs) {e : D} (hb : st.C.faceColour e = true)
    (hout₁ : ¬ st.OuterP (st.S.right e)) (hout₂ : st.OuterP (st.S.right (facePerm st.S e))) {pl : BBPlan D}
    (dat : BBOut₂ ((st.liftAt c).bbNormO₂ e) pl) (fresh : BBFresh Kt ((st.liftAt c).bbNormO₂ e) pl)
    (move₁ : BigonAt ((st.liftAt c).bbNormO₂ e).S ((st.liftAt c).bbNormO₂ e).OuterP pl.e₁) {A B : List Item}
    (ho : ((st.liftAt c).bbNormO₂ e).frame.outerReading = A ++ B)
    (ho' : (((st.liftAt c).bbNormO₂ e).frameD (move₁.cut ((st.liftAt c).bbNormO₂ e).C)
      (((st.liftAt c).bbNormO₂ e).bbDataG pl Kt (move₁.cut ((st.liftAt c).bbNormO₂ e).C) pl.restW
        (((st.liftAt c).bbNormO₂ e).bbPieces₂ pl)
        (((st.liftAt c).bbNormO₂ e).bbOuterMap₂ pl (itemLegs A).length))).outerReading =
      A ++ (((st.liftAt c).bbNormO₂ e).bbBlk₂ pl).map Sum.inl ++ B) :
    UInv Kt letters decs PM (((st.liftAt c).bbNormO₂ e).bbNextG pl Kt (move₁.cut ((st.liftAt c).bbNormO₂ e).C)
      pl.restW (((st.liftAt c).bbNormO₂ e).bbPieces₂ pl)
      (((st.liftAt c).bbNormO₂ e).bbOuterMap₂ pl (itemLegs A).length)).strip ∧
      Fintype.card (move₁.cut ((st.liftAt c).bbNormO₂ e).C).Dart < Fintype.card D ∧
      (((st.liftAt c).bbNormO₂ e).bbNextG pl Kt (move₁.cut ((st.liftAt c).bbNormO₂ e).C)
        pl.restW (((st.liftAt c).bbNormO₂ e).bbPieces₂ pl)
        (((st.liftAt c).bbNormO₂ e).bbOuterMap₂ pl (itemLegs A).length)).strip.blacks.length + 1 =
        st.blacks.length ∧
      ∀ m₁ m₂ : ℕ, st.value Kt m₁ m₂ = (Kt.q : ℂ)⁻¹ *
        (((st.liftAt c).bbNormO₂ e).bbNextG pl Kt (move₁.cut ((st.liftAt c).bbNormO₂ e).C)
          pl.restW (((st.liftAt c).bbNormO₂ e).bbPieces₂ pl)
          (((st.liftAt c).bbNormO₂ e).bbOuterMap₂ pl (itemLegs A).length)).strip.value Kt m₁ m₂ := by
  have hst := OState.openInv_liftAt hu hp spot
  have inv₁ := hst.inv.bbNormO₂ hb hout₁
  have hs : OpenInv Kt letters decs PM (((st.liftAt c).bbNormO₂ e).bbNextG pl Kt
      (move₁.cut ((st.liftAt c).bbNormO₂ e).C) pl.restW (((st.liftAt c).bbNormO₂ e).bbPieces₂ pl)
      (((st.liftAt c).bbNormO₂ e).bbOuterMap₂ pl (itemLegs A).length)) :=
    ⟨inv₁.bbOut₂ dat move₁ laws fresh ho ho',
      OState.MarksOnce.bbOut₂ move₁ (OState.MarksOnce.bbNormO₂ hst.inv hb hout₁ hst.marks) ho ho',
      OState.RootsFirst.bbNextG (OState.RootsFirst.bbNormO₂ hst.roots) fun _ ht => mem_tree_of_replaceFace ht,
      hst.supply⟩
  have hp₁ : ((st.liftAt c).bbNormO₂ e).pieces =
      st.pieces.map (Piece.rotateBy (bbTurn (st.liftAt c).S e)) := rfl
  rw [hp, pieces_rotateBy_face] at hp₁
  obtain ⟨ds', hds'⟩ := pieces_replaceFace_face (old := pl.w₂ :: pl.L₂ ++ [((st.liftAt c).bbNormO₂ e).bbRe₂ pl])
    (new := pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂) (ds := _)
  have hps : (((st.liftAt c).bbNormO₂ e).bbNextG pl Kt (move₁.cut ((st.liftAt c).bbNormO₂ e).C)
      pl.restW (((st.liftAt c).bbNormO₂ e).bbPieces₂ pl)
      (((st.liftAt c).bbNormO₂ e).bbOuterMap₂ pl (itemLegs A).length)).pieces =
      [.face (pullList (move₁.cut ((st.liftAt c).bbNormO₂ e).C).flag ds')] := by
    show (((st.liftAt c).bbNormO₂ e).bbPieces₂ pl).map (Piece.pullTo _) = _
    unfold OState.bbPieces₂
    rw [hp₁, hds']
    rfl
  have hval : ∀ m₁ m₂ : ℕ, m₁ < Kt.q → m₂ < Kt.q → (st.liftAt c).value Kt m₁ m₂ =
      ((Kt.q : ℂ)⁻¹) ^ 1 * (((st.liftAt c).bbNormO₂ e).bbNextG pl Kt (move₁.cut ((st.liftAt c).bbNormO₂ e).C)
        pl.restW (((st.liftAt c).bbNormO₂ e).bbPieces₂ pl)
        (((st.liftAt c).bbNormO₂ e).bbOuterMap₂ pl (itemLegs A).length)).value Kt m₁ m₂ := by
    intro m₁ m₂ _ _
    rw [pow_one, ← OState.value_bbNormO₂ hst.inv hb hout₁ laws,
      dat.toBBCore.value_bbNextG inv₁ move₁.bbCut laws fresh (dat.region inv₁ move₁ fresh ho ho')]
  obtain ⟨hU, hV⟩ := OState.step_strip hu hp spot hs hps 1 hval
  refine ⟨hU, ?_, ?_, fun m₁ m₂ => by rw [hV m₁ m₂, pow_one]⟩
  · have := (move₁.cut ((st.liftAt c).bbNormO₂ e).C).card
    omega
  · show (((st.liftAt c).bbNormO₂ e).bbNextG pl Kt (move₁.cut ((st.liftAt c).bbNormO₂ e).C)
      pl.restW (((st.liftAt c).bbNormO₂ e).bbPieces₂ pl)
      (((st.liftAt c).bbNormO₂ e).bbOuterMap₂ pl (itemLegs A).length)).blacks.length + 1 =
      (st.liftAt c).blacks.length
    rw [dat.bb_blacks_length, hst.inv.bbNormO₂_blacks_length hb]

include hu hp spot in
/-- A plan with fresh names for the shaded bigon of the lift, both opposite faces inner. -/
theorem bb_inner_plan {e : D} (move : BigonAt st.S st.OuterP e) (hb : st.C.faceColour e = true)
    (hs : st.C.shore e = false) (hout₁ : ¬ st.OuterP (st.S.right e))
    (hout₂ : ¬ st.OuterP (st.S.right (facePerm st.S e))) :
    ∃ pl : BBPlan D, BBData ((st.liftAt c).bbNorm e) pl ∧ BBFresh Kt ((st.liftAt c).bbNorm e) pl ∧
      BigonAt ((st.liftAt c).bbNorm e).S ((st.liftAt c).bbNorm e).OuterP pl.e₁ := by
  have hst := OState.openInv_liftAt hu hp spot
  have mv : BigonAt (st.liftAt c).S (st.liftAt c).OuterP e := move
  have inv₁ := hst.inv.bbNorm mv hb hout₁ hout₂
  obtain ⟨pl₀, hpl₀, dat₀⟩ := hst.inv.bb_data mv hb hout₁ hout₂ hs
  obtain ⟨pl, hpl, dat, fresh⟩ := BBFresh.exists_of_supply inv₁ dat₀ hst.supply
  refine ⟨pl, dat, fresh, ?_⟩
  rw [hpl, hpl₀]
  exact mv

include hu hp spot in
/-- A plan with fresh names for the shaded bigon of the lift, the first opposite face outer, with the split of the
outer reading. -/
theorem bb_out₁_plan {e : D} (move : BigonAt st.S st.OuterP e) (hb : st.C.faceColour e = true)
    (hs : st.C.shore e = false) (hout₁ : st.OuterP (st.S.right e))
    (hout₂ : ¬ st.OuterP (st.S.right (facePerm st.S e))) :
    ∃ (pl : BBPlan D) (dat : BBOut₁ ((st.liftAt c).bbNormO₁ e) pl) (fresh : BBFresh Kt ((st.liftAt c).bbNormO₁ e) pl)
      (move₁ : BigonAt ((st.liftAt c).bbNormO₁ e).S ((st.liftAt c).bbNormO₁ e).OuterP pl.e₁) (A B : List Item),
      ((st.liftAt c).bbNormO₁ e).frame.outerReading = A ++ B ∧
      (((st.liftAt c).bbNormO₁ e).frameD (move₁.cut ((st.liftAt c).bbNormO₁ e).C)
        (((st.liftAt c).bbNormO₁ e).bbDataG pl Kt (move₁.cut ((st.liftAt c).bbNormO₁ e).C) pl.restW
          (((st.liftAt c).bbNormO₁ e).bbPieces₁ pl)
          (((st.liftAt c).bbNormO₁ e).bbOuterMap₁ pl (itemLegs A).length))).outerReading =
        A ++ (((st.liftAt c).bbNormO₁ e).bbBlk₁ pl).map Sum.inl ++ B := by
  have hst := OState.openInv_liftAt hu hp spot
  have mv : BigonAt (st.liftAt c).S (st.liftAt c).OuterP e := move
  have inv₁ := hst.inv.bbNormO₁ hb hout₁ hout₂
  obtain ⟨pl₀, hpl₀, dat₀⟩ := hst.inv.bb_dataO₁ mv hb hout₁ hout₂ hs
  obtain ⟨zpx, zpy, zLx, zLy, fresh⟩ := BBFresh.exists_names inv₁ dat₀.toBBCore hst.supply
  set pl : BBPlan D := { pl₀ with zpx := zpx, zpy := zpy, zLx := zLx, zLy := zLy }
  have dat : BBOut₁ ((st.liftAt c).bbNormO₁ e) pl := ⟨⟨dat₀.verts, dat₀.blacks, dat₀.shoreX⟩, dat₀.whites, dat₀.piece⟩
  have move₁ : BigonAt ((st.liftAt c).bbNormO₁ e).S ((st.liftAt c).bbNormO₁ e).OuterP pl.e₁ := by
    rw [OState.outerP_bbNormO₁]
    show BigonAt _ _ pl₀.e₁
    rw [hpl₀]
    exact mv
  obtain ⟨A, B, ho, ho'⟩ := dat.outer_split inv₁ move₁ fresh
  exact ⟨pl, dat, fresh, move₁, A, B, ho, ho' _ _⟩

include hu hp spot in
/-- A plan with fresh names for the shaded bigon of the lift, the second opposite face outer, with the split of the
outer reading. -/
theorem bb_out₂_plan {e : D} (move : BigonAt st.S st.OuterP e) (hb : st.C.faceColour e = true)
    (hs : st.C.shore e = false) (hout₁ : ¬ st.OuterP (st.S.right e))
    (hout₂ : st.OuterP (st.S.right (facePerm st.S e))) :
    ∃ (pl : BBPlan D) (dat : BBOut₂ ((st.liftAt c).bbNormO₂ e) pl) (fresh : BBFresh Kt ((st.liftAt c).bbNormO₂ e) pl)
      (move₁ : BigonAt ((st.liftAt c).bbNormO₂ e).S ((st.liftAt c).bbNormO₂ e).OuterP pl.e₁) (A B : List Item),
      ((st.liftAt c).bbNormO₂ e).frame.outerReading = A ++ B ∧
      (((st.liftAt c).bbNormO₂ e).frameD (move₁.cut ((st.liftAt c).bbNormO₂ e).C)
        (((st.liftAt c).bbNormO₂ e).bbDataG pl Kt (move₁.cut ((st.liftAt c).bbNormO₂ e).C) pl.restW
          (((st.liftAt c).bbNormO₂ e).bbPieces₂ pl)
          (((st.liftAt c).bbNormO₂ e).bbOuterMap₂ pl (itemLegs A).length))).outerReading =
        A ++ (((st.liftAt c).bbNormO₂ e).bbBlk₂ pl).map Sum.inl ++ B := by
  have hst := OState.openInv_liftAt hu hp spot
  have mv : BigonAt (st.liftAt c).S (st.liftAt c).OuterP e := move
  have inv₁ := hst.inv.bbNormO₂ hb hout₁
  obtain ⟨pl₀, hpl₀, dat₀⟩ := hst.inv.bb_dataO₂ mv hb hout₁ hout₂ hs
  obtain ⟨zpx, zpy, zLx, zLy, fresh⟩ := BBFresh.exists_names inv₁ dat₀.toBBCore hst.supply
  set pl : BBPlan D := { pl₀ with zpx := zpx, zpy := zpy, zLx := zLx, zLy := zLy }
  have dat : BBOut₂ ((st.liftAt c).bbNormO₂ e) pl := ⟨⟨dat₀.verts, dat₀.blacks, dat₀.shoreX⟩, dat₀.whites, dat₀.piece⟩
  have move₁ : BigonAt ((st.liftAt c).bbNormO₂ e).S ((st.liftAt c).bbNormO₂ e).OuterP pl.e₁ := by
    rw [OState.outerP_bbNormO₂]
    show BigonAt _ _ pl₀.e₁
    rw [hpl₀]
    exact mv
  obtain ⟨A, B, ho, ho'⟩ := dat.outer_split inv₁ move₁ fresh
  exact ⟨pl, dat, fresh, move₁, A, B, ho, ho' _ _⟩

end BB

end SymPlGH.Decision.Even.Open
