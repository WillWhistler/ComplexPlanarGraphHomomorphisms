module

public import SymPlGH.Paper.Section14RecordMoveShadedOuter

/-!
# The outer face of the state after a shaded bigon with an opposite face outer (Lemma 14.9(a), proof of Lemma 14.23)

For the cases `out₁` and `out₂` of the shaded bigon (`SBCase.Valid`): on the library's state after the move, the marks
stripped, the outer content is at every labelling the outer content of the state before the move times the map of the
absorbed opposite face and the two cups joining the new legs (`SBCase.outer₁_value`, `SBCase.outer₂_value`). On the
state after the shaded bigon (`SBCase.final`, the cleaning), the outer content is the sum over the sides of some strip
pairs of the state before the cleaning, read in the outer face and no longer summed, of the product of their cups and
that product (`SBCase.outer₁_final`, `SBCase.outer₂_final`, in the form `FaceFormV`).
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

/-- **A face form with values**: the value `V'` after reads, at every labelling, the sum over the sides of strip pairs of
`st`, read in `L` and not summed in `st'`, of the product of their cups and the value `G` before; the reading of `L`
loses those sides. -/
def FaceFormV (Kt : OpenKit) (st st' : OState D) (L : List D) (G V' : (ℕ → ℕ) → ℂ) : Prop :=
  ∃ ps : List (List ℕ × List ℕ), (∀ p ∈ ps, st.HasStrip p) ∧ (pairSides ps).Nodup ∧
    (∀ n ∈ pairSides ps, n ∈ itemLegs (st.deco.reading L) ∧ n ∉ st'.legs) ∧
    st'.deco.reading L = (st.deco.reading L).filter (ghostKeep (pairSides ps)) ∧
    ∀ ℓ : ℕ → ℕ, V' ℓ = sumVars (st.frame.ldim Kt) (pairSides ps) (fun ℓ' => pairCups ps ℓ' * G ℓ') ℓ

/-- **The outer face form in values**: the outer content after the cleaning is the sum against the cups of any value
that the outer content before equals. -/
theorem FaceForm.outerV {Kt : OpenKit} {st st' : OState D} {ds : List D} (hp : st.pieces = [.face ds])
    (hp' : st'.pieces = [.face ds]) (h : FaceForm Kt st st' ds (outerR st ds) (outerR st' ds)) (κ : ℕ → ℕ)
    {G : (ℕ → ℕ) → ℂ} (hG : ∀ ℓ : ℕ → ℕ, st.frame.outerVal Kt κ ℓ = G ℓ) :
    FaceFormV Kt st st' ds G (fun ℓ => st'.frame.outerVal Kt κ ℓ) := by
  obtain ⟨ps, h₁, h₂, h₃, h₄, h₅⟩ := h
  refine ⟨ps, h₁, h₂, h₃, h₄, fun ℓ => ?_⟩
  show st'.frame.outerVal Kt κ ℓ = _
  rw [outerVal_face hp', ← outerR, h₅ ℓ]
  refine sumVars_congr_on _ _ _ _ _ fun ℓ' _ => ?_
  rw [← hG ℓ', outerVal_face hp]
  rfl

section Cases

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ} {st : OState D}
  (hu : UInv Kt letters decs PM st) {ds : List D} (hp : st.pieces = [.face ds]) {c : D}
  (spot : LiftSpot st ds c)

include hu hp spot in
/-- **The outer content after the shaded bigon with the first opposite face outer**, the marks stripped, before the
cleaning: at every labelling, the outer content of the state, the map of the absorbed face `W₂` at `zJ`, its corner of
`x` and its run, and the cups joining `zpx` to `zpy` and `zLx` to `zLy`. -/
theorem SBCase.outer₁_value {e₀ : D} (hb : st.C.faceColour e₀ = true) (pl : BBPlan D)
    (move₁ : BigonAt ((st.liftAt c).bbNormO₁ e₀).S ((st.liftAt c).bbNormO₁ e₀).OuterP pl.e₁)
    (hout₁ : st.OuterP (st.S.right e₀)) (hout₂ : ¬ st.OuterP (st.S.right (facePerm st.S e₀)))
    (fresh : BBFresh Kt ((st.liftAt c).bbNormO₁ e₀) pl) (A B : List Item)
    (ho : ((st.liftAt c).bbNormO₁ e₀).frame.outerReading = A ++ B)
    (ho' : (((st.liftAt c).bbNormO₁ e₀).frameD (move₁.cut ((st.liftAt c).bbNormO₁ e₀).C)
      (((st.liftAt c).bbNormO₁ e₀).bbDataG pl Kt (move₁.cut ((st.liftAt c).bbNormO₁ e₀).C) pl.restW
        (((st.liftAt c).bbNormO₁ e₀).bbPieces₁ pl)
        (((st.liftAt c).bbNormO₁ e₀).bbOuterMap₁ pl (itemLegs A).length))).outerReading =
      A ++ (((st.liftAt c).bbNormO₁ e₀).bbBlk₁ pl).map Sum.inl ++ B) (κ ℓ : ℕ → ℕ) :
    (SBCase.next Kt ⟨(st.liftAt c).bbNormO₁ e₀, pl, move₁, pl.restW, ((st.liftAt c).bbNormO₁ e₀).bbPieces₁ pl,
        ((st.liftAt c).bbNormO₁ e₀).bbOuterMap₁ pl (itemLegs A).length⟩).strip.frame.outerVal Kt κ ℓ =
      st.frame.outerVal Kt κ ℓ *
        pl.R₂ ((intervalLegs (((st.liftAt c).bbNormO₁ e₀).bbJ pl) ++
          itemLegs (((st.liftAt c).bbNormO₁ e₀).seg (((st.liftAt c).bbNormO₁ e₀).bbH₂ pl)) ++
            ((st.liftAt c).bbNormO₁ e₀).bbA₂ pl).map ℓ) *
        (joinVal pl.zpx pl.zpy ℓ * joinVal pl.zLx pl.zLy ℓ) := by
  have hst := OState.openInv_liftAt hu hp spot
  have hp₁ : ((st.liftAt c).bbNormO₁ e₀).pieces = st.pieces.map (Piece.rotateBy (bbTurn (st.liftAt c).S e₀)) := rfl
  rw [hp, pieces_rotateBy_face] at hp₁
  rw [← outerVal_liftAt hu hp spot κ ℓ, ← outerVal_bbNormO₁ hst.inv hb hout₁ hout₂ κ ℓ]
  exact BBOut₁.strip_outerVal move₁ fresh hp₁ ho ho' κ ℓ

include hu hp spot in
/-- **The outer content after the shaded bigon with the second opposite face outer**, the marks stripped, before the
cleaning: at every labelling, the outer content of the state, the map of the absorbed face `W₁` at `zI` and its legs
after its interval, and the cups joining `zpx` to `zpy` and `zLx` to `zLy`. -/
theorem SBCase.outer₂_value {e₀ : D} (hb : st.C.faceColour e₀ = true) (pl : BBPlan D)
    (move₁ : BigonAt ((st.liftAt c).bbNormO₂ e₀).S ((st.liftAt c).bbNormO₂ e₀).OuterP pl.e₁)
    (hout₁ : ¬ st.OuterP (st.S.right e₀))
    (fresh : BBFresh Kt ((st.liftAt c).bbNormO₂ e₀) pl) (A B : List Item)
    (ho : ((st.liftAt c).bbNormO₂ e₀).frame.outerReading = A ++ B)
    (ho' : (((st.liftAt c).bbNormO₂ e₀).frameD (move₁.cut ((st.liftAt c).bbNormO₂ e₀).C)
      (((st.liftAt c).bbNormO₂ e₀).bbDataG pl Kt (move₁.cut ((st.liftAt c).bbNormO₂ e₀).C) pl.restW
        (((st.liftAt c).bbNormO₂ e₀).bbPieces₂ pl)
        (((st.liftAt c).bbNormO₂ e₀).bbOuterMap₂ pl (itemLegs A).length))).outerReading =
      A ++ (((st.liftAt c).bbNormO₂ e₀).bbBlk₂ pl).map Sum.inl ++ B) (κ ℓ : ℕ → ℕ) :
    (SBCase.next Kt ⟨(st.liftAt c).bbNormO₂ e₀, pl, move₁, pl.restW, ((st.liftAt c).bbNormO₂ e₀).bbPieces₂ pl,
        ((st.liftAt c).bbNormO₂ e₀).bbOuterMap₂ pl (itemLegs A).length⟩).strip.frame.outerVal Kt κ ℓ =
      st.frame.outerVal Kt κ ℓ *
        pl.R₁ ((intervalLegs (((st.liftAt c).bbNormO₂ e₀).bbI pl) ++ ((st.liftAt c).bbNormO₂ e₀).bbA₁ pl).map ℓ) *
        (joinVal pl.zpx pl.zpy ℓ * joinVal pl.zLx pl.zLy ℓ) := by
  have hst := OState.openInv_liftAt hu hp spot
  have hp₁ : ((st.liftAt c).bbNormO₂ e₀).pieces = st.pieces.map (Piece.rotateBy (bbTurn (st.liftAt c).S e₀)) := rfl
  rw [hp, pieces_rotateBy_face] at hp₁
  rw [← outerVal_liftAt hu hp spot κ ℓ, ← outerVal_bbNormO₂ hst.inv hb hout₁ κ ℓ]
  exact BBOut₂.strip_outerVal move₁ fresh hp₁ ho ho' κ ℓ

include hu hp spot in
/-- **The outer content of the state after the shaded bigon with the first opposite face outer**: the cleaning sums,
against their cups, the sides of some strip pairs of the stripped state, read in its outer face and no longer summed,
of the product of `SBCase.outer₁_value`. -/
theorem SBCase.outer₁_final (laws : KitLaws Kt letters decs) {e₀ : D} (hb : st.C.faceColour e₀ = true)
    (pl : BBPlan D) (move₁ : BigonAt ((st.liftAt c).bbNormO₁ e₀).S ((st.liftAt c).bbNormO₁ e₀).OuterP pl.e₁)
    (hout₁ : st.OuterP (st.S.right e₀)) (hout₂ : ¬ st.OuterP (st.S.right (facePerm st.S e₀)))
    (dat : BBOut₁ ((st.liftAt c).bbNormO₁ e₀) pl) (fresh : BBFresh Kt ((st.liftAt c).bbNormO₁ e₀) pl)
    (A B : List Item) (ho : ((st.liftAt c).bbNormO₁ e₀).frame.outerReading = A ++ B)
    (ho' : (((st.liftAt c).bbNormO₁ e₀).frameD (move₁.cut ((st.liftAt c).bbNormO₁ e₀).C)
      (((st.liftAt c).bbNormO₁ e₀).bbDataG pl Kt (move₁.cut ((st.liftAt c).bbNormO₁ e₀).C) pl.restW
        (((st.liftAt c).bbNormO₁ e₀).bbPieces₁ pl)
        (((st.liftAt c).bbNormO₁ e₀).bbOuterMap₁ pl (itemLegs A).length))).outerReading =
      A ++ (((st.liftAt c).bbNormO₁ e₀).bbBlk₁ pl).map Sum.inl ++ B) (κ : ℕ → ℕ) :
    ∃ ds' : List (move₁.cut ((st.liftAt c).bbNormO₁ e₀).C).Dart,
      (SBCase.next Kt ⟨(st.liftAt c).bbNormO₁ e₀, pl, move₁, pl.restW, ((st.liftAt c).bbNormO₁ e₀).bbPieces₁ pl,
        ((st.liftAt c).bbNormO₁ e₀).bbOuterMap₁ pl (itemLegs A).length⟩).strip.pieces = [.face ds'] ∧
      FaceFormV Kt (SBCase.next Kt ⟨(st.liftAt c).bbNormO₁ e₀, pl, move₁, pl.restW,
          ((st.liftAt c).bbNormO₁ e₀).bbPieces₁ pl, ((st.liftAt c).bbNormO₁ e₀).bbOuterMap₁ pl (itemLegs A).length⟩).strip
        (SBCase.final Kt ⟨(st.liftAt c).bbNormO₁ e₀, pl, move₁, pl.restW, ((st.liftAt c).bbNormO₁ e₀).bbPieces₁ pl,
          ((st.liftAt c).bbNormO₁ e₀).bbOuterMap₁ pl (itemLegs A).length⟩) ds'
        (fun ℓ => st.frame.outerVal Kt κ ℓ *
          pl.R₂ ((intervalLegs (((st.liftAt c).bbNormO₁ e₀).bbJ pl) ++
            itemLegs (((st.liftAt c).bbNormO₁ e₀).seg (((st.liftAt c).bbNormO₁ e₀).bbH₂ pl)) ++
              ((st.liftAt c).bbNormO₁ e₀).bbA₂ pl).map ℓ) *
          (joinVal pl.zpx pl.zpy ℓ * joinVal pl.zLx pl.zLy ℓ))
        (fun ℓ => (SBCase.final Kt ⟨(st.liftAt c).bbNormO₁ e₀, pl, move₁, pl.restW,
          ((st.liftAt c).bbNormO₁ e₀).bbPieces₁ pl,
          ((st.liftAt c).bbNormO₁ e₀).bbOuterMap₁ pl (itemLegs A).length⟩).frame.outerVal Kt κ ℓ) := by
  have hp₁ : ((st.liftAt c).bbNormO₁ e₀).pieces = st.pieces.map (Piece.rotateBy (bbTurn (st.liftAt c).S e₀)) := rfl
  rw [hp, pieces_rotateBy_face] at hp₁
  obtain ⟨ds', hds'⟩ := pieces_replaceFace_face (old := pl.w₁ :: pl.L₁ ++ [((st.liftAt c).bbNormO₁ e₀).bbRe₁ pl])
    (new := pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂) (ds := _)
  have hps : (SBCase.next Kt ⟨(st.liftAt c).bbNormO₁ e₀, pl, move₁, pl.restW, ((st.liftAt c).bbNormO₁ e₀).bbPieces₁ pl,
      ((st.liftAt c).bbNormO₁ e₀).bbOuterMap₁ pl (itemLegs A).length⟩).strip.pieces =
      [.face (pullList (move₁.cut ((st.liftAt c).bbNormO₁ e₀).C).flag ds')] := by
    show (((st.liftAt c).bbNormO₁ e₀).bbPieces₁ pl).map (Piece.pullTo _) = _
    unfold OState.bbPieces₁
    rw [hp₁, hds']
    rfl
  obtain ⟨hU, -⟩ := bb_out₁_unmarked hu hp spot laws hb hout₁ hout₂ dat fresh move₁ ho ho'
  have hpf : (SBCase.final Kt ⟨(st.liftAt c).bbNormO₁ e₀, pl, move₁, pl.restW,
      ((st.liftAt c).bbNormO₁ e₀).bbPieces₁ pl, ((st.liftAt c).bbNormO₁ e₀).bbOuterMap₁ pl (itemLegs A).length⟩).pieces =
      [.face (pullList (move₁.cut ((st.liftAt c).bbNormO₁ e₀).C).flag ds')] := by
    unfold SBCase.final
    rw [dropGhosts_pieces, wrapRoot_pieces, dropGhosts_pieces]
    exact hps
  exact ⟨_, hps, FaceForm.outerV hps hpf (outer_clean₃_form laws hU hps) κ fun ℓ =>
    SBCase.outer₁_value hu hp spot hb pl move₁ hout₁ hout₂ fresh A B ho ho' κ ℓ⟩

include hu hp spot in
/-- **The outer content of the state after the shaded bigon with the second opposite face outer**: the cleaning sums,
against their cups, the sides of some strip pairs of the stripped state, read in its outer face and no longer summed,
of the product of `SBCase.outer₂_value`. -/
theorem SBCase.outer₂_final (laws : KitLaws Kt letters decs) {e₀ : D} (hb : st.C.faceColour e₀ = true)
    (pl : BBPlan D) (move₁ : BigonAt ((st.liftAt c).bbNormO₂ e₀).S ((st.liftAt c).bbNormO₂ e₀).OuterP pl.e₁)
    (hout₁ : ¬ st.OuterP (st.S.right e₀)) (hout₂ : st.OuterP (st.S.right (facePerm st.S e₀)))
    (dat : BBOut₂ ((st.liftAt c).bbNormO₂ e₀) pl) (fresh : BBFresh Kt ((st.liftAt c).bbNormO₂ e₀) pl)
    (A B : List Item) (ho : ((st.liftAt c).bbNormO₂ e₀).frame.outerReading = A ++ B)
    (ho' : (((st.liftAt c).bbNormO₂ e₀).frameD (move₁.cut ((st.liftAt c).bbNormO₂ e₀).C)
      (((st.liftAt c).bbNormO₂ e₀).bbDataG pl Kt (move₁.cut ((st.liftAt c).bbNormO₂ e₀).C) pl.restW
        (((st.liftAt c).bbNormO₂ e₀).bbPieces₂ pl)
        (((st.liftAt c).bbNormO₂ e₀).bbOuterMap₂ pl (itemLegs A).length))).outerReading =
      A ++ (((st.liftAt c).bbNormO₂ e₀).bbBlk₂ pl).map Sum.inl ++ B) (κ : ℕ → ℕ) :
    ∃ ds' : List (move₁.cut ((st.liftAt c).bbNormO₂ e₀).C).Dart,
      (SBCase.next Kt ⟨(st.liftAt c).bbNormO₂ e₀, pl, move₁, pl.restW, ((st.liftAt c).bbNormO₂ e₀).bbPieces₂ pl,
        ((st.liftAt c).bbNormO₂ e₀).bbOuterMap₂ pl (itemLegs A).length⟩).strip.pieces = [.face ds'] ∧
      FaceFormV Kt (SBCase.next Kt ⟨(st.liftAt c).bbNormO₂ e₀, pl, move₁, pl.restW,
          ((st.liftAt c).bbNormO₂ e₀).bbPieces₂ pl, ((st.liftAt c).bbNormO₂ e₀).bbOuterMap₂ pl (itemLegs A).length⟩).strip
        (SBCase.final Kt ⟨(st.liftAt c).bbNormO₂ e₀, pl, move₁, pl.restW, ((st.liftAt c).bbNormO₂ e₀).bbPieces₂ pl,
          ((st.liftAt c).bbNormO₂ e₀).bbOuterMap₂ pl (itemLegs A).length⟩) ds'
        (fun ℓ => st.frame.outerVal Kt κ ℓ *
          pl.R₁ ((intervalLegs (((st.liftAt c).bbNormO₂ e₀).bbI pl) ++ ((st.liftAt c).bbNormO₂ e₀).bbA₁ pl).map ℓ) *
          (joinVal pl.zpx pl.zpy ℓ * joinVal pl.zLx pl.zLy ℓ))
        (fun ℓ => (SBCase.final Kt ⟨(st.liftAt c).bbNormO₂ e₀, pl, move₁, pl.restW,
          ((st.liftAt c).bbNormO₂ e₀).bbPieces₂ pl,
          ((st.liftAt c).bbNormO₂ e₀).bbOuterMap₂ pl (itemLegs A).length⟩).frame.outerVal Kt κ ℓ) := by
  have hp₁ : ((st.liftAt c).bbNormO₂ e₀).pieces = st.pieces.map (Piece.rotateBy (bbTurn (st.liftAt c).S e₀)) := rfl
  rw [hp, pieces_rotateBy_face] at hp₁
  obtain ⟨ds', hds'⟩ := pieces_replaceFace_face (old := pl.w₂ :: pl.L₂ ++ [((st.liftAt c).bbNormO₂ e₀).bbRe₂ pl])
    (new := pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂) (ds := _)
  have hps : (SBCase.next Kt ⟨(st.liftAt c).bbNormO₂ e₀, pl, move₁, pl.restW, ((st.liftAt c).bbNormO₂ e₀).bbPieces₂ pl,
      ((st.liftAt c).bbNormO₂ e₀).bbOuterMap₂ pl (itemLegs A).length⟩).strip.pieces =
      [.face (pullList (move₁.cut ((st.liftAt c).bbNormO₂ e₀).C).flag ds')] := by
    show (((st.liftAt c).bbNormO₂ e₀).bbPieces₂ pl).map (Piece.pullTo _) = _
    unfold OState.bbPieces₂
    rw [hp₁, hds']
    rfl
  obtain ⟨hU, -⟩ := bb_out₂_unmarked hu hp spot laws hb hout₁ hout₂ dat fresh move₁ ho ho'
  have hpf : (SBCase.final Kt ⟨(st.liftAt c).bbNormO₂ e₀, pl, move₁, pl.restW,
      ((st.liftAt c).bbNormO₂ e₀).bbPieces₂ pl, ((st.liftAt c).bbNormO₂ e₀).bbOuterMap₂ pl (itemLegs A).length⟩).pieces =
      [.face (pullList (move₁.cut ((st.liftAt c).bbNormO₂ e₀).C).flag ds')] := by
    unfold SBCase.final
    rw [dropGhosts_pieces, wrapRoot_pieces, dropGhosts_pieces]
    exact hps
  exact ⟨_, hps, FaceForm.outerV hps hpf (outer_clean₃_form laws hU hps) κ fun ℓ =>
    SBCase.outer₂_value hu hp spot hb pl move₁ hout₁ fresh A B ho ho' κ ℓ⟩

end Cases

end SymPlGH.Decision.Even.Open
