module

public import SymPlGH.Paper.Section14RecordMoveShadedApplies
public import SymPlGH.Paper.Section14OpenUnmarkedBB
public import SymPlGH.Paper.Section14OpenUnmarkedGhostRoots

/-!
# The state after the shaded bigon (Lemma 14.9(a), proof of Lemma 14.23)

On the unmarked state the shaded bigon at its dart `e₀` of the shore `L` is the library's black bigon on the lift of
the state at a spot `c` of the outer face, normalized (`bbNorm`, or `bbNormO₁`, `bbNormO₂` when an opposite face is
the outer face), followed by the strip of the marks and the removal of every ghost (`dropGhosts`: the crossings on legs
that end nowhere). `SBCase` bundles the normalized state, the plan of the bigon, the bigon of the plan, and the inner
white faces, the outer pieces and the outer map after the move; `SBCase.Valid` lists the three configurations
(`inner`, `out₁`, `out₂`) with their data. `SBCase.final` is the state after the move.

* `SBCase.exists_valid`: a black bigon of an unmarked state has a valid case at any spot of the outer face.
* `SBCase.final_spec`: the state after the move keeps the invariant, and the value of the state is `q⁻¹` times its
  value.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Decision.Even (PlaneMaps)


/-- **A case of the shaded bigon**: the normalized lifted state `S₀`, the plan `pl` of its black bigon, the bigon at
`pl.e₁`, and the inner white faces `ws`, outer pieces `ps` and outer map `om` after the move. -/
structure SBCase (D : Type) [Fintype D] [DecidableEq D] where
  S₀ : OState D
  pl : BBPlan D
  move₁ : BigonAt S₀.S S₀.OuterP pl.e₁
  ws : List (WRec D)
  ps : List (Piece D)
  om : List ℕ → ℂ

namespace SBCase

variable {D : Type} [Fintype D] [DecidableEq D] (Kt : OpenKit) (k : SBCase D)

/-- The darts after the move. -/
abbrev Dart : Type := (k.move₁.cut k.S₀.C).Dart

/-- **The library's state after the black bigon** of the case. -/
def next : OState k.Dart := k.S₀.bbNextG k.pl Kt (k.move₁.cut k.S₀.C) k.ws k.ps k.om

/-- **The state after the shaded bigon**: the marks stripped and every ghost removed, the ghost roots too (wrapped
as ghost children, then removed). -/
def final : OState k.Dart := ((k.next Kt).strip.dropGhosts Kt).wrapRoot.dropGhosts Kt

end SBCase

/-- **The valid cases of the shaded bigon** of the state `st` at its dart `e₀`, lifted at `c`: both opposite faces
inner (`inner`), the first opposite face outer (`out₁`), the second opposite face outer (`out₂`), each with the data
and the fresh legs of its plan. -/
inductive SBCase.Valid (Kt : OpenKit) {D : Type} [Fintype D] [DecidableEq D] (st : OState D) (c e₀ : D) :
    SBCase D → Prop
  | inner (pl : BBPlan D) (move₁ : BigonAt ((st.liftAt c).bbNorm e₀).S ((st.liftAt c).bbNorm e₀).OuterP pl.e₁)
      (hout₁ : ¬ st.OuterP (st.S.right e₀)) (hout₂ : ¬ st.OuterP (st.S.right (facePerm st.S e₀)))
      (dat : BBData ((st.liftAt c).bbNorm e₀) pl) (fresh : BBFresh Kt ((st.liftAt c).bbNorm e₀) pl)
      (he : pl.e₁ = e₀) :
      SBCase.Valid Kt st c e₀ ⟨(st.liftAt c).bbNorm e₀, pl, move₁,
        ⟨pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂, ((st.liftAt c).bbNorm e₀).bbMap pl⟩ :: pl.restW,
        ((st.liftAt c).bbNorm e₀).pieces, ((st.liftAt c).bbNorm e₀).outerMap⟩
  | out₁ (pl : BBPlan D)
      (move₁ : BigonAt ((st.liftAt c).bbNormO₁ e₀).S ((st.liftAt c).bbNormO₁ e₀).OuterP pl.e₁)
      (hout₁ : st.OuterP (st.S.right e₀)) (hout₂ : ¬ st.OuterP (st.S.right (facePerm st.S e₀)))
      (dat : BBOut₁ ((st.liftAt c).bbNormO₁ e₀) pl) (fresh : BBFresh Kt ((st.liftAt c).bbNormO₁ e₀) pl)
      (A B : List Item) (ho : ((st.liftAt c).bbNormO₁ e₀).frame.outerReading = A ++ B)
      (ho' : (((st.liftAt c).bbNormO₁ e₀).frameD (move₁.cut ((st.liftAt c).bbNormO₁ e₀).C)
        (((st.liftAt c).bbNormO₁ e₀).bbDataG pl Kt (move₁.cut ((st.liftAt c).bbNormO₁ e₀).C) pl.restW
          (((st.liftAt c).bbNormO₁ e₀).bbPieces₁ pl)
          (((st.liftAt c).bbNormO₁ e₀).bbOuterMap₁ pl (itemLegs A).length))).outerReading =
        A ++ (((st.liftAt c).bbNormO₁ e₀).bbBlk₁ pl).map Sum.inl ++ B) (he : pl.e₁ = e₀) :
      SBCase.Valid Kt st c e₀ ⟨(st.liftAt c).bbNormO₁ e₀, pl, move₁, pl.restW,
        ((st.liftAt c).bbNormO₁ e₀).bbPieces₁ pl,
        ((st.liftAt c).bbNormO₁ e₀).bbOuterMap₁ pl (itemLegs A).length⟩
  | out₂ (pl : BBPlan D)
      (move₁ : BigonAt ((st.liftAt c).bbNormO₂ e₀).S ((st.liftAt c).bbNormO₂ e₀).OuterP pl.e₁)
      (hout₁ : ¬ st.OuterP (st.S.right e₀)) (hout₂ : st.OuterP (st.S.right (facePerm st.S e₀)))
      (dat : BBOut₂ ((st.liftAt c).bbNormO₂ e₀) pl) (fresh : BBFresh Kt ((st.liftAt c).bbNormO₂ e₀) pl)
      (A B : List Item) (ho : ((st.liftAt c).bbNormO₂ e₀).frame.outerReading = A ++ B)
      (ho' : (((st.liftAt c).bbNormO₂ e₀).frameD (move₁.cut ((st.liftAt c).bbNormO₂ e₀).C)
        (((st.liftAt c).bbNormO₂ e₀).bbDataG pl Kt (move₁.cut ((st.liftAt c).bbNormO₂ e₀).C) pl.restW
          (((st.liftAt c).bbNormO₂ e₀).bbPieces₂ pl)
          (((st.liftAt c).bbNormO₂ e₀).bbOuterMap₂ pl (itemLegs A).length))).outerReading =
        A ++ (((st.liftAt c).bbNormO₂ e₀).bbBlk₂ pl).map Sum.inl ++ B) (he : pl.e₁ = e₀) :
      SBCase.Valid Kt st c e₀ ⟨(st.liftAt c).bbNormO₂ e₀, pl, move₁, pl.restW,
        ((st.liftAt c).bbNormO₂ e₀).bbPieces₂ pl,
        ((st.liftAt c).bbNormO₂ e₀).bbOuterMap₂ pl (itemLegs A).length⟩

section Spec

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {D : Type} [Fintype D] [DecidableEq D] {st : OState D}

/-- **A black bigon of an unmarked state has a valid case** at any spot of the outer face. -/
theorem SBCase.exists_valid (hu : UInv Kt letters decs PM st) {ds : List D} (hp : st.pieces = [.face ds]) {c : D}
    (spot : LiftSpot st ds c) {e₀ : D} (move : BigonAt st.S st.OuterP e₀) (hb : st.C.faceColour e₀ = true)
    (hs : st.C.shore e₀ = false) : ∃ k : SBCase D, SBCase.Valid Kt st c e₀ k := by
  have hst := OState.openInv_liftAt hu hp spot
  have mv : BigonAt (st.liftAt c).S (st.liftAt c).OuterP e₀ := move
  by_cases h₁ : st.OuterP (st.S.right e₀)
  · have h₂ : ¬ st.OuterP (st.S.right (facePerm st.S e₀)) := by
      intro h₂
      apply move.2.2
      obtain ⟨L₁, hL₁, h₁⟩ := h₁
      obtain ⟨L₂, hL₂, h₂⟩ := h₂
      rw [hp] at hL₁ hL₂
      simp only [facePieces, List.mem_singleton] at hL₁ hL₂
      subst hL₁ hL₂
      exact (uinv_outer_cycle hu hp).sameCycle_of_mem h₁ h₂
    have inv₁ := hst.inv.bbNormO₁ hb h₁ h₂
    obtain ⟨pl₀, hpl₀, dat₀⟩ := hst.inv.bb_dataO₁ mv hb h₁ h₂ hs
    obtain ⟨zpx, zpy, zLx, zLy, fresh⟩ := BBFresh.exists_names inv₁ dat₀.toBBCore hst.supply
    set pl : BBPlan D := { pl₀ with zpx := zpx, zpy := zpy, zLx := zLx, zLy := zLy }
    have dat : BBOut₁ ((st.liftAt c).bbNormO₁ e₀) pl :=
      ⟨⟨dat₀.verts, dat₀.blacks, dat₀.shoreX⟩, dat₀.whites, dat₀.piece⟩
    have move₁ : BigonAt ((st.liftAt c).bbNormO₁ e₀).S ((st.liftAt c).bbNormO₁ e₀).OuterP pl.e₁ := by
      rw [OState.outerP_bbNormO₁]
      show BigonAt _ _ pl₀.e₁
      rw [hpl₀]
      exact mv
    obtain ⟨A, B, ho, ho'⟩ := dat.outer_split inv₁ move₁ fresh
    exact ⟨_, .out₁ pl move₁ h₁ h₂ dat fresh A B ho (ho' _ _) hpl₀⟩
  · by_cases h₂ : st.OuterP (st.S.right (facePerm st.S e₀))
    · have inv₁ := hst.inv.bbNormO₂ hb h₁
      obtain ⟨pl₀, hpl₀, dat₀⟩ := hst.inv.bb_dataO₂ mv hb h₁ h₂ hs
      obtain ⟨zpx, zpy, zLx, zLy, fresh⟩ := BBFresh.exists_names inv₁ dat₀.toBBCore hst.supply
      set pl : BBPlan D := { pl₀ with zpx := zpx, zpy := zpy, zLx := zLx, zLy := zLy }
      have dat : BBOut₂ ((st.liftAt c).bbNormO₂ e₀) pl :=
        ⟨⟨dat₀.verts, dat₀.blacks, dat₀.shoreX⟩, dat₀.whites, dat₀.piece⟩
      have move₁ : BigonAt ((st.liftAt c).bbNormO₂ e₀).S ((st.liftAt c).bbNormO₂ e₀).OuterP pl.e₁ := by
        rw [OState.outerP_bbNormO₂]
        show BigonAt _ _ pl₀.e₁
        rw [hpl₀]
        exact mv
      obtain ⟨A, B, ho, ho'⟩ := dat.outer_split inv₁ move₁ fresh
      exact ⟨_, .out₂ pl move₁ h₁ h₂ dat fresh A B ho (ho' _ _) hpl₀⟩
    · have inv₁ := hst.inv.bbNorm mv hb h₁ h₂
      obtain ⟨pl₀, hpl₀, dat₀⟩ := hst.inv.bb_data mv hb h₁ h₂ hs
      obtain ⟨pl, hpl, dat, fresh⟩ := BBFresh.exists_of_supply inv₁ dat₀ hst.supply
      have move₁ : BigonAt ((st.liftAt c).bbNorm e₀).S ((st.liftAt c).bbNorm e₀).OuterP pl.e₁ := by
        rw [hpl, hpl₀]
        exact mv
      exact ⟨_, .inner pl move₁ h₁ h₂ dat fresh (by rw [hpl, hpl₀])⟩

/-- The library's state after the move has one face piece. -/
theorem SBCase.Valid.pieces {ds : List D} (hp : st.pieces = [.face ds]) {c e₀ : D} {k : SBCase D}
    (h : SBCase.Valid Kt st c e₀ k) : ∃ ds', (k.next Kt).pieces = [.face ds'] := by
  cases h with
  | inner pl move₁ =>
      refine ⟨pullList (move₁.cut ((st.liftAt c).bbNorm e₀).C).flag ds, ?_⟩
      show st.pieces.map (Piece.pullTo _) = _
      rw [hp]
      rfl
  | out₁ pl move₁ =>
      have hp₁ : ((st.liftAt c).bbNormO₁ e₀).pieces = st.pieces.map (Piece.rotateBy (bbTurn (st.liftAt c).S e₀)) := rfl
      rw [hp, pieces_rotateBy_face] at hp₁
      obtain ⟨ds', hds'⟩ := pieces_replaceFace_face (old := pl.w₁ :: pl.L₁ ++ [((st.liftAt c).bbNormO₁ e₀).bbRe₁ pl])
        (new := pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂) (ds := _)
      refine ⟨pullList (move₁.cut ((st.liftAt c).bbNormO₁ e₀).C).flag ds', ?_⟩
      show (((st.liftAt c).bbNormO₁ e₀).bbPieces₁ pl).map (Piece.pullTo _) = _
      unfold OState.bbPieces₁
      rw [hp₁, hds']
      rfl
  | out₂ pl move₁ =>
      have hp₁ : ((st.liftAt c).bbNormO₂ e₀).pieces = st.pieces.map (Piece.rotateBy (bbTurn (st.liftAt c).S e₀)) := rfl
      rw [hp, pieces_rotateBy_face] at hp₁
      obtain ⟨ds', hds'⟩ := pieces_replaceFace_face (old := pl.w₂ :: pl.L₂ ++ [((st.liftAt c).bbNormO₂ e₀).bbRe₂ pl])
        (new := pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂) (ds := _)
      refine ⟨pullList (move₁.cut ((st.liftAt c).bbNormO₂ e₀).C).flag ds', ?_⟩
      show (((st.liftAt c).bbNormO₂ e₀).bbPieces₂ pl).map (Piece.pullTo _) = _
      unfold OState.bbPieces₂
      rw [hp₁, hds']
      rfl

/-- **The state after the shaded bigon keeps the invariant**, and the value of the state is `q⁻¹` times its value;
it has fewer darts. -/
theorem SBCase.Valid.final_spec (laws : KitLaws Kt letters decs) (hu : UInv Kt letters decs PM st) {ds : List D}
    (hp : st.pieces = [.face ds]) {c : D} (spot : LiftSpot st ds c) {e₀ : D} (move : BigonAt st.S st.OuterP e₀)
    (hb : st.C.faceColour e₀ = true) {k : SBCase D} (h : SBCase.Valid Kt st c e₀ k) :
    UInv Kt letters decs PM (k.final Kt) ∧ Fintype.card k.Dart < Fintype.card D ∧
      ∀ m₁ m₂ : ℕ, st.value Kt m₁ m₂ = (Kt.q : ℂ)⁻¹ * (k.final Kt).value Kt m₁ m₂ := by
  obtain ⟨ds', hps⟩ := h.pieces hp
  have hU : UInv Kt letters decs PM (k.next Kt).strip ∧ Fintype.card k.Dart < Fintype.card D ∧
      ∀ m₁ m₂ : ℕ, st.value Kt m₁ m₂ = (Kt.q : ℂ)⁻¹ * (k.next Kt).strip.value Kt m₁ m₂ := by
    cases h with
    | inner pl move₁ hout₁ hout₂ dat fresh _ =>
        obtain ⟨a, b, -, v⟩ := bb_inner_unmarked hu hp spot laws move hb hout₁ hout₂ dat fresh move₁
        exact ⟨a, b, v⟩
    | out₁ pl move₁ hout₁ hout₂ dat fresh A B ho ho' _ =>
        obtain ⟨a, b, -, v⟩ := bb_out₁_unmarked hu hp spot laws hb hout₁ hout₂ dat fresh move₁ ho ho'
        exact ⟨a, b, v⟩
    | out₂ pl move₁ hout₁ hout₂ dat fresh A B ho ho' _ =>
        obtain ⟨a, b, -, v⟩ := bb_out₂_unmarked hu hp spot laws hb hout₁ hout₂ dat fresh move₁ ho ho'
        exact ⟨a, b, v⟩
  obtain ⟨hU, hcard, hV⟩ := hU
  have hps' : (k.next Kt).strip.pieces = [.face ds'] := hps
  obtain ⟨hU', hV'⟩ := uinv_dropGhosts laws hU hps'
  have hps'' : ((k.next Kt).strip.dropGhosts Kt).wrapRoot.pieces = [.face ds'] := by
    rw [wrapRoot_pieces, dropGhosts_pieces]; exact hps'
  obtain ⟨hU'', hV''⟩ := uinv_dropGhosts laws (uinv_wrapRoot hU') hps''
  exact ⟨hU'', hcard, fun m₁ m₂ => by rw [hV m₁ m₂, SBCase.final, hV'' m₁ m₂, value_wrapRoot, hV' m₁ m₂]⟩

end Spec

end SymPlGH.Decision.Even.Open
