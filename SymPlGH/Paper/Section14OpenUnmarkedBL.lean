module

public import SymPlGH.Paper.Section14OpenUnmarkedBB

/-!
# Lemma 14.9(b) (the shaded doubled leaf) on the unmarked state

The shaded doubled leaf at the dart `d` of its tip, on the unmarked state: the marks are put at a place `c` away from
the tip (`exists_spot_leaf`; in the final digon the leaf is read from its tip on `R`, `LeafAt.digon_other`), the
library's black leaf petal is applied to the lift in its normal form `blNorm`, and the marks are stripped. The shapes
of the normal form give five next states: the tip on `L` with `W` inner or outer (`lxNext`, `lxoNext`), the tip on
`R` with `W` inner or outer (`lyNext`, `lyoNext`), and the final digon (`lydNext`, stripped by `stripEnd` to the state
on no darts). Each has the invariant `UInv`, four darts fewer, one black face fewer and `q⁻¹` times the value
(`lx_unmarked`, `lxo_unmarked`, `ly_unmarked`, `lyo_unmarked`, `lyd_unmarked`).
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

section BL

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ} {st : OState D}
  (hu : UInv Kt letters decs PM st) {ds : List D} (hp : st.pieces = [.face ds]) {c : D}
  (spot : LiftSpot st ds c)

include hu spot in
/-- **The doubled leaf applies to the lift** at a tip away from the marks. -/
theorem LiftSpot.leafAt {d : D} (move : LeafAt st.S st.OuterP (fun _ => False) d) (hcd : ¬ st.S.left.SameCycle c d) :
    LeafAt (st.liftAt c).S (st.liftAt c).OuterP (st.liftAt c).markedP d :=
  ⟨move.1, by rw [spot.markedP_liftAt hu]; exact hcd, move.2.2⟩

include hu hp spot in
/-- The normal form of the lift for the doubled leaf: the invariant of the open induction and the value. -/
theorem LiftSpot.blNorm_inv (laws : KitLaws Kt letters decs) {d : D} (s : Bool)
    (hb : st.C.faceColour d = true) (move : LeafAt st.S st.OuterP (fun _ => False) d)
    (hcd : ¬ st.S.left.SameCycle c d) :
    OpenInv Kt letters decs PM ((st.liftAt c).blNorm d s) ∧
      (∀ m₁ m₂, ((st.liftAt c).blNorm d s).value Kt m₁ m₂ = (st.liftAt c).value Kt m₁ m₂) ∧
      ((st.liftAt c).blNorm d s).blacks.length = st.blacks.length := by
  have hst := OState.openInv_liftAt hu hp spot
  have mv := spot.leafAt hu move hcd
  have hb' : (st.liftAt c).C.faceColour (blE (st.liftAt c).S d s) = true := by
    rw [mv.colour_blE (st.liftAt c).C s]; exact hb
  exact ⟨⟨hst.inv.blNorm hb', hst.marks.blNorm hst.inv hb', hst.roots.blNorm, hst.supply⟩,
    fun m₁ m₂ => OState.value_blNorm hst.inv hb' laws m₁ m₂, hst.inv.blNorm_blacks_length hb'⟩

/-- The pieces of the normal form of the lift for the doubled leaf. -/
theorem blNorm_pieces_lift (d : D) (s : Bool) :
    ((st.liftAt c).blNorm d s).pieces = st.pieces.map (Piece.rotateBy (blTurn (st.S.right d))) := rfl

include hu hp spot in
/-- **Lemma 14.9(b), the shaded doubled leaf with its tip on `L` and `W` inner, on the unmarked state.** -/
theorem lx_unmarked (laws : KitLaws Kt letters decs) (hcl : ClosedPlane Kt letters decs PM) {d : D}
    (hb : st.C.faceColour d = true) (move : LeafAt st.S st.OuterP (fun _ => False) d)
    (hcd : ¬ st.S.left.SameCycle c d) {pl : BBPlan D} (dat : LXData ((st.liftAt c).blNorm d false) pl)
    (fresh : BBFresh Kt ((st.liftAt c).blNorm d false) pl)
    (move₁ : LeafAt ((st.liftAt c).blNorm d false).S ((st.liftAt c).blNorm d false).OuterP
      ((st.liftAt c).blNorm d false).markedP (((st.liftAt c).blNorm d false).blU pl false)) :
    UInv Kt letters decs PM (((st.liftAt c).blNorm d false).lxNext Kt move₁).strip ∧
      Fintype.card (move₁.cut ((st.liftAt c).blNorm d false).C).Dart < Fintype.card D ∧
      (((st.liftAt c).blNorm d false).lxNext Kt move₁).strip.blacks.length + 1 = st.blacks.length ∧
      ∀ m₁ m₂ : ℕ, st.value Kt m₁ m₂ =
        (Kt.q : ℂ)⁻¹ * (((st.liftAt c).blNorm d false).lxNext Kt move₁).strip.value Kt m₁ m₂ := by
  obtain ⟨hst', hv', hbl'⟩ := spot.blNorm_inv hu hp laws false hb move hcd
  have hs := hst'.lxNext dat move₁ laws hcl fresh
  have hps : (((st.liftAt c).blNorm d false).lxNext Kt move₁).pieces =
      (st.pieces.map (Piece.rotateBy (blTurn (st.S.right d)))).map (Piece.pullTo (move₁.cut _).flag) := rfl
  rw [hp, pieces_rotateBy_face] at hps
  have hval : ∀ m₁ m₂ : ℕ, m₁ < Kt.q → m₂ < Kt.q → (st.liftAt c).value Kt m₁ m₂ =
      ((Kt.q : ℂ)⁻¹) ^ 1 * (((st.liftAt c).blNorm d false).lxNext Kt move₁).value Kt m₁ m₂ := by
    intro m₁ m₂ _ _
    rw [pow_one, ← hv', OState.value_lxNext hst'.inv dat move₁ laws fresh move₁.2.1]
  obtain ⟨hU, hV⟩ := OState.step_strip hu hp spot hs hps 1 hval
  refine ⟨hU, ?_, ?_, fun m₁ m₂ => by rw [hV m₁ m₂, pow_one]⟩
  · have := (move₁.cut ((st.liftAt c).blNorm d false).C).card
    omega
  · show (((st.liftAt c).blNorm d false).lxNext Kt move₁).blacks.length + 1 = st.blacks.length
    rw [← hbl']
    exact dat.toBDCore.toBBBase.bl_blacks_length

include hu hp spot in
/-- **Lemma 14.9(b), the shaded doubled leaf with its tip on `L` and `W` outer, on the unmarked state.** -/
theorem lxo_unmarked (laws : KitLaws Kt letters decs) (hcl : ClosedPlane Kt letters decs PM) {d : D}
    (hb : st.C.faceColour d = true) (move : LeafAt st.S st.OuterP (fun _ => False) d)
    (hcd : ¬ st.S.left.SameCycle c d) {pl : BBPlan D} (dat : BDCore ((st.liftAt c).blNorm d false) pl) {w : D}
    {L : List D}
    (hWo : Piece.face (((st.liftAt c).blNorm d false).S.right (((st.liftAt c).blNorm d false).blU pl false) ::
      ((st.liftAt c).blNorm d false).blR pl false :: w :: L) ∈ ((st.liftAt c).blNorm d false).pieces)
    (fresh : BBFresh Kt ((st.liftAt c).blNorm d false) pl)
    (move₁ : LeafAt ((st.liftAt c).blNorm d false).S ((st.liftAt c).blNorm d false).OuterP
      ((st.liftAt c).blNorm d false).markedP (((st.liftAt c).blNorm d false).blU pl false)) :
    UInv Kt letters decs PM (((st.liftAt c).blNorm d false).lxoNext Kt move₁).strip ∧
      Fintype.card (move₁.cut ((st.liftAt c).blNorm d false).C).Dart < Fintype.card D ∧
      (((st.liftAt c).blNorm d false).lxoNext Kt move₁).strip.blacks.length + 1 = st.blacks.length ∧
      ∀ m₁ m₂ : ℕ, st.value Kt m₁ m₂ =
        (Kt.q : ℂ)⁻¹ * (((st.liftAt c).blNorm d false).lxoNext Kt move₁).strip.value Kt m₁ m₂ := by
  obtain ⟨hst', hv', hbl'⟩ := spot.blNorm_inv hu hp laws false hb move hcd
  have hs := hst'.lxoNext dat hWo move₁ laws hcl fresh
  have hps : (((st.liftAt c).blNorm d false).lxoNext Kt move₁).pieces =
      (st.pieces.map (Piece.rotateBy (blTurn (st.S.right d)))).map (Piece.pullTo (move₁.cut _).flag) := rfl
  rw [hp, pieces_rotateBy_face] at hps
  have hval : ∀ m₁ m₂ : ℕ, m₁ < Kt.q → m₂ < Kt.q → (st.liftAt c).value Kt m₁ m₂ =
      ((Kt.q : ℂ)⁻¹) ^ 1 * (((st.liftAt c).blNorm d false).lxoNext Kt move₁).value Kt m₁ m₂ := by
    intro m₁ m₂ _ _
    rw [pow_one, ← hv', OState.value_lxoNext hst'.inv dat hWo move₁ laws fresh move₁.2.1]
  obtain ⟨hU, hV⟩ := OState.step_strip hu hp spot hs hps 1 hval
  refine ⟨hU, ?_, ?_, fun m₁ m₂ => by rw [hV m₁ m₂, pow_one]⟩
  · have := (move₁.cut ((st.liftAt c).blNorm d false).C).card
    omega
  · show (((st.liftAt c).blNorm d false).lxoNext Kt move₁).blacks.length + 1 = st.blacks.length
    rw [← hbl']
    exact dat.toBBBase.bl_blacks_length

include hu hp spot in
/-- **Lemma 14.9(b), the shaded doubled leaf with its tip on `R` and `W` inner, on the unmarked state.** -/
theorem ly_unmarked (laws : KitLaws Kt letters decs) (hcl : ClosedPlane Kt letters decs PM) {d : D}
    (hb : st.C.faceColour d = true) (move : LeafAt st.S st.OuterP (fun _ => False) d)
    (hcd : ¬ st.S.left.SameCycle c d) {pl : BBPlan D} (dat : LYData ((st.liftAt c).blNorm d true) pl)
    (fresh : BBFresh Kt ((st.liftAt c).blNorm d true) pl)
    (move₁ : LeafAt ((st.liftAt c).blNorm d true).S ((st.liftAt c).blNorm d true).OuterP
      ((st.liftAt c).blNorm d true).markedP (((st.liftAt c).blNorm d true).blU pl true)) :
    UInv Kt letters decs PM (((st.liftAt c).blNorm d true).lyNext Kt move₁).strip ∧
      Fintype.card (move₁.cut ((st.liftAt c).blNorm d true).C).Dart < Fintype.card D ∧
      (((st.liftAt c).blNorm d true).lyNext Kt move₁).strip.blacks.length + 1 = st.blacks.length ∧
      ∀ m₁ m₂ : ℕ, st.value Kt m₁ m₂ =
        (Kt.q : ℂ)⁻¹ * (((st.liftAt c).blNorm d true).lyNext Kt move₁).strip.value Kt m₁ m₂ := by
  obtain ⟨hst', hv', hbl'⟩ := spot.blNorm_inv hu hp laws true hb move hcd
  have hs := hst'.lyNext dat move₁ laws hcl fresh
  have hps : (((st.liftAt c).blNorm d true).lyNext Kt move₁).pieces =
      (st.pieces.map (Piece.rotateBy (blTurn (st.S.right d)))).map (Piece.pullTo (move₁.cut _).flag) := rfl
  rw [hp, pieces_rotateBy_face] at hps
  have hval : ∀ m₁ m₂ : ℕ, m₁ < Kt.q → m₂ < Kt.q → (st.liftAt c).value Kt m₁ m₂ =
      ((Kt.q : ℂ)⁻¹) ^ 1 * (((st.liftAt c).blNorm d true).lyNext Kt move₁).value Kt m₁ m₂ := by
    intro m₁ m₂ _ _
    rw [pow_one, ← hv', OState.value_lyNext hst'.inv dat move₁ laws fresh move₁.2.1]
  obtain ⟨hU, hV⟩ := OState.step_strip hu hp spot hs hps 1 hval
  refine ⟨hU, ?_, ?_, fun m₁ m₂ => by rw [hV m₁ m₂, pow_one]⟩
  · have := (move₁.cut ((st.liftAt c).blNorm d true).C).card
    omega
  · show (((st.liftAt c).blNorm d true).lyNext Kt move₁).blacks.length + 1 = st.blacks.length
    rw [← hbl']
    exact dat.toLYCore.toBBBase.bl_blacks_length

include hu hp spot in
/-- **Lemma 14.9(b), the shaded doubled leaf with its tip on `R` and `W` outer, on the unmarked state.** -/
theorem lyo_unmarked (laws : KitLaws Kt letters decs) (hcl : ClosedPlane Kt letters decs PM) {d : D}
    (hb : st.C.faceColour d = true) (move : LeafAt st.S st.OuterP (fun _ => False) d)
    (hcd : ¬ st.S.left.SameCycle c d) {pl : BBPlan D} (dat : LYCore ((st.liftAt c).blNorm d true) pl) {w : D}
    {L : List D}
    (hWo : Piece.face (((st.liftAt c).blNorm d true).S.right (((st.liftAt c).blNorm d true).blU pl true) ::
      ((st.liftAt c).blNorm d true).blR pl true :: w :: L) ∈ ((st.liftAt c).blNorm d true).pieces)
    (fresh : BBFresh Kt ((st.liftAt c).blNorm d true) pl)
    (move₁ : LeafAt ((st.liftAt c).blNorm d true).S ((st.liftAt c).blNorm d true).OuterP
      ((st.liftAt c).blNorm d true).markedP (((st.liftAt c).blNorm d true).blU pl true)) :
    UInv Kt letters decs PM (((st.liftAt c).blNorm d true).lyoNext Kt move₁).strip ∧
      Fintype.card (move₁.cut ((st.liftAt c).blNorm d true).C).Dart < Fintype.card D ∧
      (((st.liftAt c).blNorm d true).lyoNext Kt move₁).strip.blacks.length + 1 = st.blacks.length ∧
      ∀ m₁ m₂ : ℕ, st.value Kt m₁ m₂ =
        (Kt.q : ℂ)⁻¹ * (((st.liftAt c).blNorm d true).lyoNext Kt move₁).strip.value Kt m₁ m₂ := by
  obtain ⟨hst', hv', hbl'⟩ := spot.blNorm_inv hu hp laws true hb move hcd
  have hs := hst'.lyoNext dat hWo move₁ laws hcl fresh
  have hps : (((st.liftAt c).blNorm d true).lyoNext Kt move₁).pieces =
      (st.pieces.map (Piece.rotateBy (blTurn (st.S.right d)))).map (Piece.pullTo (move₁.cut _).flag) := rfl
  rw [hp, pieces_rotateBy_face] at hps
  have hval : ∀ m₁ m₂ : ℕ, m₁ < Kt.q → m₂ < Kt.q → (st.liftAt c).value Kt m₁ m₂ =
      ((Kt.q : ℂ)⁻¹) ^ 1 * (((st.liftAt c).blNorm d true).lyoNext Kt move₁).value Kt m₁ m₂ := by
    intro m₁ m₂ _ _
    rw [pow_one, ← hv', OState.value_lyoNext hst'.inv dat hWo move₁ laws fresh move₁.2.1]
  obtain ⟨hU, hV⟩ := OState.step_strip hu hp spot hs hps 1 hval
  refine ⟨hU, ?_, ?_, fun m₁ m₂ => by rw [hV m₁ m₂, pow_one]⟩
  · have := (move₁.cut ((st.liftAt c).blNorm d true).C).card
    omega
  · show (((st.liftAt c).blNorm d true).lyoNext Kt move₁).blacks.length + 1 = st.blacks.length
    rw [← hbl']
    exact dat.toBBBase.bl_blacks_length

/-- A state of the open induction whose pieces have no face has no darts. -/
theorem isEmpty_of_noFace {E : Type} [Fintype E] [DecidableEq E] {s : OState E}
    (hs : OpenInv Kt letters decs PM s) (h : facePieces s.pieces = []) : IsEmpty E := by
  refine ⟨fun e => ?_⟩
  obtain ⟨e', -, L, hL, -⟩ := hs.inv.sel.outerExists e
  rw [h] at hL
  exact List.not_mem_nil hL

include hu hp spot in
/-- **Lemma 14.9(b), the final digon, on the unmarked state**: the shaded doubled leaf whose hub has no other edge,
read at its tip on `R` with the marks at the hub; the library's state after the move has no darts and the tree of the
hub as a detached piece, and its end strip has the invariant without marks and `q⁻¹` times the value. -/
theorem lyd_unmarked (laws : KitLaws Kt letters decs) (hcl : ClosedPlane Kt letters decs PM) {d : D}
    (hb : st.C.faceColour d = true) (move : LeafAt st.S st.OuterP (fun _ => False) d)
    (hcd : ¬ st.S.left.SameCycle c d) {pl : BBPlan D} (dat : LYDCore ((st.liftAt c).blNorm d true) pl)
    (fresh : BBFresh Kt ((st.liftAt c).blNorm d true) pl)
    (move₁ : LeafAt ((st.liftAt c).blNorm d true).S ((st.liftAt c).blNorm d true).OuterP
      ((st.liftAt c).blNorm d true).markedP (((st.liftAt c).blNorm d true).blU pl true)) :
    IsEmpty (move₁.cut ((st.liftAt c).blNorm d true).C).Dart ∧
      UInv Kt letters decs PM ((((st.liftAt c).blNorm d true).lydNext Kt move₁).stripEnd Kt) ∧
      Fintype.card (move₁.cut ((st.liftAt c).blNorm d true).C).Dart < Fintype.card D ∧
      ((((st.liftAt c).blNorm d true).lydNext Kt move₁).stripEnd Kt).blacks.length + 1 = st.blacks.length ∧
      ∀ m₁ m₂ : ℕ, st.value Kt m₁ m₂ =
        (Kt.q : ℂ)⁻¹ * ((((st.liftAt c).blNorm d true).lydNext Kt move₁).stripEnd Kt).value Kt m₁ m₂ := by
  obtain ⟨hst', hv', hbl'⟩ := spot.blNorm_inv hu hp laws true hb move hcd
  have hs := hst'.lydNext dat move₁ laws hcl fresh
  have hW := dat.piece
  have hp' := blNorm_pieces_lift (st := st) (c := c) d true
  rw [hp, pieces_rotateBy_face] at hp'
  have hnf : facePieces (((st.liftAt c).blNorm d true).lydNext Kt move₁).pieces = [] := by
    show facePieces ((((st.liftAt c).blNorm d true).lydPieces pl Kt).map (Piece.pullTo _)) = []
    unfold OState.lydPieces
    rw [hp'] at hW ⊢
    simp only [List.mem_singleton, Piece.face.injEq] at hW
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Piece.splitFace]
    rw [if_pos hW.symm]
    rfl
  have hE := isEmpty_of_noFace hs hnf
  have hval : ∀ m₁ m₂ : ℕ, m₁ < Kt.q → m₂ < Kt.q → (st.liftAt c).value Kt m₁ m₂ =
      (Kt.q : ℂ)⁻¹ * (((st.liftAt c).blNorm d true).lydNext Kt move₁).value Kt m₁ m₂ := by
    intro m₁ m₂ h₁ h₂
    rw [← hv', OState.value_lydNext hst'.inv dat move₁ laws fresh move₁.2.1 hst'.marks h₁ h₂]
  refine ⟨hE, OState.uinv_stripEnd hs, ?_, ?_, fun m₁ m₂ => ?_⟩
  · have := (move₁.cut ((st.liftAt c).blNorm d true).C).card
    omega
  · show 0 + 1 = st.blacks.length
    rw [← hbl']
    have := dat.toBBBase.bl_blacks_length (Kt := Kt) (s := true) (K := move₁.cut _)
      (ws := ((st.liftAt c).blNorm d true).whites) (ps := ((st.liftAt c).blNorm d true).lydPieces pl Kt)
      (om := ((st.liftAt c).blNorm d true).lydOM pl Kt (move₁.cut _))
    have hb0 : (((st.liftAt c).blNorm d true).lydNext Kt move₁).blacks = [] := OState.blacks_nil _ hs.inv
    change (((st.liftAt c).blNorm d true).lydNext Kt move₁).blacks.length + 1 = _ at this
    rw [hb0] at this
    exact this
  · rw [OState.value_liftAt hu hp spot m₁ m₂, OState.value_stripEnd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => hval a.val b.val a.isLt b.isLt

include hu hp spot in
/-- **The shapes of the shaded doubled leaf of the lift**, with fresh names: the tip on `L` (`W` inner: `LXData`, or
outer: `BDCore` with `W` an outer piece), or the tip on `R` (`W` inner: `LYData`, or outer: `LYCore` with `W` an outer
piece, or the final digon: `LYDCore`). -/
theorem bl_plan {d : D} (hb : st.C.faceColour d = true) (move : LeafAt st.S st.OuterP (fun _ => False) d)
    (hcd : ¬ st.S.left.SameCycle c d) :
    (st.C.shore d = false ∧ ∃ pl : BBPlan D, BBFresh Kt ((st.liftAt c).blNorm d false) pl ∧
      ∃ move₁ : LeafAt ((st.liftAt c).blNorm d false).S ((st.liftAt c).blNorm d false).OuterP
        ((st.liftAt c).blNorm d false).markedP (((st.liftAt c).blNorm d false).blU pl false),
        LXData ((st.liftAt c).blNorm d false) pl ∨
        (BDCore ((st.liftAt c).blNorm d false) pl ∧ ∃ w L, Piece.face
          (((st.liftAt c).blNorm d false).S.right (((st.liftAt c).blNorm d false).blU pl false) ::
            ((st.liftAt c).blNorm d false).blR pl false :: w :: L) ∈ ((st.liftAt c).blNorm d false).pieces)) ∨
    (st.C.shore d = true ∧ ∃ pl : BBPlan D, BBFresh Kt ((st.liftAt c).blNorm d true) pl ∧
      ∃ move₁ : LeafAt ((st.liftAt c).blNorm d true).S ((st.liftAt c).blNorm d true).OuterP
        ((st.liftAt c).blNorm d true).markedP (((st.liftAt c).blNorm d true).blU pl true),
        LYData ((st.liftAt c).blNorm d true) pl ∨
        (LYCore ((st.liftAt c).blNorm d true) pl ∧ ∃ w L, Piece.face
          (((st.liftAt c).blNorm d true).S.right (((st.liftAt c).blNorm d true).blU pl true) ::
            ((st.liftAt c).blNorm d true).blR pl true :: w :: L) ∈ ((st.liftAt c).blNorm d true).pieces) ∨
        LYDCore ((st.liftAt c).blNorm d true) pl) := by
  have hst := OState.openInv_liftAt hu hp spot
  have mv := spot.leafAt hu move hcd
  have hbd : (st.liftAt c).C.faceColour d = true := hb
  have hnorm : ∀ s : Bool, OpenInv Kt letters decs PM ((st.liftAt c).blNorm d s) := fun s => by
    have hb' : (st.liftAt c).C.faceColour (blE (st.liftAt c).S d s) = true := by
      rw [mv.colour_blE (st.liftAt c).C s]; exact hb
    exact ⟨hst.inv.blNorm hb', hst.marks.blNorm hst.inv hb', hst.roots.blNorm, hst.supply⟩
  have hmove : ∀ s : Bool, LeafAt ((st.liftAt c).blNorm d s).S ((st.liftAt c).blNorm d s).OuterP
      ((st.liftAt c).blNorm d s).markedP d := fun s => by
    have hb' : (st.liftAt c).C.faceColour (blE (st.liftAt c).S d s) = true := by
      rw [mv.colour_blE (st.liftAt c).C s]; exact hb
    exact LeafAt.blNorm hst.inv hb' mv
  cases hs : st.C.shore d with
  | false =>
      left
      refine ⟨rfl, ?_⟩
      obtain ⟨pl, -, hu', base, shape⟩ := hst.inv.bl_normal mv hbd (s := false) hs
      rcases shape with ⟨-, hsh, hf⟩ | ⟨e, -⟩ | ⟨e, -⟩
      · obtain ⟨zpx, zpy, zLx, zLy, fresh⟩ := base.exists_names (hnorm false).inv (hnorm false).supply
        set pl' : BBPlan D := { pl with zpx := zpx, zpy := zpy, zLx := zLx, zLy := zLy }
        have dat : BDCore ((st.liftAt c).blNorm d false) pl' := ⟨⟨base.blacks, base.shoreX⟩, hsh.1, hsh.2⟩
        have move' : LeafAt ((st.liftAt c).blNorm d false).S ((st.liftAt c).blNorm d false).OuterP
            ((st.liftAt c).blNorm d false).markedP (((st.liftAt c).blNorm d false).blU pl' false) := by
          show LeafAt _ _ _ (((st.liftAt c).blNorm d false).blU pl false)
          rw [hu']; exact hmove false
        refine ⟨pl', fresh, move', ?_⟩
        rcases hf with hWi | hWo
        · exact Or.inl ⟨dat, hWi⟩
        · exact Or.inr ⟨dat, _, _, hWo⟩
      · exact absurd e (by decide)
      · exact absurd e (by decide)
  | true =>
      right
      refine ⟨rfl, ?_⟩
      obtain ⟨pl, -, hu', base, shape⟩ := hst.inv.bl_normal mv hbd (s := true) hs
      obtain ⟨zpx, zpy, zLx, zLy, fresh⟩ := base.exists_names (hnorm true).inv (hnorm true).supply
      set pl' : BBPlan D := { pl with zpx := zpx, zpy := zpy, zLx := zLx, zLy := zLy }
      have move' : LeafAt ((st.liftAt c).blNorm d true).S ((st.liftAt c).blNorm d true).OuterP
          ((st.liftAt c).blNorm d true).markedP (((st.liftAt c).blNorm d true).blU pl' true) := by
        show LeafAt _ _ _ (((st.liftAt c).blNorm d true).blU pl true)
        rw [hu']; exact hmove true
      refine ⟨pl', fresh, move', ?_⟩
      rcases shape with ⟨e, -⟩ | ⟨-, hsh, hf⟩ | ⟨-, hsh, hW⟩
      · exact absurd e (by decide)
      · have dat : LYCore ((st.liftAt c).blNorm d true) pl' := ⟨⟨base.blacks, base.shoreX⟩, hsh.1, hsh.2⟩
        rcases hf with hWi | hWo
        · exact Or.inl ⟨dat, hWi⟩
        · exact Or.inr (Or.inl ⟨dat, _, _, hWo⟩)
      · exact Or.inr (Or.inr ⟨⟨base.blacks, base.shoreX⟩, hsh.1, hsh.2.1, hsh.2.2, hW⟩)

end BL

end SymPlGH.Decision.Even.Open
