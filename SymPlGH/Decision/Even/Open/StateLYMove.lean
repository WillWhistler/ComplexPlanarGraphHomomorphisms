module

public import SymPlGH.Decision.Even.Open.StateLYOuter
public import SymPlGH.Decision.Even.Open.StateBLMove
public import SymPlGH.Decision.Even.Open.StateBBMove

/-!
# A black leaf petal at `y` as a transition

Lemmas 14.5 and 14.9 and Theorem 42.1 (the leaf petal at a black face): in the normal form for
a black leaf petal whose end `u = y` (shore `R`) has degree two and whose hub `x` has degree at least four
(`BLShapeY`),
the records are those of `LYCore`, new legs exist (`BBBase.exists_names`), and the move with `W`
inner (`OState.lyNext`) or `W` outer (`OState.lyoNext`) is a transition on four darts fewer, with one black face fewer
(`BBBase.bl_blacks_length`) and `q⁻¹` times the value (`ly_transitionsQ`, the hypothesis `hY` of
`bl_moveTransitionsQ`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

section Shape

variable {D : Type} [Fintype D] [DecidableEq D]

/-- **A black leaf petal removes one black face**, the bigon. -/
theorem BBBase.bl_blacks_length {st : OState D} {pl : BBPlan D} (base : BBBase st pl) {Kt : OpenKit} {s : Bool}
    {K : OpenCut st.S st.C} {ws : List (WRec D)} {ps : List (Piece D)} {om : List ℕ → ℂ} :
    (st.blNext pl Kt s K ws ps om).blacks.length + 1 = st.blacks.length :=
  base.bb_blacks_length (Kt := Kt) (K := K) (ws := ws) (ps := ps) (om := om)

end Shape

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}

/-- **A black leaf petal at `y` as a transition** (for Theorem 42.1), in the normal form for a black leaf
petal with the records `BLShapeY` and the face `W` of `BLFace`: the state after the move, `W` inner or outer, on four
darts fewer, with one black face fewer and `q⁻¹` times the value. -/
theorem ly_transitionsQ (laws : KitLaws Kt letters decs) (hcl : ClosedPlane Kt letters decs PM)
    {D : Type} [Fintype D] [DecidableEq D] (st : OState D) (hst : OpenInv Kt letters decs PM st) {d : D}
    (move : LeafAt st.S st.OuterP st.markedP d) (_hb : st.C.faceColour d = true) {pl : BBPlan D}
    (base : BBBase st pl) (hu : st.blU pl true = d) (hsh : BLShapeY st pl) (hf : BLFace st pl true) :
    st.HasTransitionsQ Kt (OpenInv Kt letters decs PM) := by
  subst hu
  obtain ⟨zpx, zpy, zLx, zLy, fresh⟩ := base.exists_names hst.inv hst.supply
  have dat : LYCore st { pl with zpx := zpx, zpy := zpy, zLx := zLx, zLy := zLy } :=
    ⟨⟨base.blacks, base.shoreX⟩, hsh.1, hsh.2⟩
  have move' : LeafAt st.S st.OuterP st.markedP
      (st.blU { pl with zpx := zpx, zpy := zpy, zLx := zLx, zLy := zLy } true) := move
  have hcard : Fintype.card (move'.cut st.C).Dart < Fintype.card D := by
    have := (move'.cut st.C).card
    omega
  rcases hf with hW | hWo
  · have datW : LYData st { pl with zpx := zpx, zpy := zpy, zLx := zLx, zLy := zLy } := ⟨dat, hW⟩
    refine ⟨(move'.cut st.C).Dart, inferInstance, inferInstance, [st.lyNext Kt move'], 1, hcard,
      fun s hs => ?_, fun s hs => ?_, fun m₁ m₂ _ _ => ?_⟩
    · rw [List.mem_singleton.mp hs]
      exact hst.lyNext datW move' laws hcl fresh
    · rw [List.mem_singleton.mp hs]
      exact dat.toBBBase.bl_blacks_length
    · rw [pow_one, List.map_singleton, List.sum_singleton]
      exact OState.value_lyNext hst.inv datW move' laws fresh move'.2.1 m₁ m₂
  · refine ⟨(move'.cut st.C).Dart, inferInstance, inferInstance, [st.lyoNext Kt move'], 1, hcard,
      fun s hs => ?_, fun s hs => ?_, fun m₁ m₂ _ _ => ?_⟩
    · rw [List.mem_singleton.mp hs]
      exact hst.lyoNext dat hWo move' laws hcl fresh
    · rw [List.mem_singleton.mp hs]
      exact dat.toBBBase.bl_blacks_length
    · rw [pow_one, List.map_singleton, List.sum_singleton]
      exact OState.value_lyoNext hst.inv dat hWo move' laws fresh move'.2.1 m₁ m₂

end SymPlGH.Decision.Even.Open
