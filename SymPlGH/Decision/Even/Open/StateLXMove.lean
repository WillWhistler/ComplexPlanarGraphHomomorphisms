module

public import SymPlGH.Decision.Even.Open.StateLXOuter
public import SymPlGH.Decision.Even.Open.StateBLMove

/-!
# The black leaf petal at `x` as transitions

Lemmas 14.5 and 14.9 (the leaf petal at a black face), on the open state: in the
normal form of a black leaf petal with `u = x` (the records `BLShapeX`, those of `BDCore`, and the face `W` of
`BLFace`), with new legs for the grafts (`BBBase.exists_names`), the state after the move with `W` inner
(`OState.lxNext`) or outer (`OState.lxoNext`) has the invariant of the open induction, four darts and one black face
fewer, and the value divided by `q` (`lx_transitionsQ`, the case `u = x` of `bl_moveTransitionsQ`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}

/-- **The black leaf petal at `x` as transitions** (for Theorem 42.1): in the normal form with `u = x`, the
state after the move, with `W` inner or outer, is one transition with one black face fewer and value factor `q⁻¹`. -/
theorem lx_transitionsQ (laws : KitLaws Kt letters decs) (hcl : ClosedPlane Kt letters decs PM)
    {D : Type} [Fintype D] [DecidableEq D] (st : OState D) (hst : OpenInv Kt letters decs PM st) {d : D}
    (move : LeafAt st.S st.OuterP st.markedP d) (_hb : st.C.faceColour d = true) {pl : BBPlan D}
    (base : BBBase st pl) (hu : st.blU pl false = d) (hsh : BLShapeX st pl) (hf : BLFace st pl false) :
    st.HasTransitionsQ Kt (OpenInv Kt letters decs PM) := by
  obtain ⟨zpx, zpy, zLx, zLy, fresh⟩ := base.exists_names hst.inv hst.supply
  set pl' : BBPlan D := { pl with zpx := zpx, zpy := zpy, zLx := zLx, zLy := zLy }
  have dat : BDCore st pl' := ⟨⟨base.blacks, base.shoreX⟩, hsh.1, hsh.2⟩
  have move' : LeafAt st.S st.OuterP st.markedP (st.blU pl' false) := by
    show LeafAt st.S st.OuterP st.markedP (st.blU pl false)
    rw [hu]
    exact move
  have hcard := (move'.cut st.C).card
  unfold BLFace at hf
  rcases hf with hWi | hWo
  · have datI : LXData st pl' := ⟨dat, hWi⟩
    refine ⟨(move'.cut st.C).Dart, inferInstance, inferInstance, [st.lxNext Kt move'], 1, by omega,
      fun s hs => ?_, fun s hs => ?_, fun m₁ m₂ _ _ => ?_⟩
    · rw [List.mem_singleton] at hs
      subst hs
      exact hst.lxNext datI move' laws hcl fresh
    · rw [List.mem_singleton] at hs
      subst hs
      exact dat.toBBBase.bb_blacks_length (Kt := Kt) (K := move'.cut st.C) (ws := st.lxWs pl' Kt)
        (ps := st.pieces) (om := st.outerMap)
    · rw [pow_one, List.map_singleton, List.sum_singleton]
      exact OState.value_lxNext hst.inv datI move' laws fresh move'.2.1 m₁ m₂
  · refine ⟨(move'.cut st.C).Dart, inferInstance, inferInstance, [st.lxoNext Kt move'], 1, by omega,
      fun s hs => ?_, fun s hs => ?_, fun m₁ m₂ _ _ => ?_⟩
    · rw [List.mem_singleton] at hs
      subst hs
      exact hst.lxoNext dat hWo move' laws hcl fresh
    · rw [List.mem_singleton] at hs
      subst hs
      exact dat.toBBBase.bb_blacks_length (Kt := Kt) (K := move'.cut st.C) (ws := st.whites) (ps := st.pieces)
        (om := st.blOM pl' Kt false (move'.cut st.C) st.whites)
    · rw [pow_one, List.map_singleton, List.sum_singleton]
      exact OState.value_lxoNext hst.inv dat hWo move' laws fresh move'.2.1 m₁ m₂

end SymPlGH.Decision.Even.Open
