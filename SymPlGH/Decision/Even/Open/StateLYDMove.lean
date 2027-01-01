module

public import SymPlGH.Decision.Even.Open.StateLYDInv
public import SymPlGH.Decision.Even.Open.StateLYMove

/-!
# A black leaf petal whose two ends have degree two, as a transition

Lemma 14.9 (the shaded leaf; the hub of degree two carries a mark and becomes a detached tree)
and Theorem 42.1 (a detached marked tree is retained): in the normal form for a black leaf petal whose two ends
have degree two (`BLShapeYD`), with `W` the outer face `[re₂, re₁]` of the digon, the records are those of `LYDCore`,
new legs exist (`BBBase.exists_names`), and the move (`OState.lydNext`) is a transition on four darts fewer, with one
black face fewer and `q⁻¹` times the value at mark colours below `q` (`lyd_transitionsQ`, the hypothesis `hYD` of
`bl_moveTransitionsQ`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}

/-- **A black leaf petal whose two ends have degree two as a transition** (Lemma 14.9), in the normal
form with the records `BLShapeYD` and `W` the outer face of the digon: the state after the move, on four darts fewer,
with one black face fewer and `q⁻¹` times the value at mark colours below `q`. -/
theorem lyd_transitionsQ (laws : KitLaws Kt letters decs) (hcl : ClosedPlane Kt letters decs PM)
    {D : Type} [Fintype D] [DecidableEq D] (st : OState D) (hst : OpenInv Kt letters decs PM st) {d : D}
    (move : LeafAt st.S st.OuterP st.markedP d) (_hb : st.C.faceColour d = true) {pl : BBPlan D}
    (base : BBBase st pl) (hu : st.blU pl true = d) (hsh : BLShapeYD st pl)
    (hW : Piece.face [st.S.right (st.blU pl true), st.blR pl true] ∈ st.pieces) :
    st.HasTransitionsQ Kt (OpenInv Kt letters decs PM) := by
  subst hu
  obtain ⟨zpx, zpy, zLx, zLy, fresh⟩ := base.exists_names hst.inv hst.supply
  have dat : LYDCore st { pl with zpx := zpx, zpy := zpy, zLx := zLx, zLy := zLy } :=
    ⟨⟨base.blacks, base.shoreX⟩, hsh.1, hsh.2.1, hsh.2.2, hW⟩
  have move' : LeafAt st.S st.OuterP st.markedP
      (st.blU { pl with zpx := zpx, zpy := zpy, zLx := zLx, zLy := zLy } true) := move
  have hcard : Fintype.card (move'.cut st.C).Dart < Fintype.card D := by
    have := (move'.cut st.C).card
    omega
  refine ⟨(move'.cut st.C).Dart, inferInstance, inferInstance, [st.lydNext Kt move'], 1, hcard,
    fun s hs => ?_, fun s hs => ?_, fun m₁ m₂ hm₁ hm₂ => ?_⟩
  · rw [List.mem_singleton.mp hs]
    exact hst.lydNext dat move' laws hcl fresh
  · rw [List.mem_singleton.mp hs]
    exact dat.toBBBase.bl_blacks_length
  · rw [pow_one, List.map_singleton, List.sum_singleton]
    exact OState.value_lydNext hst.inv dat move' laws fresh move'.2.1 hst.marks hm₁ hm₂

end SymPlGH.Decision.Even.Open
