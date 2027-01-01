module

public import SymPlGH.Decision.Even.Open.StateBLData
public import SymPlGH.Decision.Even.Open.MoveTransitions

/-!
# The black leaf petal as transitions, by the shore of `u`

Lemmas 14.5 and 14.9 (the leaf petal at a black face): a black leaf petal at the
dart `d` is read in the normal form for the shore `s` of `d` (`OState.blNorm`), which keeps the value, the invariant
and the number of black faces, and there it takes one of three shapes (`StateInv.bl_normal`): `u = x` with a hub of
degree at least four, `u = y` with a hub of degree at least four, or both ends of degree two. The transitions of the
three shapes give the transitions of the black leaf petal (`bl_moveTransitionsQ`).

* `OState.HasTransitionsQ`: a finite list of states with the invariant on fewer darts, with one decrease of the number
  of black faces, whose values at mark colours below `q` sum to `q^δ` times the value of the state.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

/-- **The transitions of a state at mark colours below `q`**: the conclusion of `MoveTransitionsQ`. -/
def OState.HasTransitionsQ (Kt : OpenKit) (Inv : ∀ {D : Type} [Fintype D] [DecidableEq D], OState D → Prop)
    {D : Type} [Fintype D] [DecidableEq D] (st : OState D) : Prop :=
  ∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E) (sts : List (OState E)) (δ : ℕ),
    Fintype.card E < Fintype.card D ∧ (∀ s ∈ sts, Inv s) ∧ (∀ s ∈ sts, s.blacks.length + δ = st.blacks.length) ∧
      ∀ m₁ m₂ : ℕ, m₁ < Kt.q → m₂ < Kt.q →
        st.value Kt m₁ m₂ = ((Kt.q : ℂ)⁻¹) ^ δ * (sts.map fun s => s.value Kt m₁ m₂).sum

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}

/-- **The transitions of a state are those of a state with its value and number of black faces.** -/
theorem OState.HasTransitionsQ.of_value {Inv : ∀ {D : Type} [Fintype D] [DecidableEq D], OState D → Prop}
    {D : Type} [Fintype D] [DecidableEq D] {st st' : OState D} (h : st'.HasTransitionsQ Kt Inv)
    (hv : ∀ m₁ m₂, st'.value Kt m₁ m₂ = st.value Kt m₁ m₂) (hb : st'.blacks.length = st.blacks.length) :
    st.HasTransitionsQ Kt Inv := by
  obtain ⟨E, hE, hE', sts, δ, hc, hi, hbl, hval⟩ := h
  exact ⟨E, hE, hE', sts, δ, hc, hi, fun s hs => (hbl s hs).trans hb,
    fun m₁ m₂ h₁ h₂ => (hv m₁ m₂).symm.trans (hval m₁ m₂ h₁ h₂)⟩

/-- **The black leaf petal as transitions** (for Theorem 42.1), from the transitions of its three shapes in the
normal form: `u = x` (shape `BLShapeX`, `W` in `BLFace`), `u = y` (shape `BLShapeY`), both ends of degree two (shape
`BLShapeYD`, `W` the outer face `[right d, left d]`). -/
theorem bl_moveTransitionsQ (laws : KitLaws Kt letters decs)
    (hX : ∀ {D : Type} [Fintype D] [DecidableEq D] (st : OState D), OpenInv Kt letters decs PM st →
      ∀ {d : D}, LeafAt st.S st.OuterP st.markedP d → st.C.faceColour d = true → ∀ {pl : BBPlan D},
        BBBase st pl → st.blU pl false = d → BLShapeX st pl → BLFace st pl false →
          st.HasTransitionsQ Kt (OpenInv Kt letters decs PM))
    (hY : ∀ {D : Type} [Fintype D] [DecidableEq D] (st : OState D), OpenInv Kt letters decs PM st →
      ∀ {d : D}, LeafAt st.S st.OuterP st.markedP d → st.C.faceColour d = true → ∀ {pl : BBPlan D},
        BBBase st pl → st.blU pl true = d → BLShapeY st pl → BLFace st pl true →
          st.HasTransitionsQ Kt (OpenInv Kt letters decs PM))
    (hYD : ∀ {D : Type} [Fintype D] [DecidableEq D] (st : OState D), OpenInv Kt letters decs PM st →
      ∀ {d : D}, LeafAt st.S st.OuterP st.markedP d → st.C.faceColour d = true → ∀ {pl : BBPlan D},
        BBBase st pl → st.blU pl true = d → BLShapeYD st pl →
          Piece.face [st.S.right (st.blU pl true), st.blR pl true] ∈ st.pieces →
          st.HasTransitionsQ Kt (OpenInv Kt letters decs PM)) :
    MoveTransitionsQ Kt (OpenInv Kt letters decs PM)
      fun st d => LeafAt st.S st.OuterP st.markedP d ∧ st.C.faceColour d = true := by
  intro D _ _ st hst d ⟨move, hb⟩
  set s := st.C.shore d with hs
  have hb' : st.C.faceColour (blE st.S d s) = true := by rw [move.colour_blE st.C s]; exact hb
  have hst' : OpenInv Kt letters decs PM (st.blNorm d s) :=
    ⟨hst.inv.blNorm hb', hst.marks.blNorm hst.inv hb', hst.roots.blNorm, hst.supply⟩
  have move' := LeafAt.blNorm hst.inv hb' move
  have hv : ∀ m₁ m₂, (st.blNorm d s).value Kt m₁ m₂ = st.value Kt m₁ m₂ := fun m₁ m₂ =>
    OState.value_blNorm hst.inv hb' laws m₁ m₂
  have hbl := hst.inv.blNorm_blacks_length hb'
  obtain ⟨pl, -, hu, base, shape⟩ := hst.inv.bl_normal move hb hs.symm
  refine OState.HasTransitionsQ.of_value ?_ hv hbl
  rcases shape with ⟨e, hsh, hf⟩ | ⟨e, hsh, hf⟩ | ⟨e, hsh, hf⟩
  · rw [e] at hu
    exact hX _ hst' move' hb base hu hsh hf
  · rw [e] at hu
    exact hY _ hst' move' hb base hu hsh hf
  · rw [e] at hu hf
    exact hYD _ hst' move' hb base hu hsh hf

end SymPlGH.Decision.Even.Open
