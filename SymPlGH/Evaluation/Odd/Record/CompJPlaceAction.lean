module

public import SymPlGH.Evaluation.Odd.Record.CompJPointAction
public import SymPlGH.Evaluation.Odd.Codes.FrobOpenedPlaces
public import SymPlGH.Evaluation.Odd.Codes.MatrixCodeReader
/-!
# The action of a new code on the pair as an action by places (Lemmas 15.17 and 13.19)

Lemma 15.17 (the action of `J` on the pair is an algebra action), Lemma 13.19.

The slices of the action matrix of a new code on the pair of a fused letter are the passed partitions `Θ_h`
(`CodeOpening.placeSlice_pointAction`), so the action is an action by places when the `Θ_h` multiply by the product
of the code, sum with its unit to the identity and carry adjoints to the copairing
(`CodeOpening.pointAction_placeAction_of`). These laws hold when the `Θ_h` are the images `Σ_w ε(w, h) A_w` of an
action of coordinates representing a product and an adjoint that `ε` intertwines with those of the code
(`CodeOpening.pointAction_placeAction`). The opened projection of a place of the code is then
`Σ_h (z_(h, x))ᴴ ⊗ Θ_h` (`CodeOpening.openedProj_pointAction`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Codes SymPlGH.Decision.Spaces Word
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

variable {N : FrobNewCodes S} {J : N.τ} {X : Type} [Fintype X] [DecidableEq X]

/-- The slices of the action matrix of the code on the pair are its passed partitions. -/
theorem CodeOpening.placeSlice_pointAction (O : CodeOpening N J X) (j : Fin 2)
    (Act : X → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ) (h : (N.family.code (Sum.inr J)).H) :
    placeSlice (O.pointAction j Act) h = O.pointTheta j Act h :=
  rfl

/-- **The action of the code on the pair is an action by places** (Lemma 13.19) when its passed partitions multiply
by the product of the code, sum with its unit to the identity and carry adjoints to the copairing. -/
theorem CodeOpening.pointAction_placeAction_of (O : CodeOpening N J X) (j : Fin 2)
    (Act : X → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ)
    (mul : ∀ h h', O.pointTheta j Act h * O.pointTheta j Act h' =
      ∑ g, (N.family.code (Sum.inr J)).m g (h, h') • O.pointTheta j Act g)
    (unit : ∑ h, (N.family.code (Sum.inr J)).η h () • O.pointTheta j Act h = 1)
    (dagger : ∀ h, (O.pointTheta j Act h)ᴴ = ∑ c, (N.family.code (Sum.inr J)).cup h c • O.pointTheta j Act c) :
    (N.family.code (Sum.inr J)).PlaceAction (O.pointAction j Act) :=
  ⟨mul, unit, dagger⟩

end SymPlGH.Evaluation.Odd.Record
