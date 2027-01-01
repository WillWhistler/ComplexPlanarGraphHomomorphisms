module

public import SymPlGH.Literature.CompactOpeningCompletedTensor
public import SymPlGH.Literature.CompactOpeningOrbitIdeal

/-!
# Closed identities pass to the completion

See Section 17. The arrows of a completed category
are limits of original arrows, and composition and whiskering are continuous, so an identity that holds for every
original arrow and is closed in it holds for every completed arrow. Two such identities are used for the fermion: an
original idempotent that kills every original arrow into its object kills every completed one
(`completed_comp_eq_zero`), and if the left and right actions of the original endomorphisms of the unit agree on an
object, so do those of the completed ones (`completed_unitEnd_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.ComplexDagger.CStarNorm

open CategoryTheory MonoidalCategory UniformSpace
open SymPlGH.CompactOpening (leftUnitEnd rightUnitEnd)

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
variable {d : ComplexDagger C} (N : CStarNorm d)

/-- **An original idempotent that kills every original arrow into its object kills every completed one.** -/
theorem completed_comp_eq_zero {X Y : C} (p : Y ⟶ Y) (h : ∀ f : X ⟶ Y, f ≫ p = 0)
    (f : Completion (N.AlgebraicHom X Y)) : N.completedComp f (N.embed p) = 0 := by
  induction f using Completion.induction_on with
  | hp => exact isClosed_eq ((N.completedComp).continuous.clm_apply continuous_const) continuous_const
  | ih f =>
    change X ⟶ Y at f
    change N.completedComp (N.embed f) (N.embed p) = 0
    rw [completedComp_embed, h f]
    exact Completion.coe_zero

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] (H : N.TensorContractive)

/-- **If the two actions of the original endomorphisms of the unit agree on an object, so do those of the completed
endomorphisms**, written with the completed composition and whiskerings. -/
theorem completed_unitEnd_eq_raw {Z : C} (h : ∀ e : 𝟙_ C ⟶ 𝟙_ C, leftUnitEnd Z e = rightUnitEnd Z e)
    (e : Completion (N.AlgebraicHom (𝟙_ C) (𝟙_ C))) :
    N.completedComp (N.embed (λ_ Z).inv) (N.completedComp (N.completedRight H Z e) (N.embed (λ_ Z).hom)) =
      N.completedComp (N.embed (ρ_ Z).inv) (N.completedComp (N.completedLeft H Z e) (N.embed (ρ_ Z).hom)) := by
  induction e using Completion.induction_on with
  | hp => apply isClosed_eq <;> fun_prop
  | ih e =>
    change 𝟙_ C ⟶ 𝟙_ C at e
    change N.completedComp (N.embed (λ_ Z).inv) (N.completedComp (N.completedRight H Z (N.embed e))
        (N.embed (λ_ Z).hom)) =
      N.completedComp (N.embed (ρ_ Z).inv) (N.completedComp (N.completedLeft H Z (N.embed e))
        (N.embed (ρ_ Z).hom))
    simp only [completedRight_embed, completedLeft_embed, completedComp_embed]
    exact congrArg N.embed (h e)

/-- **If the two actions of the original endomorphisms of the unit agree on an object, so do those of the completed
endomorphisms.** -/
theorem completed_unitEnd_eq {Z : C} (h : ∀ e : 𝟙_ C ⟶ 𝟙_ C, leftUnitEnd Z e = rightUnitEnd Z e) :
    letI := N.monoidalCompleted H
    letI := N.monoidal_completed_preadditive (T := H)
    letI := N.monoidal_completed_linear (T := H)
    ∀ e : 𝟙_ N.Completed ⟶ 𝟙_ N.Completed,
      leftUnitEnd (C := N.Completed) Z e = rightUnitEnd (C := N.Completed) Z e :=
  fun e => N.completed_unitEnd_eq_raw H h e

end SymPlGH.ComplexDagger.CStarNorm
