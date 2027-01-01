module

public import SymPlGH.Evaluation.Symmetric.UnitStateRows
public import SymPlGH.Evaluation.Symmetric.ComponentInputs

/-!
# Nonzero arrows generate the unit

See Lemma 17.16 and Section 17 (positivity on a unit component).

In a monoidal dagger category with right duals, a faithful state on the scalars and scalar
endomorphisms of the unit, every nonzero arrow `f : X ⟶ Y` generates the unit as a two-sided tensor
ideal: the closure `η ≫ ((f ≫ f†) ▷ Xᘁ) ≫ η†` is the square of the bend `η ≫ (f ▷ Xᘁ)`, nonzero since
the snake recovers `f` from the bend (`closure_ne_zero`), hence a nonzero multiple `c • 𝟙` of the
identity of the unit, and `c⁻¹ • (λ ≫ (f† ▷ Xᘁ) ≫ η†) ∘ (𝟙 ◁ (f ▷ Xᘁ)) ∘ (η ≫ λ⁻¹) = 𝟙`
(`unit_factor_of_ne_zero`). A unit component has these data (`component_unit_factor`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.ComplexDagger

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RightRigidCategory C] {d : MonoidalDagger C}

end SymPlGH.ComplexDagger

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory SymPlGH.ComplexDagger
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.Tensor.Opening

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  {K : CodeOpeningData Φ Kin}

attribute [local instance] component_congruence component_whisker_stable componentPreadditive componentLinear
  componentMonoidal componentBraided component_monoidal_preadditive component_monoidal_linear componentRightRigid

variable (χ : K.ComponentDatum)

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
