module

public import SymPlGH.Evaluation.Symmetric.ExtrasPassage

/-!
# The reading of a unit component with the extras as a unitary monoidal functor

See Lemma 17.16 (a larger category `𝒞` contains `𝒟`) and Section 17.

The reading `toExtComponent χ` of a unit component in the component with the extras is strict monoidal
(`toExtComponentMonoidal`), additive, `ℂ`-linear (`to_ext_component_linear`), commutes with the
daggers (`toExtComponent_adjoint`), has unitary comparisons since they are identities
(`toExtComponent_μ_unitary`, `toExtComponent_ε_unitary`), and kills no nonzero arrow
(`toExtComponent_map_eq_zero`): the unit component is the quotient of the first opening by exactly the
arrows that vanish with the extras.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Opening

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  {K : CodeOpeningData Φ Kin}

attribute [local instance] openedMonoidal monoidal_opened_preadditive monoidal_opened_linear openedBraided
  Extension.openedMonoidal₂ Extension.mapOMonoidal
attribute [local instance] extended_congruence nullRel_whiskerStable component₂Preadditive
  component₂Linear component₂Monoidal component₂MonoidalPreadditive component₂MonoidalLinear
  to_component₂additive to_component₂linear toComponent₂Monoidal
attribute [local instance] component_congruence component_whisker_stable componentPreadditive componentLinear
  componentMonoidal componentBraided component_monoidal_preadditive component_monoidal_linear
attribute [local instance] toExtComponentMonoidal to_ext_component_additive

variable (χ : K.ComponentDatum)

/-- The reading of a unit component with the extras is `ℂ`-linear. -/
theorem to_ext_component_linear : (toExtComponent χ).Linear ℂ :=
  ⟨fun f c => toExtComponent_map_smul χ c f⟩

/-- **The tensor comparison of the reading is unitary.** -/
theorem toExtComponent_μ_unitary (X Y : K.Component χ) :
    (component₂Dagger χ).adjoint (Functor.LaxMonoidal.μ (toExtComponent χ) X Y) =
      Functor.OplaxMonoidal.δ (toExtComponent χ) X Y :=
  (component₂Dagger χ).adjoint_id _

/-- **The unit comparison of the reading is unitary.** -/
theorem toExtComponent_ε_unitary :
    (component₂Dagger χ).adjoint (Functor.LaxMonoidal.ε (toExtComponent χ)) =
      Functor.OplaxMonoidal.η (toExtComponent χ) :=
  (component₂Dagger χ).adjoint_id _

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
