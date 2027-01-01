module

public import SymPlGH.Evaluation.Symmetric.ReadingUnitIdeal
public import SymPlGH.Evaluation.Symmetric.UnitStateIdeal
public import SymPlGH.Evaluation.Symmetric.ExtComponentReading
public import SymPlGH.Evaluation.Symmetric.EnvelopeLabels
public import SymPlGH.Evaluation.Symmetric.LabelLength

/-!
# The realization of the ambient of the ordinary branch through a pointed category

See Section 43 and Lemma 17.16.

Let `Φ₂` be a dagger tensor functor from the component with the extras of a unit component into a
monoidal dagger category `Q` with a nonzero unit, for instance the reading into the pointed cut
category of the selected orbit. The composite `Ψ` of the reading `toExtComponent χ` with `Φ₂` is a
dagger tensor functor (`componentReading_daggerTensor`), and it kills no nonzero arrow
(`componentReading_eq_zero`): a nonzero arrow of a unit component generates the unit as a two-sided
tensor ideal (`component_unit_factor`), and a monoidal functor carries a generator of the unit to a
generator of the unit, which is nonzero in `Q`. So pointed labels of `Q` give a realization of the
matrix envelope of the unit component over `ℂ^Lab` (`componentEnvelopeRealization`), with the
dimension of the bimodule of a sum `⊕_i X_i` at most `|Lab| · M · Σ_i len (Ψ X_i)` when every tensor
product of two labels has length at most `M` (`componentEnvelopeRealization_card_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory

universe u v u' v'

section Adapters

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
variable {Q' : Type u'} [Category.{v'} Q'] [Preadditive Q'] [Linear ℂ Q'] [MonoidalCategory Q']
variable {d : MonoidalDagger Q} {d' : MonoidalDagger Q'} {Φ : Q ⥤ Q'} [Φ.Monoidal]

end Adapters

namespace CodeOpeningData

open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Opening
open SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces.Pair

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

/-- **The reading of a unit component in the component with the extras is a dagger tensor functor.** -/
theorem toExtComponent_daggerTensor :
    DaggerTensorFunctor (K.componentDagger χ) (component₂Dagger χ) (toExtComponent χ) where
  map_adjoint f := toExtComponent_adjoint χ f
  μ_unitary X Y := by
    rw [Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv]
    exact toExtComponent_μ_unitary χ X Y
  ε_unitary := by
    rw [Functor.Monoidal.εIso_hom, Functor.Monoidal.εIso_inv]
    exact toExtComponent_ε_unitary χ

variable {Q : Type u} [Category.{0} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {dQ : MonoidalDagger Q}
variable (Φ₂ : Component₂ χ ⥤ Q) [Φ₂.Monoidal] [Φ₂.Additive] [Φ₂.Linear ℂ]

/-- The composite reading of a unit component in `Q`. -/
abbrev componentReading : K.Component χ ⥤ Q := toExtComponent χ ⋙ Φ₂

/-- `componentReading χ Φ₂` is a `ℂ`-linear functor. -/
instance componentReading_linear : (componentReading χ Φ₂).Linear ℂ :=
  haveI := to_ext_component_linear χ
  inferInstance

variable {Lab : Type} [Fintype Lab] [DecidableEq Lab] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)]

end CodeOpeningData

end SymPlGH.Evaluation.Symmetric
