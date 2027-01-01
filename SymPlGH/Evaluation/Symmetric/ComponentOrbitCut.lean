module

public import SymPlGH.Evaluation.Symmetric.ReadingOrbitCut
public import SymPlGH.Evaluation.Symmetric.ExtrasSelection
public import SymPlGH.Evaluation.Symmetric.ExtensionFaithful
public import SymPlGH.Evaluation.Symmetric.AmbientUnitIdeal
public import SymPlGH.Evaluation.Symmetric.ComponentRealization
public import SymPlGH.Evaluation.Symmetric.StructuralPaletteClosed

/-!
# The unit component and the component with the extras in the pointed cut category

See Lemma 17.16. The
component with the extras enters the palette with the extras by its identity projections
(`projectionIncl (component₂Dagger χ)`), and the unit component by its reading with the extras followed
by this inclusion (`componentToPalette₂`). Both are dagger tensor functors
(`component₂ToPalette₂_daggerTensor`, `componentToPalette₂_daggerTensor`). Every nonzero arrow of a unit
component generates the unit (`component_unit_factor`, from the faithful unit state), and so does the
image in the component with the extras of every nonzero arrow of the ranges with the extras
(`ambient_component₂_unitInIdeal`). Followed by the functor to the pointed cut category of a selected
orbit (`paletteOrbitCut`), these functors are dagger tensor functors that kill no such arrow
(`comp_paletteOrbitCut_daggerTensor`, `comp_paletteOrbitCut_eq_zero`); for the unit component they kill
no nonzero arrow at all.

The labels of the selected orbit of the palette with the extras (`extrasSelection`) are the invertible
labels of the completed second opening of the structural pointed palette, so their number is at most
twice the number of grades whenever that palette is pointed (`extrasSelection_labels_card`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Opening
open SymPlGH.NeutralReconstruction
open scoped Matrix

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  {K : CodeOpeningData Φ Kin}

attribute [local instance] openedMonoidal monoidal_opened_preadditive monoidal_opened_linear openedBraided
  openedRightRigid Extension.openedMonoidal₂ Extension.mapOMonoidal
attribute [local instance] component_congruence component_whisker_stable componentPreadditive componentLinear
  componentMonoidal componentBraided component_monoidal_preadditive component_monoidal_linear
  componentRightRigid componentLeftRigid
attribute [local instance] extended_congruence nullRel_whiskerStable component₂Preadditive
  component₂Linear component₂Monoidal component₂MonoidalPreadditive component₂MonoidalLinear
  to_component₂additive to_component₂linear toComponent₂Monoidal
attribute [local instance] IdempotentCompletion.monoidal IdempotentCompletion.braided karoubiLinear
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] paletteProjectionMonoidal palette₂ProjectionMonoidal paletteInclusionMonoidal
attribute [local instance] OpenedGrades.group OpenedGrades.fintype OpenedGrades.decEq
attribute [local instance] to_ext_component_additive toExtComponentMonoidal
  IdempotentCompletion.liftFunctorMonoidal

variable (χ : K.ComponentDatum)

attribute [local instance] projectionInclMonoidal

/-- **The unit component inside the palette with the extras**: its reading with the extras, with the
identity projections. -/
def componentToPalette₂ : K.Component χ ⥤ UnitPalette₂ χ :=
  toExtComponent χ ⋙ projectionIncl (component₂Dagger χ)

/-- The unit component inside the palette with the extras is strong monoidal. -/
@[instance_reducible]
def componentToPalette₂Monoidal : (componentToPalette₂ χ).Monoidal :=
  monoidalCompOf _ _ (toExtComponentMonoidal χ) (projectionInclMonoidal (component₂Dagger χ))

attribute [local instance] componentToPalette₂Monoidal

attribute [local instance] CompactOpening.inclusionMonoidal

/-- **The image in the component with the extras of a nonzero arrow of the ranges with the extras
generates the unit.** -/
theorem ambient_component₂_unitInIdeal (D₁ : LetterDuals F₁) {X Y : χ.ext.Ambient} (u : X ⟶ Y) (hu : u ≠ 0) :
    UnitInIdeal ((toComponent₂ χ).map ((Extension.ι₂ χ.ext).map u)) :=
  ((extRange_unitInIdeal _ (extendDuals χ.ext.E χ.ext.t D₁) u hu).map (Extension.ι₂ χ.ext)).map (toComponent₂ χ)

variable (sectorCurl : K.SectorCurl) (fin : ∀ X Y : K.Component χ, FiniteDimensional ℂ (X ⟶ Y))
  (G : K.OpenedGrades χ) (letter : Φ.LetterCurlUnitary) (hZ : ZeroGradePasses χ G)
  (τ : UnitState (component₂Dagger χ))

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
