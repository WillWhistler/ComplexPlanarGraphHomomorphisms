module

public import SymPlGH.Evaluation.Symmetric.ExtrasUnitState
public import SymPlGH.Evaluation.Symmetric.ExtrasCover
public import SymPlGH.Evaluation.Symmetric.ExtrasCentralFunctor
public import SymPlGH.Evaluation.Symmetric.ExtrasPaletteLaws
public import SymPlGH.Evaluation.Symmetric.PaletteSourceInputs
public import SymPlGH.Evaluation.Symmetric.PaletteSymmetryInput
public import SymPlGH.Evaluation.Symmetric.StructuralPalette
public import SymPlGH.Literature.CompactOpeningUnitaryPaletteSelection
public import SymPlGH.Literature.CompactOpeningEvenOrthogonalSectors
public import SymPlGH.Literature.CompactOpeningEvenUnit

/-!
# The selected orbit of the opened palette with the extras

See Lemmas 13.33 and 17.16, Theorem 13.32 and Section 17. The selection
`selectEvenCompletedPaletteOfSourceCurl` is applied with the palette of a unit component as the
structural category, the palette with the extras as the larger category, the inclusion of palettes,
the central functor of the plus part (`extrasCenter`, from `ZeroGradePasses`), and the curl twist
with the duals by mates. Every input is supplied from library statements, except the unitary
coordinates of the even fibre (the symmetry inputs `S` with its faithfulness and the three
coordinate identities, which exist by `OpenedGrades.palette_evenUnitaryCoordinates_of_letter`) and a
faithful state on the scalars of the component with the extras (`τ`, which exists for a realized
code by `CodeRealization.component₂UnitState`). The sector decomposition of the plus part is the
orthogonal decomposition by its row states (`evenOrthogonalSectorsOfEvenRows`) with the unit sector.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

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

variable (χ : K.ComponentDatum) (sectorCurl : K.SectorCurl)
  (fin : ∀ X Y : K.Component χ, FiniteDimensional ℂ (X ⟶ Y)) (G : K.OpenedGrades χ)
  (letter : Φ.LetterCurlUnitary) (hZ : ZeroGradePasses χ G)
  (τ : UnitState (component₂Dagger χ))

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
