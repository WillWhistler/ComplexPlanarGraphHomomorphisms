module

public import SymPlGH.Evaluation.Symmetric.ExtrasTransparency
public import SymPlGH.Evaluation.Symmetric.FermionSelection
public import SymPlGH.Evaluation.Symmetric.GradeRangeSplit
public import SymPlGH.Evaluation.Symmetric.ReadingOrbitCut

/-!
# The fermion at the pointed cut category of the palette with the extras

See Lemma 17.16 and Section
17. Let the completed second opening of a palette carry a neutral fermion label (the fermionic case of its
neutral kernel, Lemma 17.16), and let a central functor of the plus part into the palette with the extras pass through
a comparison `τ` with the inclusion of the plus part by the half-braidings by the extras. Then for every selected
orbit of the completed projections of the opening of the palette with the extras, the pointed cut category carries a
fermion moving every roster cut (`exists_extrasCutFermion`). The half-braidings by the extras of the neutral palette
objects are the images of their self-braidings (`extras_hbIso_self`) and invert the passages of the plus part
(`extras_transparent`), and the central functor intertwines the sector passages (`extras_passage_of_hbIso`), so
`nonempty_cutFermion_of_neutralFermion` applies.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Opening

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
attribute [local instance] projectionInclMonoidal toExtComponentMonoidal CompactOpening.inclusionMonoidal
attribute [local instance] OpenedGrades.group OpenedGrades.fintype OpenedGrades.decEq
attribute [local instance] readingCutOpenedMonoidal readingCutOpenedPreadditive readingCutOpenedLinear
  readingCutInclusion
attribute [local instance] readingCutCompletedMonoidal readingCutCompletedPreadditive readingCutCompletedLinear
  readingCutToCompleted readingCutNKaroubiLinear readingCutNKaroubiMonoidal readingCutNKaroubiPreadditive
  readingCutNKaroubiMonoidalLinear readingCutProjectionMonoidal readingCutProjectionIncl
  readingCutDCProjectionMonoidal readingCutProjectionContractive readingCutProjectionCompleted
  readingCutProjectionCompletedPreadditive readingCutProjectionCompletedLinear readingCutProjectionToCompleted
attribute [local instance] gradeSplitInst1 gradeSplitInst2 gradeSplitInst3 gradeSplitInst4 gradeSplitInst5
  gradeSplitInst6 gradeSplitInst7 gradeSplitInst8 gradeSplitInst9 gradeSplitInst10 gradeSplitInst11

variable {χ : K.ComponentDatum} (G : K.OpenedGrades χ) (hZ : ZeroGradePasses χ G)
  [RigidCategory (UnitPalette χ)] [IsIdempotentComplete (UnitPalette χ)]
  {T' : G.paletteGrades.toStructuralGrading.Balanced}
  {monodromy : ∀ X Y : UnitPalette χ, (β_ X Y).hom ≫ (β_ Y X).hom =
    ∑ a, ∑ b, T'.phase a b • ((G.paletteGrades.projection a).app X ⊗ₘ (G.paletteGrades.projection b).app Y)}
  (Ssym : SymmetryInput G.paletteGrades T' monodromy)

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
