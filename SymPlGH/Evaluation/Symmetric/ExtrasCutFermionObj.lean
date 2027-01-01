module

public import SymPlGH.Evaluation.Symmetric.ExtrasCutFermionNotPlain
public import SymPlGH.Evaluation.Symmetric.FermionSelectionObj
public import SymPlGH.Evaluation.Symmetric.OrbitCutRightShift
public import SymPlGH.Evaluation.Symmetric.Notation

/-!
# The fermion at the pointed cut category when the grade of labels has a kernel, exhibited

See Lemma 17.16 and Section 17. The fermion of the pointed cut category built from a neutral fermion
label of the completed second opening
(`exists_extrasCutFermion`) is the image of that label at the cut, and the left and right actions of the unit
endomorphisms agree on its image in the orbit quotient (`exists_extrasCutFermion_obj`).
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

local notation "Ev" => GradeProjectors.evenCenter G.paletteGrades T'
open scoped Notation.DO_M
set_option quotPrecheck false in
set_option hygiene false in
local notation "Hx" => mapOpened (centralImage (Ev)) (centralImage J') (paletteInclusion χ) τ Ssym.fib
set_option quotPrecheck false in
set_option hygiene false in
local notation "img" Y => (completedProjectionFunctor (DO) N).obj ((IdempotentCompletion.liftFunctor (Hx)).obj Y)
local notation "DKo" => GradeProjectors.karoubi (GradeProjectors.opened (Ev) Ssym.fib G.paletteGrades
  (GradeProjectors.evenCenter_neutral G.paletteGrades T'))

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
