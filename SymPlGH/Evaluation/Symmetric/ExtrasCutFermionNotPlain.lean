module

public import SymPlGH.Evaluation.Symmetric.ExtrasCutFermion
public import SymPlGH.Evaluation.Symmetric.StructuralPaletteClosed

/-!
# The fermion at the pointed cut category when the grade of labels has a kernel

See Lemma 17.16 and Section 17 (point-freeness, the unit actions and the unitary square, the fermionic palette at the
cut, and the plain case). Let the completed second opening of a palette with the
extras be a structural pointed palette. Its neutral kernel is the identity alone or the identity and one neutral
fermion label Lemma 17.16, so when the grade of labels does not have trivial kernel (the case other than the plain
case) a neutral fermion label exists (`exists_neutralFermion_of_not_plain`): of the neutral grade, different from
the identity, with square the identity, twist and self-braiding `-1`, and transparent. Its image at the pointed cut
category of every selected orbit is a fermion moving every roster cut (`cutFermion_of_not_plain`), for any dagger
on the even part, through `exists_extrasCutFermion`.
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

/-- **A neutral fermion label outside the plain case** (Lemma 17.16): when the grade of labels of a structural
pointed palette does not have trivial kernel, its neutral kernel is the identity and a neutral fermion label. -/
theorem exists_neutralFermion_of_not_plain (hS : StructuralPointedPalette Ssym)
    (hnp : ¬ ∀ a : InvertibleLabel (Karoubi (Opened (centralImage (G.paletteGrades.evenCenter T')) Ssym.fib)),
      (GradeProjectors.toStructuralGrading (GradeProjectors.karoubi (GradeProjectors.opened
        (GradeProjectors.evenCenter G.paletteGrades T') Ssym.fib G.paletteGrades
        (GradeProjectors.evenCenter_neutral G.paletteGrades T')))).labelGrade
          (openedKaroubiUnit_scalarSimple (GradeProjectors.evenCenter G.paletteGrades T') Ssym.fib) a = 1 → a = 1) :
    ∃ fl, (GradeProjectors.toStructuralGrading (GradeProjectors.karoubi (GradeProjectors.opened
      (GradeProjectors.evenCenter G.paletteGrades T') Ssym.fib G.paletteGrades
      (GradeProjectors.evenCenter_neutral G.paletteGrades T')))).NeutralFermion
        (openedKaroubiBalancedOfMonodromySum (GradeProjectors.evenCenter G.paletteGrades T') Ssym.fib T'
          G.paletteGrades (GradeProjectors.evenCenter_neutral G.paletteGrades T')
          (GradeProjectors.evenCenter_neutral G.paletteGrades T') (GradeProjectors.evenCenter_even G.paletteGrades T')
          (G.paletteGrades.evenCenter_passage T') monodromy)
        (openedKaroubiUnit_scalarSimple (GradeProjectors.evenCenter G.paletteGrades T') Ssym.fib) fl := by
  rcases hS.2.2.1 with plain | ⟨fl, hf, -⟩
  · exact absurd plain hnp
  · exact ⟨fl, hf⟩

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
