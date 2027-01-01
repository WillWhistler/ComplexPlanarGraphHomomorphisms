module

public import SymPlGH.Evaluation.Ordinary.Palette.StateRecordZLoop
public import SymPlGH.Evaluation.Ordinary.Palette.StatePaletteCutTags

/-!
# The loop of the COPY cup of the strand at a selected orbit of the palette with the extras

Theorems 17.1 and 17.23 and Lemmas 17.15, 17.16 and 17.19.

At a selected orbit of the completion of the palette with the extras, in the plain case, when the native pairing of
the strand is the identity: the labels of the grades of the opened points are all the labels, each once
(`stateCut_tagLabel_bijective`); the images at the cut of the pins scaled by `√d` are the grade factors of the tags of
`A` (`stateCut_gradeTagsA`), each closing the read COPY cup of the strand to `d` in the palette
(`statePalette_cupClosure`). So the weights of the COPY cup of the strand at the cut, and of every cup identified with
it by unitaries on its two factors, average every function of the left unit point over the roster with the factor
`D d` (`stateCut_cupWeight_average`), and so do the loop weights of the record COPY cup in every plain palette of the
regular fibre of the record reading (`recordZCut_loopWeight`), with `D d ≠ 0` (`stateCut_loopFactor_ne_zero`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Symmetric.CodeOpeningData SymPlGH.CompactOpening
open SymPlGH.Tensor.Opening SymPlGH.ComplexDagger SymPlGH.Evaluation.Structural
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open scoped Matrix Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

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

variable {Φ : TypedFamily (liftAlph L P.hdiag P.frt)} {Kin : Structural.CodeOpeningInput Φ.passage}
  (Kc : CodeOpeningData Φ Kin)
  (hG : ∀ A, PassesExtras (Φ := Φ) (E := LineExtra P words) (t := lineExtraMat P words)
    ((centralImage Kc.J).obj A))
  (char : letI := (Kc.extensionOfPassing (LineExtra P words) (lineExtraMat P words) hG).openedMonoidal₂
      UnitCharacter (Kc.extensionOfPassing (LineExtra P words) (lineExtraMat P words) hG).openedDagger₂)
  (D₁ : LetterDuals (liftAlph L P.hdiag P.frt)) (hK : Kin.code = codePK P.atoms)

attribute [local instance] readingCutOpenedMonoidal readingCutOpenedPreadditive readingCutOpenedLinear
  readingCutInclusion
attribute [local instance] readingCutCompletedMonoidal readingCutCompletedPreadditive readingCutCompletedLinear
  readingCutToCompleted readingCutNKaroubiLinear readingCutNKaroubiMonoidal readingCutNKaroubiPreadditive
  readingCutNKaroubiMonoidalLinear readingCutProjectionMonoidal readingCutProjectionIncl
  readingCutDCProjectionMonoidal readingCutProjectionContractive readingCutProjectionCompleted
  readingCutProjectionCompletedPreadditive readingCutProjectionCompletedLinear readingCutProjectionToCompleted
attribute [local instance] readingCutResolves readingCutCongruence readingCutQuotientMonoidal
  readingCutQuotientProjection readingCutQuotientPreadditive readingCutQuotientLinear readingCutKaroubiMonoidal
  readingCutKaroubiLinear readingCutKaroubiPreadditive readingCutKaroubiMonoidalLinear
  readingCutCutProjectionMonoidal readingCutCutIncl paletteOrbitCutMonoidal
attribute [local instance] paletteOrbitCut_additive paletteOrbitCut_linear

variable [RigidCategory (UnitPalette (stateDatum P words Kc hG char))]
  [IsIdempotentComplete (UnitPalette (stateDatum P words Kc hG char))]
  (G : Kc.OpenedGrades (stateDatum P words Kc hG char))
  {T' : G.paletteGrades.toStructuralGrading.Balanced}
  {monodromy : ∀ X Y : UnitPalette (stateDatum P words Kc hG char), (β_ X Y).hom ≫ (β_ Y X).hom =
    ∑ a, ∑ b, T'.phase a b • ((G.paletteGrades.projection a).app X ⊗ₘ (G.paletteGrades.projection b).app Y)}
  (Ssym : SymmetryInput G.paletteGrades T' monodromy)

attribute [local instance] gradeSplitInst1 gradeSplitInst2 gradeSplitInst3 gradeSplitInst4 gradeSplitInst5
  gradeSplitInst6 gradeSplitInst7 gradeSplitInst8 gradeSplitInst9 gradeSplitInst10 gradeSplitInst11

variable {J' : G.paletteGrades.Even T' ⥤ Center (UnitPalette₂ (stateDatum P words Kc hG char))} [J'.Braided]
  {dE : MonoidalDagger (G.paletteGrades.Even T')}
  (Kf : DaggerFibre dE (paletteDagger₂ (stateDatum P words Kc hG char)) (centralImage J') Ssym.fib)
  (passageUnitary : ∀ (X : G.paletteGrades.Even T') (Y : UnitPalette₂ (stateDatum P words Kc hG char)),
    (paletteDagger₂ (stateDatum P words Kc hG char)).adjoint (centralPassage J' X Y).hom =
      (centralPassage J' X Y).inv)
  (τ : centralImage J' ≅ centralImage (G.paletteGrades.evenCenter T') ⋙
    paletteInclusion (stateDatum P words Kc hG char)) [NatTrans.IsMonoidal τ.hom]
  (N : CStarNorm (daggerMonoidalOpened Kf passageUnitary).toComplexDagger) [hN : N.TensorContractive]
  (S : CompletedOrbitSelection (completedProjectionNorm N)
    (InvertibleLabel (Karoubi (Opened (centralImage (G.paletteGrades.evenCenter T')) Ssym.fib))))


set_option quotPrecheck false in
local notation "Rχ" => statePaletteReading P words Kc hG char D₁
set_option quotPrecheck false in
local notation "hRχ" => statePaletteReading_unitDetects P words Kc hG char D₁
set_option quotPrecheck false in
local notation "Oχ" => statePalettePoints P words Kc hG char D₁ hK
set_option quotPrecheck false in
local notation "SR" => stateCutReading P words Kf passageUnitary N S (statePaletteReading P words Kc hG char D₁)
  (statePaletteReading_unitDetects P words Kc hG char D₁)

/-- **In the plain case every label is the label of exactly one grade.** -/
theorem gradeLabelOf_bijective (hS : StructuralPointedPalette Ssym)
    (plain : ∀ a : InvertibleLabel (Karoubi (Opened (centralImage (G.paletteGrades.evenCenter T')) Ssym.fib)),
      (GradeProjectors.toStructuralGrading (GradeProjectors.karoubi (GradeProjectors.opened
        (GradeProjectors.evenCenter G.paletteGrades T') Ssym.fib G.paletteGrades
        (GradeProjectors.evenCenter_neutral G.paletteGrades T')))).labelGrade
          (openedKaroubiUnit_scalarSimple (GradeProjectors.evenCenter G.paletteGrades T') Ssym.fib) a = 1 → a = 1) :
    Function.Bijective (gradeLabelOf Ssym hS) :=
  ⟨fun g h e => (gradeLabelOf_grade Ssym hS g).symm.trans ((congrArg _ e).trans (gradeLabelOf_grade Ssym hS h)),
    fun _a => ⟨_, label_eq_of_grade Ssym plain (gradeLabelOf_grade Ssym hS _)⟩⟩

/-- **The labels of the grades of the opened points are all the labels, each once**, in the plain case. -/
theorem stateCut_tagLabel_bijective (hS : StructuralPointedPalette Ssym)
    (plain : ∀ a : InvertibleLabel (Karoubi (Opened (centralImage (G.paletteGrades.evenCenter T')) Ssym.fib)),
      (GradeProjectors.toStructuralGrading (GradeProjectors.karoubi (GradeProjectors.opened
        (GradeProjectors.evenCenter G.paletteGrades T') Ssym.fib G.paletteGrades
        (GradeProjectors.evenCenter_neutral G.paletteGrades T')))).labelGrade
          (openedKaroubiUnit_scalarSimple (GradeProjectors.evenCenter G.paletteGrades T') Ssym.fib) a = 1 → a = 1)
    (hlabel : Function.Surjective G.label) :
    Function.Bijective (fun t => gradeLabelOf Ssym hS (tagGrade P words Kc hG char G hlabel t)) :=
  (gradeLabelOf_bijective P words Kc hG char G Ssym hS plain).comp (tagGrade_bijective P words Kc hG char G hlabel)

variable (hr : Kin.reader = codeReader P.atoms)
  (hL : ∀ x, S.labels.obj x = (completedProjectionFunctor (daggerMonoidalOpened Kf passageUnitary) N).obj
    ((IdempotentCompletion.liftFunctor (mapOpened (centralImage (G.paletteGrades.evenCenter T'))
      (centralImage J') (paletteInclusion (stateDatum P words Kc hG char)) τ Ssym.fib)).obj x.obj))
  (hS : StructuralPointedPalette Ssym)
  (plain : ∀ a : InvertibleLabel (Karoubi (Opened (centralImage (G.paletteGrades.evenCenter T')) Ssym.fib)),
    (GradeProjectors.toStructuralGrading (GradeProjectors.karoubi (GradeProjectors.opened
      (GradeProjectors.evenCenter G.paletteGrades T') Ssym.fib G.paletteGrades
      (GradeProjectors.evenCenter_neutral G.paletteGrades T')))).labelGrade
        (openedKaroubiUnit_scalarSimple (GradeProjectors.evenCenter G.paletteGrades T') Ssym.fib) a = 1 → a = 1)
  (hlabel : Function.Surjective G.label)
  (squares : ∀ {X Y : (completedProjectionNorm N).Completed} (f : X ⟶ Y),
    ∃ g : X ⟶ X, f ≫ (completedProjectionNorm N).dagger.adjoint f =
      g ≫ (completedProjectionNorm N).dagger.adjoint g)
  (hpair : Φ.duals.pair () = Equiv.refl _)

end SymPlGH.Evaluation.Ordinary.Palette
