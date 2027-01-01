module

public import SymPlGH.Evaluation.Ordinary.Palette.StatePalettePin
public import SymPlGH.Evaluation.Ordinary.Palette.StateCutGradeLabel

/-!
# The grade–label link of the palette with field lines on states at a selected orbit

Lemmas 17.15, 17.16 and 17.27. Let the palette with the extras be opened along a central
functor of the even part of the grades of the palette of a unit component, with the fibre of symmetry
inputs whose completed second opening is a structural pointed palette, and let a selected orbit of the
completion carry the images of its invertible labels. In the plain case (the grade of labels has trivial
kernel) and when every opened point of the code is the label of a grade:

* every opened point of the code is the label of exactly one grade (`tagGrade`, `tagGrade_label`,
  `tagGrade_eq_iff`), and the grades of the opened points are all the grades, each once (`tagGrade_bijective`);
* the pin of the grade reader of the strand at an opened point, in the palette with the extras, is a
  conjugated multiple of the included grade projector of the grade of the point (`statePalette_pin_grade`,
  from `statePalette_pin`, `toExtended_pin_label` and `paletteInclusion_grade`);
* so at the pointed cut category the pinned reader has label support the roster shift by the label of the
  grade of the point (`statePaletteCut_gradeLabel`, from `stateCut_gradeLabel_support`); the shifts compose by
  the group law of the grades (`stateCut_gradeShift_mul`).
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

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))
  {Φ : TypedFamily (liftAlph L P.hdiag P.frt)} {Kin : Structural.CodeOpeningInput Φ.passage}
  (Kc : CodeOpeningData Φ Kin)
  (hG : ∀ A, PassesExtras (Φ := Φ) (E := LineExtra P words) (t := lineExtraMat P words)
    ((centralImage Kc.J).obj A))
  (char : letI := (Kc.extensionOfPassing (LineExtra P words) (lineExtraMat P words) hG).openedMonoidal₂
      UnitCharacter (Kc.extensionOfPassing (LineExtra P words) (lineExtraMat P words) hG).openedDagger₂)
  (D₁ : LetterDuals (liftAlph L P.hdiag P.frt)) (hK : Kin.code = codePK P.atoms)

section Link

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

local notation "κ" => (Word.letter (none : PLetter L.period))
local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

/-- The grade of an opened point of the code. -/
def tagGrade (hlabel : Function.Surjective G.label) (t : Fin (Fintype.card Kc.Point)) : G.Γ :=
  Classical.choose (hlabel ((Fintype.equivFin Kc.Point).symm t))

/-- The opened point of the code is the label of its grade. -/
theorem tagGrade_label (hlabel : Function.Surjective G.label) (t : Fin (Fintype.card Kc.Point)) :
    G.label (tagGrade P words Kc hG char G hlabel t) = (Fintype.equivFin Kc.Point).symm t :=
  Classical.choose_spec (hlabel ((Fintype.equivFin Kc.Point).symm t))

/-- The grade of an opened point is the only grade labelled by that point. -/
theorem tagGrade_eq_iff (hlabel : Function.Surjective G.label) (t : Fin (Fintype.card Kc.Point)) (g : G.Γ) :
    tagGrade P words Kc hG char G hlabel t = g ↔ G.label g = (Fintype.equivFin Kc.Point).symm t :=
  ⟨fun h => h ▸ tagGrade_label P words Kc hG char G hlabel t,
    fun h => G.label_injective ((tagGrade_label P words Kc hG char G hlabel t).trans h.symm)⟩

/-- **The grades of the opened points are all the grades, each once.** -/
theorem tagGrade_bijective (hlabel : Function.Surjective G.label) :
    Function.Bijective (tagGrade P words Kc hG char G hlabel) :=
  ⟨fun t t' h => (Fintype.equivFin Kc.Point).symm.injective
      ((tagGrade_label P words Kc hG char G hlabel t).symm.trans
        ((congrArg G.label h).trans (tagGrade_label P words Kc hG char G hlabel t'))),
    fun g => ⟨Fintype.equivFin Kc.Point (G.label g),
      (tagGrade_eq_iff P words Kc hG char G hlabel _ g).2 ((Fintype.equivFin Kc.Point).symm_apply_apply _).symm⟩⟩

set_option maxHeartbeats 400000 in
/-- **The grade reader of the strand pinned at the opened point of a grade, in the palette with the extras,
is `1/√d` times the included grade projector of the palette**, conjugated by the identification of the
strand ranges and the identity corner. -/
theorem statePalette_pin_grade (hr : Kin.reader = codeReader P.atoms) (g : G.Γ) (t : Fin (Fintype.card Kc.Point))
    (hg : G.label g = (Fintype.equivFin Kc.Point).symm t) :
    pin (paletteDagger₂ (stateDatum P words Kc hG char))
        ((statePaletteReading P words Kc hG char D₁).G (stateReadA P words) ≫
          ((statePaletteReading P words Kc hG char D₁).e κ αA).hom)
        ((statePalettePoints P words Kc hG char D₁ hK).pt t) =
      (projectionIncl (component₂Dagger (stateDatum P words Kc hG char))).map
          ((toComponent₂ (stateDatum P words Kc hG char)).map
            ((Extension.ι₂ (stateDatum P words Kc hG char).ext).map (strandRangeIso (Φ := Φ) P words).inv)) ≫
        ((((Real.sqrt G.d : ℝ) : ℂ))⁻¹ • ((paletteStrandIso P words Kc hG char).inv ≫
          (paletteInclusion (stateDatum P words Kc hG char)).map
            ((G.paletteGrades.projection g).app (paletteStrand (stateDatum P words Kc hG char))) ≫
          (paletteStrandIso P words Kc hG char).hom)) ≫
        (projectionIncl (component₂Dagger (stateDatum P words Kc hG char))).map
          ((toComponent₂ (stateDatum P words Kc hG char)).map
            ((Extension.ι₂ (stateDatum P words Kc hG char).ext).map (strandRangeIso (Φ := Φ) P words).hom)) :=
  (statePalette_pin P words Kc hG char D₁ hK hr t).trans
    ((congrArg (fun z => (projectionIncl (component₂Dagger (stateDatum P words Kc hG char))).map
        ((toComponent₂ (stateDatum P words Kc hG char)).map
          ((Extension.ι₂ (stateDatum P words Kc hG char).ext).map (strandRangeIso (Φ := Φ) P words).inv) ≫ z ≫
        (toComponent₂ (stateDatum P words Kc hG char)).map
          ((Extension.ι₂ (stateDatum P words Kc hG char).ext).map (strandRangeIso (Φ := Φ) P words).hom)))
      ((congrArg (fun a => (toExtended (stateDatum P words Kc hG char)).map
          (pin Kc.openedDagger Kc.openedReaderAdj (Kc.openedPoint a))) hg.symm).trans
        (toExtended_pin_label (stateDatum P words Kc hG char) G g))).trans
    ((map_conj_smul (projectionIncl (component₂Dagger (stateDatum P words Kc hG char))) _ _ _ _).trans
    (congrArg (fun z => (projectionIncl (component₂Dagger (stateDatum P words Kc hG char))).map
        ((toComponent₂ (stateDatum P words Kc hG char)).map
          ((Extension.ι₂ (stateDatum P words Kc hG char).ext).map (strandRangeIso (Φ := Φ) P words).inv)) ≫
        ((((Real.sqrt G.d : ℝ) : ℂ))⁻¹ • z) ≫
        (projectionIncl (component₂Dagger (stateDatum P words Kc hG char))).map
          ((toComponent₂ (stateDatum P words Kc hG char)).map
            ((Extension.ι₂ (stateDatum P words Kc hG char).ext).map (strandRangeIso (Φ := Φ) P words).hom)))
      (paletteInclusion_grade P words Kc hG char G g))))

set_option maxHeartbeats 800000 in
/-- **The grade–label link at the selected orbit** (Theorem 17.23: on crossing a strand from right to left
its prescribed permutation is used. This is the invertible action of a physical grade; Lemma 17.16):
the grade reader of the strand pinned at an
opened point `t` has label support the roster shift by the label of the grade of `t`, when the labels of the
selected orbit are the images of the invertible labels of the completed second opening, the grade of labels has
trivial kernel, and every opened point of the code is the label of a grade. The shifts compose by
the group law of the grades (`stateCut_gradeShift_mul`). -/
theorem statePaletteCut_gradeLabel (hr : Kin.reader = codeReader P.atoms)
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
    (t : Fin (Fintype.card Kc.Point)) :
    type_of% (stateCut_gradeLabel_support P words Ssym (paletteInclusion (stateDatum P words Kc hG char)) Kf
      passageUnitary τ N S (statePaletteReading P words Kc hG char D₁)
      (statePaletteReading_unitDetects P words Kc hG char D₁) (statePalettePoints P words Kc hG char D₁ hK) hS plain hL
      squares (tagGrade P words Kc hG char G hlabel) (paletteStrand (stateDatum P words Kc hG char))
      (fun s => ⟨_, _, _, _, _, _, statePalette_pin_grade P words Kc hG char D₁ hK G hr
        (tagGrade P words Kc hG char G hlabel s) s (tagGrade_label P words Kc hG char G hlabel s)⟩) t) :=
  stateCut_gradeLabel_support P words Ssym (paletteInclusion (stateDatum P words Kc hG char)) Kf passageUnitary τ N S
    (statePaletteReading P words Kc hG char D₁) (statePaletteReading_unitDetects P words Kc hG char D₁)
    (statePalettePoints P words Kc hG char D₁ hK) hS plain hL squares (tagGrade P words Kc hG char G hlabel)
    (paletteStrand (stateDatum P words Kc hG char))
    (fun s => ⟨_, _, _, _, _, _, statePalette_pin_grade P words Kc hG char D₁ hK G hr
      (tagGrade P words Kc hG char G hlabel s) s (tagGrade_label P words Kc hG char G hlabel s)⟩) t

end Link

end SymPlGH.Evaluation.Ordinary.Palette
