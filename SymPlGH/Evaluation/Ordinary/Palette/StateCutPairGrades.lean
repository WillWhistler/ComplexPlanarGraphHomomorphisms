module

public import SymPlGH.Evaluation.Ordinary.Palette.StateCutGradeLabelGraded
public import SymPlGH.Evaluation.Ordinary.Palette.StateCutTags
public import SymPlGH.Evaluation.Symmetric.CutFermionPairGrades

/-!
# The pair support of the grade factors of the strand at the labels of a fermion of the cut

See Lemmas 17.16 and 17.27. The scaled pinned grade reader of
the strand at an opened point `t` kills every arrow into a roster cut that is not the roster shift of the source by a
label of the grade of `t` (`stateCut_gradeLabel_support_graded`); so the images at the pointed cut category of the
scaled pins have the pair support of their grades at the labels over the pairs of a fermion of the cut
(`stateCut_pairGradeSupport`, from `cutFermion_pairGradeSupport`), for both exponents of the fermion.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Ordinary.TypedRecord (LineLetter CompiledLetter)

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (Pd : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

variable {C : Type} [Category.{0} C] [MonoidalCategory C] [BraidedCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [RigidCategory C] [IsIdempotentComplete C]
  {Γ : Type} [CommGroup Γ] [Fintype Γ] {G : GradeProjectors C Γ} {T : G.toStructuralGrading.Balanced}
  {monodromy : ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom =
    ∑ a, ∑ b, T.phase a b • ((G.projection a).app X ⊗ₘ (G.projection b).app Y)}
  (Ssym : SymmetryInput G T monodromy)

attribute [local instance] gradeSplitInst1 gradeSplitInst2 gradeSplitInst3 gradeSplitInst4 gradeSplitInst5
  gradeSplitInst6 gradeSplitInst7 gradeSplitInst8 gradeSplitInst9 gradeSplitInst10 gradeSplitInst11

variable {P : Type} [Category.{0} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
  [MonoidalPreadditive P] [MonoidalLinear ℂ P] {paletteDagger : MonoidalDagger P}
  (A : C ⥤ P) [A.Monoidal] [A.Additive] [A.Linear ℂ]
  {J' : G.Even T ⥤ Center P} [J'.Braided] {dE : MonoidalDagger (G.Even T)}
  (Kf : DaggerFibre dE paletteDagger (centralImage J') Ssym.fib)
  (passageUnitary : ∀ (X : G.Even T) (Y : P), paletteDagger.adjoint (centralPassage J' X Y).hom =
    (centralPassage J' X Y).inv)
  (τ : centralImage J' ≅ centralImage (G.evenCenter T) ⋙ A) [NatTrans.IsMonoidal τ.hom]

attribute [local instance] readingCutOpenedMonoidal readingCutOpenedPreadditive readingCutOpenedLinear
  readingCutInclusion

variable (N : CStarNorm (daggerMonoidalOpened Kf passageUnitary).toComplexDagger) [hN : N.TensorContractive]

attribute [local instance] readingCutCompletedMonoidal readingCutCompletedPreadditive readingCutCompletedLinear
  readingCutToCompleted readingCutNKaroubiLinear readingCutNKaroubiMonoidal readingCutNKaroubiPreadditive
  readingCutNKaroubiMonoidalLinear readingCutProjectionMonoidal readingCutProjectionIncl
  readingCutDCProjectionMonoidal readingCutProjectionContractive readingCutProjectionCompleted
  readingCutProjectionCompletedPreadditive readingCutProjectionCompletedLinear readingCutProjectionToCompleted

variable (Sel : CompletedOrbitSelection (completedProjectionNorm N)
  (InvertibleLabel (Karoubi (Opened (centralImage (GradeProjectors.evenCenter G T)) Ssym.fib))))

attribute [local instance] readingCutResolves readingCutCongruence readingCutQuotientMonoidal
  readingCutQuotientProjection readingCutQuotientPreadditive readingCutQuotientLinear readingCutKaroubiMonoidal
  readingCutKaroubiLinear readingCutKaroubiPreadditive readingCutKaroubiMonoidalLinear
  readingCutCutProjectionMonoidal readingCutCutIncl paletteOrbitCutMonoidal
attribute [local instance] paletteOrbitCut_additive paletteOrbitCut_linear

variable (R : GeneratedReading paletteDagger (statePalette Pd words)) (hR : R.UnitDetects)
  {D : ℕ} (O : OpenedPoints paletteDagger (R.w (.letter none)) D)

set_option hygiene false in
local notation "lgr" => (GradeProjectors.toStructuralGrading (GradeProjectors.karoubi (GradeProjectors.opened
  (GradeProjectors.evenCenter G T) Ssym.fib G (GradeProjectors.evenCenter_neutral G T)))).labelGrade
    (openedKaroubiUnit_scalarSimple (GradeProjectors.evenCenter G T) Ssym.fib)

include hR in
/-- **The images of the scaled pins at the pointed cut category have the pair support of their grades at the labels
over the pairs of a fermion of the cut** (Lemmas 17.16 and 17.27), when the pin at every opened point `t` is a
conjugated multiple of a conjugate of the image of the grade projector of `tg t`, the labels of the selected orbit are
the images of the invertible labels, the grade of the labels has kernel `{1, fl}` with a section `φ`, and the fermion
moves the roster cuts as the roster shift by `fl`. -/
theorem stateCut_pairGradeSupport (hS : StructuralPointedPalette Ssym)
    (hL : ∀ x, Sel.labels.obj x = (completedProjectionFunctor (daggerMonoidalOpened Kf passageUnitary) N).obj
      ((IdempotentCompletion.liftFunctor (mapOpened (centralImage (GradeProjectors.evenCenter G T))
        (centralImage J') A τ Ssym.fib)).obj x.obj))
    (squares : ∀ {X Y : (completedProjectionNorm N).Completed} (f : X ⟶ Y),
      ∃ g : X ⟶ X, f ≫ (completedProjectionNorm N).dagger.adjoint f =
        g ≫ (completedProjectionNorm N).dagger.adjoint g)
    (tg : Fin D → Γ) (V : C)
    (hpin : ∀ t, ∃ (Y : P) (a : R.w (.letter (some CompiledLetter.even)) ⟶ Y) (c : ℂ) (u : Y ⟶ A.obj V)
      (v : A.obj V ⟶ Y) (b : Y ⟶ R.w (.letter (some CompiledLetter.even))),
      pin paletteDagger (R.G (stateReadA Pd words) ≫
          (R.e (.letter none) (.letter (some CompiledLetter.even))).hom) (O.pt t) =
        a ≫ (c • (u ≫ A.map ((G.projection (tg t)).app V) ≫ v)) ≫ b)
    (cf : CutFermion Sel squares) (hgrade : ∀ a b, lgr (a * b) = lgr a * lgr b)
    (fl : InvertibleLabel (Karoubi (Opened (centralImage (GradeProjectors.evenCenter G T)) Ssym.fib)))
    (hker : ∀ a b, lgr a = lgr b → a = b ∨ a = fl * b) (hcomm : ∀ a b : InvertibleLabel (Karoubi (Opened
      (centralImage (GradeProjectors.evenCenter G T)) Ssym.fib)), a * b = b * a)
    (φ : Γ → InvertibleLabel (Karoubi (Opened (centralImage (GradeProjectors.evenCenter G T)) Ssym.fib)))
    (hφ : ∀ g, lgr (φ g) = g)
    (hσe : (orbitRosterPointed Sel squares).labelShift cf.square =
      (letI := Sel.finiteLabels
       letI := completedUnitAction (completedProjectionNorm N) Sel.dagger Sel.dagger_eq Sel.labels.obj
         Sel.labels.inverse Sel.labels.unitIso Sel.labels.tensorIso
       rosterShift Sel fl))
    (c : ℂ) :
    letI := rosterPairAction Sel squares lgr hgrade fl hker hcomm φ hφ _ _ hσe
    cf.labels.PairGradeSupport
      (fun t => (paletteOrbitCut Kf passageUnitary N Sel).map
        (X := (R.w (.letter (some CompiledLetter.even)))) (Y := (R.w (.letter (some CompiledLetter.even))))
        (c • statePinA Pd words R O t)) tg :=
  cutFermion_pairGradeSupport Sel squares cf lgr hgrade fl hker hcomm φ hφ hσe _ tg fun t x z w hz => by
    let := Sel.finiteLabels
    have h := stateCut_gradeLabel_support_graded Pd words Ssym A Kf passageUnitary τ N Sel R hR O hS hL squares tg V
      hpin t x z w hz
    have hpp := stateCut_pinned_pin Pd words Kf passageUnitary N Sel R hR O
      (hFD := (orbitCut_pointedLabels (completedProjectionNorm N) Sel.dagger Sel.dagger_eq Sel.labels.obj
        Sel.labels.inverse Sel.labels.unitIso Sel.labels.tensorIso Sel.point squares).1) t
    have h' := Eq.mp (congrArg (fun y => w ≫ (y ▷ (orbitRosterPointed Sel squares).obj z) = 0) hpp) h
    have e1 := (paletteOrbitCut Kf passageUnitary N Sel).map_smul (X := R.w (.letter (some CompiledLetter.even)))
      (Y := R.w (.letter (some CompiledLetter.even))) c (statePinA Pd words R O t)
    refine Eq.mpr (congrArg (fun y => w ≫ (y ▷ (orbitRosterPointed Sel squares).obj z) = 0) e1) ?_
    refine Eq.mpr (congrArg (fun y => w ≫ y = 0) (MonoidalLinear.smul_whiskerRight _ _ _)) ?_
    exact (Linear.comp_smul _ _ _ _ _ _).trans ((congrArg (c • ·) (h'.trans (Limits.zero_comp (f := 𝟙 _)).symm)).trans
      ((Linear.comp_smul _ _ _ _ _ _).symm.trans Limits.zero_comp))

end SymPlGH.Evaluation.Ordinary.Palette
