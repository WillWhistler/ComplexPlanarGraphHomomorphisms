module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutInputsAtOpening
public import SymPlGH.Evaluation.Symmetric.ExtrasCutFermionNotPlain
public import SymPlGH.Evaluation.Symmetric.OrbitCutRightShift
public import SymPlGH.Evaluation.Symmetric.CutFermionBraided
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The case that is not plain at the opening datum from the braided fermions at the cut

See Lemmas 17.27 and 17.16. At the opening datum of the
palette with field lines on states at the central functor with the extras, outside the plain case the grade of labels
has a neutral fermion label, whose image at the cut is a fermion of the pointed cut category braided by the fermion
half-braiding (`CutFermionBraidedAt`); the record tags carry inputs at the cut at every braided fermion of the pointed
cut category at the image of a neutral fermion label (`CutFermionInputsAt`). Together they give the case that is not
plain (`cutBranchesAt_of_fermion`, in `CutFermionBranchesOf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Symmetric.CodeOpeningData SymPlGH.ComplexDagger
open SymPlGH.CompactOpening SymPlGH.IdempotentCompletion SymPlGH.Tensor.Opening SymPlGH.Evaluation.Frames
open SymPlGH.NeutralReconstruction
open SymPlGH.Evaluation.Ordinary.Palette (PLetter statePalette stateCutReading statePaletteReading
  statePaletteReading_unitDetects statePalettePoints stateNeutralι stateNeutralEven stateNeutralObj
  stateNeutralEvenMul stateNeutralEvenUnit stateDatum tagGrade tagGrade_bijective LineExtra lineExtraMat
  LineCodePasses liftFamilyInput)
open OrderedCoordinateMatrix Matrix SymPlGH.Algebra.SuperStar FinSuperStarAlgebra
open PlanarCounting.Statement SymPlGH.GHStatement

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
attribute [local instance] readingCutResolves readingCutCongruence readingCutQuotientMonoidal
  readingCutQuotientProjection readingCutQuotientPreadditive readingCutQuotientLinear readingCutKaroubiMonoidal
  readingCutKaroubiLinear readingCutKaroubiPreadditive readingCutKaroubiMonoidalLinear
  readingCutCutProjectionMonoidal readingCutCutIncl paletteOrbitCutMonoidal
attribute [local instance] Palette.paletteOrbitCut_additive Palette.paletteOrbitCut_linear
attribute [local instance] gradeSplitInst1 gradeSplitInst2 gradeSplitInst3 gradeSplitInst4 gradeSplitInst5
  gradeSplitInst6 gradeSplitInst7 gradeSplitInst8 gradeSplitInst9 gradeSplitInst10 gradeSplitInst11
attribute [local instance] extrasJBraided extrasτ_monoidal


without_info_trees
open scoped Notation.Pd

without_info_trees
open scoped Notation.Wd

without_info_trees
open scoped Notation.Jx

without_info_trees
open scoped Notation.τx

without_info_trees
variable {q : ℕ} {P : Presentation q}
  (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
  (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
  (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table))
  {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0) [NeZero Lf.period]


without_info_trees
set_option maxHeartbeats 1700000 in
set_option linter.unusedVariables false in
/-- **The braided fermion at the image of a neutral fermion label** (Lemma 17.16): at the opening datum, the
image at the cut of every neutral fermion label is the object of a braided fermion of the pointed cut category. -/
def CutFermionBraidedAt : Prop :=
  ∀ (Kc : @CodeOpeningData (liftAlph Lf (Pd).hdiag (Pd).frt) (liftTypedFamily Lf (Pd).hdiag (Pd).scale (Pd).frt)
        (liftFamilyInput Pd))
      (hG : ∀ A, PassesExtras (Φ := liftTypedFamily Lf (Pd).hdiag (Pd).scale (Pd).frt) (E := LineExtra Pd Wd)
        (t := lineExtraMat Pd Wd) ((centralImage Kc.J).obj A))
      (char : letI := (Kc.extensionOfPassing (LineExtra Pd Wd) (lineExtraMat Pd Wd) hG).openedMonoidal₂
        UnitCharacter (Kc.extensionOfPassing (LineExtra Pd Wd) (lineExtraMat Pd Wd) hG).openedDagger₂)
      (D₁ : LetterDuals (liftAlph Lf (Pd).hdiag (Pd).frt))
      (hK : (liftFamilyInput Pd).code = codePK (Pd).atoms)
      (hr : (liftFamilyInput Pd).reader = codeReader (Pd).atoms)
      (hcr : (liftTypedFamily Lf (Pd).hdiag (Pd).scale (Pd).frt).passage.c pair pair =
        crossing (liftAlph Lf (Pd).hdiag (Pd).frt) (codeCross (Pd).tri (codePK (Pd).atoms)) pair pair)
      (hLC : LineCodePasses Pd Wd)
      (G : Kc.OpenedGrades (stateDatum Pd Wd Kc hG char)) (hlabel : Function.Surjective G.label)
      (hZ : ZeroGradePasses (stateDatum Pd Wd Kc hG char) G)
      [RigidCategory (UnitPalette (stateDatum Pd Wd Kc hG char))]
      [IsIdempotentComplete (UnitPalette (stateDatum Pd Wd Kc hG char))]
      (fin : ∀ X Y : Kc.Component (stateDatum Pd Wd Kc hG char), FiniteDimensional ℂ (X ⟶ Y))
      {T' : G.paletteGrades.toStructuralGrading.Balanced}
      {monodromy : ∀ X Y : UnitPalette (stateDatum Pd Wd Kc hG char), (β_ X Y).hom ≫ (β_ Y X).hom =
        ∑ a, ∑ b, T'.phase a b • ((G.paletteGrades.projection a).app X ⊗ₘ (G.paletteGrades.projection b).app Y)}
      (Ssym : SymmetryInput G.paletteGrades T' monodromy) (hS : StructuralPointedPalette Ssym)
      (sq : ∀ X : UnitPalette (stateDatum Pd Wd Kc hG char), G.paletteGrades.Homogeneous X 1 →
        T'.twist.app X ≫ T'.twist.app X = 𝟙 X)
      (hfib : Ssym.fib.Faithful)
      (hInc : (inclusion (centralImage (G.paletteGrades.evenCenter T')) Ssym.fib).Faithful)
      (fibreAdjoint : ∀ {X Y : G.paletteGrades.Even T'} (f : X ⟶ Y),
          physicalMapRead Ssym.fib (Ssym.basis Y) (Ssym.basis X)
            ((G.paletteGrades.evenDagger T' paletteDagger).adjoint f) =
          (physicalMapRead Ssym.fib (Ssym.basis X) (Ssym.basis Y) f)ᴴ)
        (fibreTensor : ∀ X Y,
          (tensoratorMatrix Ssym.fib Ssym.basis X Y)ᴴ * tensoratorMatrix Ssym.fib Ssym.basis X Y = 1)
        (fibreUnit : ∀ v : Ssym.fib.obj (𝟙_ (G.paletteGrades.Even T')),
          (Functor.OplaxMonoidal.η Ssym.fib v : ℂ) =
            star ((Ssym.basis (𝟙_ _)).equivFun (Functor.LaxMonoidal.ε Ssym.fib (1 : ℂ))) ⬝ᵥ
              (Ssym.basis (𝟙_ _)).equivFun v)
        (Kf : DaggerFibre (S := G.paletteGrades.Even T')
            (paletteDagger.fullSubcategory (G.paletteGrades.evenProperty T'))
          (paletteDagger₂ (stateDatum Pd Wd Kc hG char)) (centralImage Jx) Ssym.fib)
        (passageUnitary : ∀ (X : G.paletteGrades.Even T') (Y : UnitPalette₂ (stateDatum Pd Wd Kc hG char)),
          (paletteDagger₂ (stateDatum Pd Wd Kc hG char)).adjoint (centralPassage Jx X Y).hom =
            (centralPassage Jx X Y).inv)
      (hpassage : ∀ (A : G.paletteGrades.Even T') (Y : UnitPalette₂ (stateDatum Pd Wd Kc hG char)),
        (centralPassage Jx A Y).hom ≫ (Y ◁ (τx).hom.app A) =
          ((τx).hom.app A ▷ Y) ≫ (hbIso G hZ A.obj (even_grade G T' A) Y).hom)
      (hτu : ∀ A, (paletteDagger₂ (stateDatum Pd Wd Kc hG char)).adjoint ((τx).hom.app A) = (τx).inv.app A)
      (hA : ∀ {X Y : G.paletteGrades.Even T'} (f : X ⟶ Y),
          (paletteDagger₂ (stateDatum Pd Wd Kc hG char)).adjoint ((centralImage Jx).map f) =
            (centralImage Jx).map ((paletteDagger.fullSubcategory (G.paletteGrades.evenProperty T')).adjoint f))
        (hU : (paletteDagger₂ (stateDatum Pd Wd Kc hG char)).adjoint (Functor.LaxMonoidal.ε (centralImage Jx)) =
          Functor.OplaxMonoidal.η (centralImage Jx))
        (hT : ∀ A B, (paletteDagger₂ (stateDatum Pd Wd Kc hG char)).adjoint
          (Functor.OplaxMonoidal.δ (centralImage Jx) A B) = Functor.LaxMonoidal.μ (centralImage Jx) A B)
      (hKf : @Eq (DaggerFibre (S := G.paletteGrades.Even T')
          (paletteDagger.fullSubcategory (G.paletteGrades.evenProperty T'))
          (paletteDagger₂ (stateDatum Pd Wd Kc hG char)) (centralImage Jx) Ssym.fib) Kf
        (daggerFibreOfUnitaryCoordinates (S := G.paletteGrades.Even T')
            (paletteDagger.fullSubcategory (G.paletteGrades.evenProperty T'))
          (paletteDagger₂ (stateDatum Pd Wd Kc hG char)) (centralImage Jx) Ssym.fib Ssym.basis
          fibreAdjoint fibreTensor fibreUnit hA hU hT))
      (N : CStarNorm (daggerMonoidalOpened Kf passageUnitary).toComplexDagger) [N.TensorContractive]
        (S : CompletedOrbitSelection (completedProjectionNorm N)
          (InvertibleLabel (Karoubi (Opened (centralImage (G.paletteGrades.evenCenter T')) Ssym.fib))))
        (squares : ∀ {X Y : (completedProjectionNorm N).Completed} (f : X ⟶ Y),
          ∃ g : X ⟶ X, f ≫ (completedProjectionNorm N).dagger.adjoint f =
            g ≫ (completedProjectionNorm N).dagger.adjoint g)
        (hL : ∀ x, S.labels.obj x = (completedProjectionFunctor (daggerMonoidalOpened Kf passageUnitary) N).obj
          ((IdempotentCompletion.liftFunctor (mapOpened (centralImage (G.paletteGrades.evenCenter T'))
            (centralImage Jx) (paletteInclusion (stateDatum Pd Wd Kc hG char)) τx Ssym.fib)).obj x.obj)),
    ∀ (fl : InvertibleLabel (Karoubi (Opened (centralImage (G.paletteGrades.evenCenter T')) Ssym.fib)))
      {Tk : (GradeProjectors.toStructuralGrading (GradeProjectors.karoubi (GradeProjectors.opened
          (GradeProjectors.evenCenter G.paletteGrades T') Ssym.fib G.paletteGrades
          (GradeProjectors.evenCenter_neutral G.paletteGrades T')))).Balanced},
      (GradeProjectors.toStructuralGrading (GradeProjectors.karoubi (GradeProjectors.opened
          (GradeProjectors.evenCenter G.paletteGrades T') Ssym.fib G.paletteGrades
          (GradeProjectors.evenCenter_neutral G.paletteGrades T')))).NeutralFermion Tk
        (openedKaroubiUnit_scalarSimple (GradeProjectors.evenCenter G.paletteGrades T') Ssym.fib) fl →
      ∃ cf : CutFermion S squares, cf.obj = orbitCompletedCut S
          ((completedProjectionFunctor (daggerMonoidalOpened Kf passageUnitary) N).obj
            ((IdempotentCompletion.liftFunctor (mapOpened (centralImage (G.paletteGrades.evenCenter T'))
              (centralImage Jx) (paletteInclusion (stateDatum Pd Wd Kc hG char)) τx Ssym.fib)).obj fl.obj)) ∧ cf.Braided

without_info_trees
set_option maxHeartbeats 1700000 in
set_option linter.unusedVariables false in
/-- **The inputs at the cut at a braided fermion** (Lemmas 17.27 and 17.16): at the opening datum, the
record tags carry inputs at the cut at every braided fermion of the pointed cut category of the selected orbit whose
object is the image at the cut of a neutral fermion label. -/
def CutFermionInputsAt : Prop :=
  ∀ (Kc : @CodeOpeningData (liftAlph Lf (Pd).hdiag (Pd).frt) (liftTypedFamily Lf (Pd).hdiag (Pd).scale (Pd).frt)
        (liftFamilyInput Pd))
      (hG : ∀ A, PassesExtras (Φ := liftTypedFamily Lf (Pd).hdiag (Pd).scale (Pd).frt) (E := LineExtra Pd Wd)
        (t := lineExtraMat Pd Wd) ((centralImage Kc.J).obj A))
      (char : letI := (Kc.extensionOfPassing (LineExtra Pd Wd) (lineExtraMat Pd Wd) hG).openedMonoidal₂
        UnitCharacter (Kc.extensionOfPassing (LineExtra Pd Wd) (lineExtraMat Pd Wd) hG).openedDagger₂)
      (D₁ : LetterDuals (liftAlph Lf (Pd).hdiag (Pd).frt))
      (hK : (liftFamilyInput Pd).code = codePK (Pd).atoms)
      (hr : (liftFamilyInput Pd).reader = codeReader (Pd).atoms)
      (hcr : (liftTypedFamily Lf (Pd).hdiag (Pd).scale (Pd).frt).passage.c pair pair =
        crossing (liftAlph Lf (Pd).hdiag (Pd).frt) (codeCross (Pd).tri (codePK (Pd).atoms)) pair pair)
      (hLC : LineCodePasses Pd Wd)
      (G : Kc.OpenedGrades (stateDatum Pd Wd Kc hG char)) (hlabel : Function.Surjective G.label)
      (hZ : ZeroGradePasses (stateDatum Pd Wd Kc hG char) G)
      [RigidCategory (UnitPalette (stateDatum Pd Wd Kc hG char))]
      [IsIdempotentComplete (UnitPalette (stateDatum Pd Wd Kc hG char))]
      (fin : ∀ X Y : Kc.Component (stateDatum Pd Wd Kc hG char), FiniteDimensional ℂ (X ⟶ Y))
      {T' : G.paletteGrades.toStructuralGrading.Balanced}
      {monodromy : ∀ X Y : UnitPalette (stateDatum Pd Wd Kc hG char), (β_ X Y).hom ≫ (β_ Y X).hom =
        ∑ a, ∑ b, T'.phase a b • ((G.paletteGrades.projection a).app X ⊗ₘ (G.paletteGrades.projection b).app Y)}
      (Ssym : SymmetryInput G.paletteGrades T' monodromy) (hS : StructuralPointedPalette Ssym)
      (sq : ∀ X : UnitPalette (stateDatum Pd Wd Kc hG char), G.paletteGrades.Homogeneous X 1 →
        T'.twist.app X ≫ T'.twist.app X = 𝟙 X)
      (hfib : Ssym.fib.Faithful)
      (hInc : (inclusion (centralImage (G.paletteGrades.evenCenter T')) Ssym.fib).Faithful)
      (fibreAdjoint : ∀ {X Y : G.paletteGrades.Even T'} (f : X ⟶ Y),
          physicalMapRead Ssym.fib (Ssym.basis Y) (Ssym.basis X)
            ((G.paletteGrades.evenDagger T' paletteDagger).adjoint f) =
          (physicalMapRead Ssym.fib (Ssym.basis X) (Ssym.basis Y) f)ᴴ)
        (fibreTensor : ∀ X Y,
          (tensoratorMatrix Ssym.fib Ssym.basis X Y)ᴴ * tensoratorMatrix Ssym.fib Ssym.basis X Y = 1)
        (fibreUnit : ∀ v : Ssym.fib.obj (𝟙_ (G.paletteGrades.Even T')),
          (Functor.OplaxMonoidal.η Ssym.fib v : ℂ) =
            star ((Ssym.basis (𝟙_ _)).equivFun (Functor.LaxMonoidal.ε Ssym.fib (1 : ℂ))) ⬝ᵥ
              (Ssym.basis (𝟙_ _)).equivFun v)
        (Kf : DaggerFibre (paletteDagger.fullSubcategory (G.paletteGrades.evenProperty T'))
          (paletteDagger₂ (stateDatum Pd Wd Kc hG char)) (centralImage Jx) Ssym.fib)
        (passageUnitary : ∀ (X : G.paletteGrades.Even T') (Y : UnitPalette₂ (stateDatum Pd Wd Kc hG char)),
          (paletteDagger₂ (stateDatum Pd Wd Kc hG char)).adjoint (centralPassage Jx X Y).hom =
            (centralPassage Jx X Y).inv)
      (hpassage : ∀ (A : G.paletteGrades.Even T') (Y : UnitPalette₂ (stateDatum Pd Wd Kc hG char)),
        (centralPassage Jx A Y).hom ≫ (Y ◁ (τx).hom.app A) =
          ((τx).hom.app A ▷ Y) ≫ (hbIso G hZ A.obj (even_grade G T' A) Y).hom)
      (hτu : ∀ A, (paletteDagger₂ (stateDatum Pd Wd Kc hG char)).adjoint ((τx).hom.app A) = (τx).inv.app A)
      (hA : ∀ {X Y : G.paletteGrades.Even T'} (f : X ⟶ Y),
          (paletteDagger₂ (stateDatum Pd Wd Kc hG char)).adjoint ((centralImage Jx).map f) =
            (centralImage Jx).map ((paletteDagger.fullSubcategory (G.paletteGrades.evenProperty T')).adjoint f))
        (hU : (paletteDagger₂ (stateDatum Pd Wd Kc hG char)).adjoint (Functor.LaxMonoidal.ε (centralImage Jx)) =
          Functor.OplaxMonoidal.η (centralImage Jx))
        (hT : ∀ A B, (paletteDagger₂ (stateDatum Pd Wd Kc hG char)).adjoint
          (Functor.OplaxMonoidal.δ (centralImage Jx) A B) = Functor.LaxMonoidal.μ (centralImage Jx) A B)
      (hKf : @Eq (DaggerFibre (paletteDagger.fullSubcategory (G.paletteGrades.evenProperty T'))
          (paletteDagger₂ (stateDatum Pd Wd Kc hG char)) (centralImage Jx) Ssym.fib) Kf
        (daggerFibreOfUnitaryCoordinates (paletteDagger.fullSubcategory (G.paletteGrades.evenProperty T'))
          (paletteDagger₂ (stateDatum Pd Wd Kc hG char)) (centralImage Jx) Ssym.fib Ssym.basis
          fibreAdjoint fibreTensor fibreUnit hA hU hT))
      (N : CStarNorm (daggerMonoidalOpened Kf passageUnitary).toComplexDagger) [N.TensorContractive]
        (S : CompletedOrbitSelection (completedProjectionNorm N)
          (InvertibleLabel (Karoubi (Opened (centralImage (G.paletteGrades.evenCenter T')) Ssym.fib))))
        (squares : ∀ {X Y : (completedProjectionNorm N).Completed} (f : X ⟶ Y),
          ∃ g : X ⟶ X, f ≫ (completedProjectionNorm N).dagger.adjoint f =
            g ≫ (completedProjectionNorm N).dagger.adjoint g)
        (hL : ∀ x, S.labels.obj x = (completedProjectionFunctor (daggerMonoidalOpened Kf passageUnitary) N).obj
          ((IdempotentCompletion.liftFunctor (mapOpened (centralImage (G.paletteGrades.evenCenter T'))
            (centralImage Jx) (paletteInclusion (stateDatum Pd Wd Kc hG char)) τx Ssym.fib)).obj x.obj)),
    ∀ (fl : InvertibleLabel (Karoubi (Opened (centralImage (G.paletteGrades.evenCenter T')) Ssym.fib))),
      (GradeProjectors.toStructuralGrading (GradeProjectors.karoubi (GradeProjectors.opened
          (GradeProjectors.evenCenter G.paletteGrades T') Ssym.fib G.paletteGrades
          (GradeProjectors.evenCenter_neutral G.paletteGrades T')))).NeutralFermion
        (openedKaroubiBalancedOfMonodromySum (GradeProjectors.evenCenter G.paletteGrades T') Ssym.fib T'
          G.paletteGrades (GradeProjectors.evenCenter_neutral G.paletteGrades T')
          (GradeProjectors.evenCenter_neutral G.paletteGrades T') (GradeProjectors.evenCenter_even G.paletteGrades T')
          (G.paletteGrades.evenCenter_passage T') monodromy)
        (openedKaroubiUnit_scalarSimple (GradeProjectors.evenCenter G.paletteGrades T') Ssym.fib) fl →
    ∀ cf : CutFermion S squares, cf.obj = orbitCompletedCut S
          ((completedProjectionFunctor (daggerMonoidalOpened Kf passageUnitary) N).obj
            ((IdempotentCompletion.liftFunctor (mapOpened (centralImage (G.paletteGrades.evenCenter T'))
              (centralImage Jx) (paletteInclusion (stateDatum Pd Wd Kc hG char)) τx Ssym.fib)).obj fl.obj)) →
      cf.Braided →
      Nonempty (CutRecordInputs (PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
