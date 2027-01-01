module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionSharedAtGU
public import SymPlGH.Evaluation.Ordinary.Palette.StateOpeningExtras

/-!
# The opening data at the problem, with the shared data of the records at the fermionic cut

`CutFermionSharedGEx` and `CutFermionSharedGUEx`: the quantifiers of `CutFermionSharedG` and `CutFermionSharedGU`
over the opening data (an opening datum of the palette, its extras, a unit character, opened grades, symmetry inputs
with a faithful fibre that reads adjoints as conjugate transposes, a dagger fibre with unitary passages, a
tensor-contractive C⋆ norm and a selected orbit) read as the existence of these data, with all their hypotheses,
followed by the same conclusion at every neutral fermion label of the selected orbit. At a palette whose words have
trivial total probe charge the data exist (Theorem 17.5 and Lemma 17.16,
`stateOpening_elim_extras`), so a statement for all opening data gives one at some opening datum
(`CutFermionSharedG.exists_opening`, `CutFermionSharedGU.exists_opening`).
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
  LineCodePasses liftFamilyInput stateCutPoints gradeIdxMul gradeIdxOne)
open OrderedCoordinateMatrix Matrix SymPlGH.Algebra.SuperStar FinSuperStarAlgebra
open SymPlGH.CopyPartition (SpecialDaggerFrobeniusMatrix)
open PlanarCounting.Statement SymPlGH.GHStatement

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
open SymPlGH.Evaluation.Ordinary.TypedRecord (lineProbeCharge)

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
open scoped Notation.OCx

without_info_trees
open scoped Notation.SRx

without_info_trees
open scoped Notation.ιx

without_info_trees
open scoped Notation.sΓ

without_info_trees
open scoped Notation.SOx

without_info_trees
open scoped Notation.SRg

without_info_trees
open scoped Notation.ιg

without_info_trees
open scoped Notation.SOg

section Generic

without_info_trees
variable {q₁ : ℕ} {K₁ : Type} [Field K₁] {ι₁ : K₁ →+* ℂ} {M₁ : Matrix (Fin q₁) (Fin q₁) K₁}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι₁ (M₁ x y)} (Pg : SymPlGH.Evaluation.Ordinary.Palette.PaletteData L)
  {W : Type} (wg : W → List (SymPlGH.Evaluation.Ordinary.TypedRecord.LineLetter L.period))
  {Φ : TypedFamily (liftAlph L Pg.hdiag Pg.frt)} {Kin : Structural.CodeOpeningInput Φ.passage}

without_info_trees
set_option maxHeartbeats 1700000 in
with_shared_proofs_inline
set_option maxHeartbeats 1700000 in
set_option linter.unusedVariables false in
/-- **The opening data at a palette, with the shared data of the records**: there are opening data of the palette with all the hypotheses of `CutFermionSharedG`, at which its conclusion holds. -/
def CutFermionSharedGEx (Concl : FermionCutSharedSig Pg wg) : Prop :=
  ∃ (Kc : @CodeOpeningData (liftAlph L Pg.hdiag Pg.frt) Φ
        Kin)
      (hG : ∀ A, PassesExtras (Φ := Φ) (E := LineExtra Pg wg)
        (t := lineExtraMat Pg wg) ((centralImage Kc.J).obj A))
      (char : letI := (Kc.extensionOfPassing (LineExtra Pg wg) (lineExtraMat Pg wg) hG).openedMonoidal₂
        UnitCharacter (Kc.extensionOfPassing (LineExtra Pg wg) (lineExtraMat Pg wg) hG).openedDagger₂)
      (D₁ : LetterDuals (liftAlph L Pg.hdiag Pg.frt))
      (hK : Kin.code = codePK Pg.atoms)
      (hr : Kin.reader = codeReader Pg.atoms)
      (hcr : Φ.passage.c pair pair =
        crossing (liftAlph L Pg.hdiag Pg.frt) (codeCross Pg.tri (codePK Pg.atoms)) pair pair)
      (hLC : LineCodePasses Pg wg)
      (G : Kc.OpenedGrades (stateDatum Pg wg Kc hG char)) (hlabel : Function.Surjective G.label)
      (hZ : ZeroGradePasses (stateDatum Pg wg Kc hG char) G)
      (_ : RigidCategory (UnitPalette (stateDatum Pg wg Kc hG char)))
      (_ : IsIdempotentComplete (UnitPalette (stateDatum Pg wg Kc hG char)))
      (fin : ∀ X Y : Kc.Component (stateDatum Pg wg Kc hG char), FiniteDimensional ℂ (X ⟶ Y))
      (T' : G.paletteGrades.toStructuralGrading.Balanced)
      (monodromy : ∀ X Y : UnitPalette (stateDatum Pg wg Kc hG char), (β_ X Y).hom ≫ (β_ Y X).hom =
        ∑ a, ∑ b, T'.phase a b • ((G.paletteGrades.projection a).app X ⊗ₘ (G.paletteGrades.projection b).app Y))
      (Ssym : SymmetryInput G.paletteGrades T' monodromy) (hS : StructuralPointedPalette Ssym)
      (sq : ∀ X : UnitPalette (stateDatum Pg wg Kc hG char), G.paletteGrades.Homogeneous X 1 →
        T'.twist.app X ≫ T'.twist.app X = 𝟙 X)
      (hfib : Ssym.fib.Faithful)
      (hInc : (CompactOpening.inclusion (centralImage (G.paletteGrades.evenCenter T')) Ssym.fib).Faithful)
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
          (paletteDagger₂ (stateDatum Pg wg Kc hG char)) (centralImage Jx) Ssym.fib)
        (passageUnitary : ∀ (X : G.paletteGrades.Even T') (Y : UnitPalette₂ (stateDatum Pg wg Kc hG char)),
          (paletteDagger₂ (stateDatum Pg wg Kc hG char)).adjoint (centralPassage Jx X Y).hom =
            (centralPassage Jx X Y).inv)
      (hpassage : ∀ (A : G.paletteGrades.Even T') (Y : UnitPalette₂ (stateDatum Pg wg Kc hG char)),
        (centralPassage Jx A Y).hom ≫ (Y ◁ (τx).hom.app A) =
          ((τx).hom.app A ▷ Y) ≫ (hbIso G hZ A.obj (even_grade G T' A) Y).hom)
      (hτu : ∀ A, (paletteDagger₂ (stateDatum Pg wg Kc hG char)).adjoint ((τx).hom.app A) = (τx).inv.app A)
      (hA : ∀ {X Y : G.paletteGrades.Even T'} (f : X ⟶ Y),
          (paletteDagger₂ (stateDatum Pg wg Kc hG char)).adjoint ((centralImage Jx).map f) =
            (centralImage Jx).map ((paletteDagger.fullSubcategory (G.paletteGrades.evenProperty T')).adjoint f))
        (hU : (paletteDagger₂ (stateDatum Pg wg Kc hG char)).adjoint (Functor.LaxMonoidal.ε (centralImage Jx)) =
          Functor.OplaxMonoidal.η (centralImage Jx))
        (hT : ∀ A B, (paletteDagger₂ (stateDatum Pg wg Kc hG char)).adjoint
          (Functor.OplaxMonoidal.δ (centralImage Jx) A B) = Functor.LaxMonoidal.μ (centralImage Jx) A B)
      (hKf : @Eq (DaggerFibre (paletteDagger.fullSubcategory (G.paletteGrades.evenProperty T'))
          (paletteDagger₂ (stateDatum Pg wg Kc hG char)) (centralImage Jx) Ssym.fib) Kf
        (daggerFibreOfUnitaryCoordinates (paletteDagger.fullSubcategory (G.paletteGrades.evenProperty T'))
          (paletteDagger₂ (stateDatum Pg wg Kc hG char)) (centralImage Jx) Ssym.fib Ssym.basis
          fibreAdjoint fibreTensor fibreUnit hA hU hT))
      (N : CStarNorm (daggerMonoidalOpened Kf passageUnitary).toComplexDagger) (_ : N.TensorContractive)
        (S : CompletedOrbitSelection (completedProjectionNorm N)
          (InvertibleLabel (Karoubi (Opened (centralImage (G.paletteGrades.evenCenter T')) Ssym.fib))))
        (squares : ∀ {X Y : (completedProjectionNorm N).Completed} (f : X ⟶ Y),
          ∃ g : X ⟶ X, f ≫ (completedProjectionNorm N).dagger.adjoint f =
            g ≫ (completedProjectionNorm N).dagger.adjoint g)
        (hL : ∀ x, S.labels.obj x = (completedProjectionFunctor (daggerMonoidalOpened Kf passageUnitary) N).obj
          ((IdempotentCompletion.liftFunctor (mapOpened (centralImage (G.paletteGrades.evenCenter T'))
            (centralImage Jx) (paletteInclusion (stateDatum Pg wg Kc hG char)) τx Ssym.fib)).obj x.obj)),
    ∀ (fl : InvertibleLabel (Karoubi (Opened (centralImage (G.paletteGrades.evenCenter T')) Ssym.fib))),
      (GradeProjectors.toStructuralGrading (GradeProjectors.karoubi (GradeProjectors.opened
          (GradeProjectors.evenCenter G.paletteGrades T') Ssym.fib G.paletteGrades
          (GradeProjectors.evenCenter_neutral G.paletteGrades T')))).NeutralFermion
        (openedKaroubiBalancedOfMonodromySum (GradeProjectors.evenCenter G.paletteGrades T') Ssym.fib T'
          G.paletteGrades (GradeProjectors.evenCenter_neutral G.paletteGrades T')
          (GradeProjectors.evenCenter_neutral G.paletteGrades T') (GradeProjectors.evenCenter_even G.paletteGrades T')
          (G.paletteGrades.evenCenter_passage T') monodromy)
        (openedKaroubiUnit_scalarSimple (GradeProjectors.evenCenter G.paletteGrades T') Ssym.fib) fl →
    FermionCutSharedCut Pg wg Kf passageUnitary N S (statePaletteReading Pg wg Kc hG char D₁)
      (statePaletteReading_unitDetects Pg wg Kc hG char D₁) Concl squares
      (orbitCut_finiteHomsAtFibre Kf passageUnitary N S squares)
      ((completedProjectionFunctor (daggerMonoidalOpened Kf passageUnitary) N).obj
        ((IdempotentCompletion.liftFunctor (mapOpened (centralImage (G.paletteGrades.evenCenter T'))
          (centralImage Jx) (paletteInclusion (stateDatum Pg wg Kc hG char)) τx Ssym.fib)).obj fl.obj))
      (hD := neZero_card_of_elem _ (G.label 1)) (statePalettePoints Pg wg Kc hG char D₁ hK)
      (Palette.stateNeutralSector Pg wg Kc hG char D₁ G (G.projection_adjoint 1)) (sΓ)
      (((Real.sqrt G.d : ℝ) : ℂ)) (gradeIdxMul (tagGrade_bijective Pg wg Kc hG char G hlabel))
      (gradeIdxOne (tagGrade_bijective Pg wg Kc hG char G hlabel))
      ((((Real.sqrt G.d : ℝ) : ℂ)) * (Fintype.card G.Γ : ℂ))⁻¹

without_info_trees
set_option maxHeartbeats 1700000 in
with_shared_proofs_inline
set_option maxHeartbeats 1700000 in
set_option linter.unusedVariables false in
/-- **The opening data at a palette, with the shared data of the records at all graded blocks**: there are opening data of the palette with all the hypotheses of `CutFermionSharedGU`, at which its conclusion holds. -/
def CutFermionSharedGUEx (Concl : FermionCutSharedSig Pg wg) : Prop :=
  ∃ (Kc : @CodeOpeningData (liftAlph L Pg.hdiag Pg.frt) Φ
        Kin)
      (hG : ∀ A, PassesExtras (Φ := Φ) (E := LineExtra Pg wg)
        (t := lineExtraMat Pg wg) ((centralImage Kc.J).obj A))
      (char : letI := (Kc.extensionOfPassing (LineExtra Pg wg) (lineExtraMat Pg wg) hG).openedMonoidal₂
        UnitCharacter (Kc.extensionOfPassing (LineExtra Pg wg) (lineExtraMat Pg wg) hG).openedDagger₂)
      (D₁ : LetterDuals (liftAlph L Pg.hdiag Pg.frt))
      (hK : Kin.code = codePK Pg.atoms)
      (hr : Kin.reader = codeReader Pg.atoms)
      (hcr : Φ.passage.c pair pair =
        crossing (liftAlph L Pg.hdiag Pg.frt) (codeCross Pg.tri (codePK Pg.atoms)) pair pair)
      (hLC : LineCodePasses Pg wg)
      (G : Kc.OpenedGrades (stateDatum Pg wg Kc hG char)) (hlabel : Function.Surjective G.label)
      (hZ : ZeroGradePasses (stateDatum Pg wg Kc hG char) G)
      (_ : RigidCategory (UnitPalette (stateDatum Pg wg Kc hG char)))
      (_ : IsIdempotentComplete (UnitPalette (stateDatum Pg wg Kc hG char)))
      (fin : ∀ X Y : Kc.Component (stateDatum Pg wg Kc hG char), FiniteDimensional ℂ (X ⟶ Y))
      (T' : G.paletteGrades.toStructuralGrading.Balanced)
      (monodromy : ∀ X Y : UnitPalette (stateDatum Pg wg Kc hG char), (β_ X Y).hom ≫ (β_ Y X).hom =
        ∑ a, ∑ b, T'.phase a b • ((G.paletteGrades.projection a).app X ⊗ₘ (G.paletteGrades.projection b).app Y))
      (Ssym : SymmetryInput G.paletteGrades T' monodromy) (hS : StructuralPointedPalette Ssym)
      (sq : ∀ X : UnitPalette (stateDatum Pg wg Kc hG char), G.paletteGrades.Homogeneous X 1 →
        T'.twist.app X ≫ T'.twist.app X = 𝟙 X)
      (hfib : Ssym.fib.Faithful)
      (hInc : (CompactOpening.inclusion (centralImage (G.paletteGrades.evenCenter T')) Ssym.fib).Faithful)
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
          (paletteDagger₂ (stateDatum Pg wg Kc hG char)) (centralImage Jx) Ssym.fib)
        (passageUnitary : ∀ (X : G.paletteGrades.Even T') (Y : UnitPalette₂ (stateDatum Pg wg Kc hG char)),
          (paletteDagger₂ (stateDatum Pg wg Kc hG char)).adjoint (centralPassage Jx X Y).hom =
            (centralPassage Jx X Y).inv)
      (hpassage : ∀ (A : G.paletteGrades.Even T') (Y : UnitPalette₂ (stateDatum Pg wg Kc hG char)),
        (centralPassage Jx A Y).hom ≫ (Y ◁ (τx).hom.app A) =
          ((τx).hom.app A ▷ Y) ≫ (hbIso G hZ A.obj (even_grade G T' A) Y).hom)
      (hτu : ∀ A, (paletteDagger₂ (stateDatum Pg wg Kc hG char)).adjoint ((τx).hom.app A) = (τx).inv.app A)
      (hA : ∀ {X Y : G.paletteGrades.Even T'} (f : X ⟶ Y),
          (paletteDagger₂ (stateDatum Pg wg Kc hG char)).adjoint ((centralImage Jx).map f) =
            (centralImage Jx).map ((paletteDagger.fullSubcategory (G.paletteGrades.evenProperty T')).adjoint f))
        (hU : (paletteDagger₂ (stateDatum Pg wg Kc hG char)).adjoint (Functor.LaxMonoidal.ε (centralImage Jx)) =
          Functor.OplaxMonoidal.η (centralImage Jx))
        (hT : ∀ A B, (paletteDagger₂ (stateDatum Pg wg Kc hG char)).adjoint
          (Functor.OplaxMonoidal.δ (centralImage Jx) A B) = Functor.LaxMonoidal.μ (centralImage Jx) A B)
      (hKf : @Eq (DaggerFibre (paletteDagger.fullSubcategory (G.paletteGrades.evenProperty T'))
          (paletteDagger₂ (stateDatum Pg wg Kc hG char)) (centralImage Jx) Ssym.fib) Kf
        (daggerFibreOfUnitaryCoordinates (paletteDagger.fullSubcategory (G.paletteGrades.evenProperty T'))
          (paletteDagger₂ (stateDatum Pg wg Kc hG char)) (centralImage Jx) Ssym.fib Ssym.basis
          fibreAdjoint fibreTensor fibreUnit hA hU hT))
      (N : CStarNorm (daggerMonoidalOpened Kf passageUnitary).toComplexDagger) (_ : N.TensorContractive)
        (S : CompletedOrbitSelection (completedProjectionNorm N)
          (InvertibleLabel (Karoubi (Opened (centralImage (G.paletteGrades.evenCenter T')) Ssym.fib))))
        (squares : ∀ {X Y : (completedProjectionNorm N).Completed} (f : X ⟶ Y),
          ∃ g : X ⟶ X, f ≫ (completedProjectionNorm N).dagger.adjoint f =
            g ≫ (completedProjectionNorm N).dagger.adjoint g)
        (hL : ∀ x, S.labels.obj x = (completedProjectionFunctor (daggerMonoidalOpened Kf passageUnitary) N).obj
          ((IdempotentCompletion.liftFunctor (mapOpened (centralImage (G.paletteGrades.evenCenter T'))
            (centralImage Jx) (paletteInclusion (stateDatum Pg wg Kc hG char)) τx Ssym.fib)).obj x.obj)),
    ∀ (fl : InvertibleLabel (Karoubi (Opened (centralImage (G.paletteGrades.evenCenter T')) Ssym.fib))),
      (GradeProjectors.toStructuralGrading (GradeProjectors.karoubi (GradeProjectors.opened
          (GradeProjectors.evenCenter G.paletteGrades T') Ssym.fib G.paletteGrades
          (GradeProjectors.evenCenter_neutral G.paletteGrades T')))).NeutralFermion
        (openedKaroubiBalancedOfMonodromySum (GradeProjectors.evenCenter G.paletteGrades T') Ssym.fib T'
          G.paletteGrades (GradeProjectors.evenCenter_neutral G.paletteGrades T')
          (GradeProjectors.evenCenter_neutral G.paletteGrades T') (GradeProjectors.evenCenter_even G.paletteGrades T')
          (G.paletteGrades.evenCenter_passage T') monodromy)
        (openedKaroubiUnit_scalarSimple (GradeProjectors.evenCenter G.paletteGrades T') Ssym.fib) fl →
    FermionCutSharedCutU Pg wg Kf passageUnitary N S (statePaletteReading Pg wg Kc hG char D₁)
      (statePaletteReading_unitDetects Pg wg Kc hG char D₁) Concl squares
      (orbitCut_finiteHomsAtFibre Kf passageUnitary N S squares)
      ((completedProjectionFunctor (daggerMonoidalOpened Kf passageUnitary) N).obj
        ((IdempotentCompletion.liftFunctor (mapOpened (centralImage (G.paletteGrades.evenCenter T'))
          (centralImage Jx) (paletteInclusion (stateDatum Pg wg Kc hG char)) τx Ssym.fib)).obj fl.obj))
      (hD := neZero_card_of_elem _ (G.label 1)) (statePalettePoints Pg wg Kc hG char D₁ hK)
      (Palette.stateNeutralSector Pg wg Kc hG char D₁ G (G.projection_adjoint 1)) (sΓ)
      (((Real.sqrt G.d : ℝ) : ℂ)) (gradeIdxMul (tagGrade_bijective Pg wg Kc hG char G hlabel))
      (gradeIdxOne (tagGrade_bijective Pg wg Kc hG char G hlabel))
      ((((Real.sqrt G.d : ℝ) : ℂ)) * (Fintype.card G.Γ : ℂ))⁻¹

without_info_trees
set_option maxHeartbeats 4000000 in
/-- **The opening data exist, with the shared data of the records at them**: at a palette whose words have trivial
total probe charge, a statement of the shared data of the records at every opening datum (`CutFermionSharedG`) gives
opening data with all their hypotheses at which it holds. -/
theorem CutFermionSharedG.exists_opening (Concl : FermionCutSharedSig Pg wg)
    (hneutral : ∀ w, ((wg w).map (lineProbeCharge L Pg.hdiag Pg.scale Pg.frt Pg.odd₀ Pg.lt₀ Pg.live₀)).prod = 1)
    (h : CutFermionSharedG (Φ := liftTypedFamily L Pg.hdiag Pg.scale Pg.frt) (Kin := liftFamilyInput Pg) Pg wg Concl) :
    CutFermionSharedGEx (Φ := liftTypedFamily L Pg.hdiag Pg.scale Pg.frt) (Kin := liftFamilyInput Pg) Pg wg Concl := by
  refine SymPlGH.Evaluation.Ordinary.Palette.stateOpening_elim_extras (P := Pg) (words := wg) (hneutral := hneutral) ?_
  intro Kc hG char D₁ hK hr hcr hLC G hlabel hZ iR iI fin T' monodromy Ssym hS sq hfib hInc fibreAdjoint
    fibreTensor fibreUnit Kf passageUnitary hpassage hτu hA hU hT hKf N iN S squares hL
  exact ⟨Kc, hG, char, D₁, hK, hr, hcr, hLC, G, hlabel, hZ, iR, iI, fin, T', monodromy, Ssym, hS, sq, hfib, hInc,
    fibreAdjoint, fibreTensor, fibreUnit, Kf, passageUnitary, hpassage, hτu, hA, hU, hT, hKf, N, iN, S, squares, hL,
    h Kc hG char D₁ hK hr hcr hLC G hlabel hZ fin Ssym hS sq hfib hInc fibreAdjoint fibreTensor fibreUnit Kf
      passageUnitary hpassage hτu hA hU hT hKf N S squares hL⟩

without_info_trees
set_option maxHeartbeats 4000000 in
/-- **The opening data exist, with the shared data of the records at them, at all graded blocks**: the statement of
`CutFermionSharedG.exists_opening` for `CutFermionSharedGU`. -/
theorem CutFermionSharedGU.exists_opening (Concl : FermionCutSharedSig Pg wg)
    (hneutral : ∀ w, ((wg w).map (lineProbeCharge L Pg.hdiag Pg.scale Pg.frt Pg.odd₀ Pg.lt₀ Pg.live₀)).prod = 1)
    (h : CutFermionSharedGU (Φ := liftTypedFamily L Pg.hdiag Pg.scale Pg.frt) (Kin := liftFamilyInput Pg) Pg wg Concl) :
    CutFermionSharedGUEx (Φ := liftTypedFamily L Pg.hdiag Pg.scale Pg.frt) (Kin := liftFamilyInput Pg) Pg wg Concl := by
  refine SymPlGH.Evaluation.Ordinary.Palette.stateOpening_elim_extras (P := Pg) (words := wg) (hneutral := hneutral) ?_
  intro Kc hG char D₁ hK hr hcr hLC G hlabel hZ iR iI fin T' monodromy Ssym hS sq hfib hInc fibreAdjoint
    fibreTensor fibreUnit Kf passageUnitary hpassage hτu hA hU hT hKf N iN S squares hL
  exact ⟨Kc, hG, char, D₁, hK, hr, hcr, hLC, G, hlabel, hZ, iR, iI, fin, T', monodromy, Ssym, hS, sq, hfib, hInc,
    fibreAdjoint, fibreTensor, fibreUnit, Kf, passageUnitary, hpassage, hτu, hA, hU, hT, hKf, N, iN, S, squares, hL,
    h Kc hG char D₁ hK hr hcr hLC G hlabel hZ fin Ssym hS sq hfib hInc fibreAdjoint fibreTensor fibreUnit Kf
      passageUnitary hpassage hτu hA hU hT hKf N S squares hL⟩

end Generic

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
