module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutRecordsAtOpening
public import SymPlGH.Evaluation.Ordinary.Record.PhysOpeningDatum
public import SymPlGH.Evaluation.Ordinary.Palette.StateOpeningExtras
public import SymPlGH.Evaluation.Ordinary.Palette.StateNeutralPass
public import SymPlGH.Evaluation.Ordinary.Palette.StateNeutralCutCupStandard
public import SymPlGH.Evaluation.Symmetric.PlainNeutralTwist
public import SymPlGH.Evaluation.Symmetric.OpenedGradesAdjoint
public import SymPlGH.Evaluation.Symmetric.ExtrasCentralFunctor
public import SymPlGH.Util.NoteApp

/-!
# The record tags with the inputs at the cut at every presentation

At every presentation the opening datum of the palette with field lines on states at the central functor
with the extras (`stateOpening_elim_extras`) is plain or not. In the plain case the neutral part is even
(`twist_eq_id_of_plain`), its cup coordinates are unitary (`stateNeutralCut_cupCoord_unitary_std`), its points pass the
crossings literally (`stateNeutralCut_pointsPass`) and the read cup of the strand is standard over the roster
(`stateCut_cupA_standard`), so the inputs at the cut by their producers exist (`stateNeutralCut_cutRecordAt`) and give
the record tags with the inputs at the cut (`CutRecordAt.nonempty_inputs`). The case that is not plain is the
fermionic palette at the cut. Its data at the opening datum are `CutBranchesAt`.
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

variable {q : ℕ} {P : Presentation q}
  (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
  (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
  (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table))
  {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0) [NeZero Lf.period]

set_option maxHeartbeats 1700000 in
set_option linter.unusedVariables false in
/-- **The case that is not plain at the opening datum of a presentation**: for
the data of the opening datum of the palette with field lines on states at the central functor with the extras
(`stateOpening_elim_extras`), when the grade of labels of the completed second opening has a nontrivial kernel the
record tags carry inputs at the cut (the fermionic palette at the cut). -/
def CutBranchesAt : Prop :=
  ∀ (Kc : @CodeOpeningData (liftAlph Lf (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀).hdiag (physPaletteData Lf
    hdiag scale frt hr₀ hrh₀ hW₀).frt) (liftTypedFamily Lf (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀).hdiag
      (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀).scale (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀).frt)
        (liftFamilyInput (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)))
      (hG : ∀ A, PassesExtras (Φ := liftTypedFamily Lf (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀).hdiag
        (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀).scale (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀).frt)
          (E := LineExtra (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀))
        (t := lineExtraMat (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀
          hW₀)) ((centralImage Kc.J).obj A))
      (char : letI := (Kc.extensionOfPassing (LineExtra (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf
        hdiag scale frt hr₀ hrh₀ hW₀)) (lineExtraMat (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf
          hdiag scale frt hr₀ hrh₀ hW₀)) hG).openedMonoidal₂
        UnitCharacter (Kc.extensionOfPassing (LineExtra (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf
          hdiag scale frt hr₀ hrh₀ hW₀)) (lineExtraMat (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf
            hdiag scale frt hr₀ hrh₀ hW₀)) hG).openedDagger₂)
      (D₁ : LetterDuals (liftAlph Lf (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀).hdiag (physPaletteData Lf hdiag
        scale frt hr₀ hrh₀ hW₀).frt))
      (hK : (liftFamilyInput (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)).code = codePK (physPaletteData Lf hdiag
        scale frt hr₀ hrh₀ hW₀).atoms)
      (hr : (liftFamilyInput (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)).reader = codeReader (physPaletteData Lf
        hdiag scale frt hr₀ hrh₀ hW₀).atoms)
      (hcr : (liftTypedFamily Lf (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀).hdiag (physPaletteData Lf hdiag
        scale frt hr₀ hrh₀ hW₀).scale (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀).frt).passage.c pair pair =
        crossing (liftAlph Lf (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀).hdiag (physPaletteData Lf hdiag scale
          frt hr₀ hrh₀ hW₀).frt) (codeCross (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀).tri (codePK
            (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀).atoms)) pair pair)
      (hLC : LineCodePasses (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀
        hW₀))
      (G : Kc.OpenedGrades (stateDatum (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt
        hr₀ hrh₀ hW₀) Kc hG char)) (hlabel : Function.Surjective G.label)
      (hZ : ZeroGradePasses (stateDatum (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt
        hr₀ hrh₀ hW₀) Kc hG char) G)
      [RigidCategory (UnitPalette (stateDatum (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag
        scale frt hr₀ hrh₀ hW₀) Kc hG char))]
      [IsIdempotentComplete (UnitPalette (stateDatum (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf
        hdiag scale frt hr₀ hrh₀ hW₀) Kc hG char))]
      (fin : ∀ X Y : Kc.Component (stateDatum (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag
        scale frt hr₀ hrh₀ hW₀) Kc hG char), FiniteDimensional ℂ (X ⟶ Y))
      {T' : G.paletteGrades.toStructuralGrading.Balanced}
      {monodromy : ∀ X Y : UnitPalette (stateDatum (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf
        hdiag scale frt hr₀ hrh₀ hW₀) Kc hG char), (β_ X Y).hom ≫ (β_ Y X).hom =
        ∑ a, ∑ b, T'.phase a b • ((G.paletteGrades.projection a).app X ⊗ₘ (G.paletteGrades.projection b).app Y)}
      (Ssym : SymmetryInput G.paletteGrades T' monodromy) (hS : StructuralPointedPalette Ssym)
      (sq : ∀ X : UnitPalette (stateDatum (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale
        frt hr₀ hrh₀ hW₀) Kc hG char), G.paletteGrades.Homogeneous X 1 →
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
            star ((Ssym.basis (𝟙_ (G.paletteGrades.Even T'))).equivFun (Functor.LaxMonoidal.ε Ssym.fib (1 : ℂ))) ⬝ᵥ
              (Ssym.basis (𝟙_ (G.paletteGrades.Even T'))).equivFun v)
        (Kf : DaggerFibre (paletteDagger.fullSubcategory (G.paletteGrades.evenProperty T'))
          (paletteDagger₂ (stateDatum (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt
            hr₀ hrh₀ hW₀) Kc hG char)) (centralImage (extrasJ G T' hZ)) Ssym.fib)
        (passageUnitary : ∀ (X : G.paletteGrades.Even T') (Y : UnitPalette₂ (stateDatum (physPaletteData Lf hdiag scale
          frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀) Kc hG char)),
          (paletteDagger₂ (stateDatum (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt
            hr₀ hrh₀ hW₀) Kc hG char)).adjoint (centralPassage (extrasJ G T' hZ) X Y).hom =
            (centralPassage (extrasJ G T' hZ) X Y).inv)
      (hpassage : ∀ (A : G.paletteGrades.Even T') (Y : UnitPalette₂ (stateDatum (physPaletteData Lf hdiag scale frt hr₀
        hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀) Kc hG char)),
        (centralPassage (extrasJ G T' hZ) A Y).hom ≫ (Y ◁ (extrasτ G T' hZ).hom.app A) =
          ((extrasτ G T' hZ).hom.app A ▷ Y) ≫ (hbIso G hZ A.obj (even_grade G T' A) Y).hom)
      (hτu : ∀ A, (paletteDagger₂ (stateDatum (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag
        scale frt hr₀ hrh₀ hW₀) Kc hG char)).adjoint ((extrasτ G T' hZ).hom.app A) =
        (extrasτ G T' hZ).inv.app A)
      (hA : ∀ {X Y : G.paletteGrades.Even T'} (f : X ⟶ Y),
          (paletteDagger₂ (stateDatum (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt
            hr₀ hrh₀ hW₀) Kc hG char)).adjoint ((centralImage (extrasJ G T' hZ)).map f) =
            (centralImage (extrasJ G T' hZ)).map
              ((paletteDagger.fullSubcategory (G.paletteGrades.evenProperty T')).adjoint f))
        (hU : (paletteDagger₂ (stateDatum (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale
          frt hr₀ hrh₀ hW₀) Kc hG char)).adjoint
            (Functor.LaxMonoidal.ε (centralImage (extrasJ G T' hZ))) =
          Functor.OplaxMonoidal.η (centralImage (extrasJ G T' hZ)))
        (hT : ∀ A B, (paletteDagger₂ (stateDatum (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag
          scale frt hr₀ hrh₀ hW₀) Kc hG char)).adjoint
          (Functor.OplaxMonoidal.δ (centralImage (extrasJ G T' hZ)) A B) =
            Functor.LaxMonoidal.μ (centralImage (extrasJ G T' hZ)) A B)
      (hKf : @Eq (DaggerFibre (paletteDagger.fullSubcategory (G.paletteGrades.evenProperty T'))
          (paletteDagger₂ (stateDatum (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt
            hr₀ hrh₀ hW₀) Kc hG char)) (centralImage (extrasJ G T' hZ)) Ssym.fib) Kf
        (daggerFibreOfUnitaryCoordinates (paletteDagger.fullSubcategory (G.paletteGrades.evenProperty T'))
          (paletteDagger₂ (stateDatum (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt
            hr₀ hrh₀ hW₀) Kc hG char)) (centralImage (extrasJ G T' hZ)) Ssym.fib Ssym.basis
          fibreAdjoint fibreTensor fibreUnit hA hU hT))
      (N : CStarNorm (daggerMonoidalOpened Kf passageUnitary).toComplexDagger) [N.TensorContractive]
        (S : CompletedOrbitSelection (completedProjectionNorm N)
          (InvertibleLabel (Karoubi (Opened (centralImage (G.paletteGrades.evenCenter T')) Ssym.fib))))
        (squares : ∀ {X Y : (completedProjectionNorm N).Completed} (f : X ⟶ Y),
          ∃ g : X ⟶ X, f ≫ (completedProjectionNorm N).dagger.adjoint f =
            g ≫ (completedProjectionNorm N).dagger.adjoint g)
        (hL : ∀ x, S.labels.obj x = (completedProjectionFunctor (daggerMonoidalOpened Kf passageUnitary) N).obj
          ((IdempotentCompletion.liftFunctor (mapOpened (centralImage (G.paletteGrades.evenCenter T'))
            (centralImage (extrasJ G T' hZ)) (paletteInclusion (stateDatum (physPaletteData Lf hdiag scale frt hr₀ hrh₀
              hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀) Kc hG char)) (extrasτ G T' hZ)
              Ssym.fib)).obj x.obj)),
    ((¬ ∀ a : InvertibleLabel (Karoubi (Opened (centralImage (G.paletteGrades.evenCenter T')) Ssym.fib)),
        (GradeProjectors.toStructuralGrading (GradeProjectors.karoubi (GradeProjectors.opened
          (GradeProjectors.evenCenter G.paletteGrades T') Ssym.fib G.paletteGrades
          (GradeProjectors.evenCenter_neutral G.paletteGrades T')))).labelGrade
            (openedKaroubiUnit_scalarSimple (GradeProjectors.evenCenter G.paletteGrades T') Ssym.fib) a = 1 → a = 1) →
      ∃ T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀, Nonempty (CutRecordInputs T))

set_option linter.tacticAnalysis.introMerge false in
set_option maxHeartbeats 1700000 in
attribute [local irreducible] paletteInclusion in
/-- **The record tags with the inputs at the cut at every presentation** (Lemma 17.27; the premise of
`RecordsFromCut`): at every presentation the opening datum of the palette with field lines on states at the central
functor with the extras is plain or not (`stateOpening_elim_extras`). In the plain case the neutral part is even
(`twist_eq_id_of_plain`), the cup coordinates of its points are unitary (`stateNeutralCut_cupCoord_unitary_std`), they
pass the crossings literally (`stateNeutralCut_pointsPass`), the read cup of the strand is standard over the roster
(`stateCut_cupA_standard`), so the inputs at the cut by their producers exist (`stateNeutralCut_cutRecordAt`) and the
record tags carry inputs at the cut with algebraic tables (`CutRecordAt.nonempty_inputs`, `cut_transfer`); the other
case is given at the opening datum (`CutBranchesAt`). -/
theorem cutInputs_of_branches
    (h : ∀ {q : ℕ} (P : Presentation q)
      (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
      (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
      (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table))
      {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0) [NeZero Lf.period],
      2 ≤ Lf.order → CutBranchesAt Lf hdiag scale frt hr₀ hrh₀ hW₀) :
    ∀ {q : ℕ} (P : Presentation q)
      (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
      (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
      (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table))
      {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0) [NeZero Lf.period],
      2 ≤ Lf.order →
      ∃ T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀, Nonempty (CutRecordInputs T) := by
  intro q P Lf hdiag scale frt r₀ hr₀ hrh₀ hW₀ _ hord
  have hB := h P Lf hdiag scale frt hr₀ hrh₀ hW₀ hord
  have hn := @physWords_neutral _ _ Lf hdiag scale frt _ hr₀ hrh₀ hW₀
  have E := Palette.stateOpening_elim_extras (p := ∃ T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀,
    Nonempty (CutRecordInputs T)) (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀) hn
  refine E ?_
  intro Kc hG char D₁ hK hr hcr hLC G hlabel hZ iR iI fin T' monodromy Ssym hS sq hfib hInc fibreAdjoint fibreTensor
    fibreUnit Kf passageUnitary hpassage hτu hA hU hT hKf N iN S squares
  intro hL
  note_app hnp := (hB) Kc hG char D₁ hK hr hcr hLC G hlabel hZ iR iI fin T' monodromy Ssym hS sq hfib hInc fibreAdjoint
    fibreTensor fibreUnit Kf passageUnitary hpassage hτu hA hU hT hKf N iN S squares hL
  by_cases plain : ∀ a : InvertibleLabel (Karoubi (Opened (centralImage (G.paletteGrades.evenCenter T')) Ssym.fib)),
      (GradeProjectors.toStructuralGrading (GradeProjectors.karoubi (GradeProjectors.opened
        (GradeProjectors.evenCenter G.paletteGrades T') Ssym.fib G.paletteGrades
        (GradeProjectors.evenCenter_neutral G.paletteGrades T')))).labelGrade
          (openedKaroubiUnit_scalarSimple (GradeProjectors.evenCenter G.paletteGrades T') Ssym.fib) a = 1 → a = 1
  swap
  · exact hnp plain
  subst hKf
  have hsa := G.projection_adjoint 1
  have hhom := Palette.stateNeutralObj_homogeneous (P := (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)) (words :=
    (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)) (Kc := Kc) (hG := hG) (char := char)
    (G := G) hsa
  have htw := twist_eq_id_of_plain Ssym hS plain hInc hhom (sq _ hhom)
  have hb := CoordinateAlgebra.cap_dualConjugationOfUnitaryFibre Ssym.basis fibreTensor
    _ fibreAdjoint fibreUnit (stateNeutralEven hsa htw)
  have hpassF : Fact (PreservesSectorPassage (K := paletteInclusion (stateDatum (physPaletteData Lf hdiag scale frt hr₀
    hrh₀
    hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀) Kc hG char))
      (J := G.paletteGrades.evenCenter T') (J' := (extrasJ G T' hZ)) (extrasτ G T' hZ)) := ⟨extras_passage G T' hZ⟩
  have : Ssym.fib.Faithful := hfib
  have hpair : (liftTypedFamily Lf (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀).hdiag (physPaletteData Lf hdiag
    scale frt hr₀ hrh₀ hW₀).scale (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀).frt).duals.pair () = Equiv.refl _
      := rfl
  have letter := liftTypedFamily_letterCurlUnitary Lf (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀).hdiag
    (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀).scale (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀).frt
  let KF := daggerFibreOfUnitaryCoordinates (paletteDagger.fullSubcategory (G.paletteGrades.evenProperty T'))
    (paletteDagger₂ (stateDatum (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀
      hrh₀ hW₀) Kc hG char)) (centralImage (extrasJ G T' hZ)) Ssym.fib
    Ssym.basis fibreAdjoint fibreTensor fibreUnit hA hU hT
  note_app hC := (@Palette.stateNeutralCut_cupCoord_unitary_std _ _ _ _ _ _ (physPaletteData Lf hdiag scale frt hr₀
    hrh₀ hW₀) _ (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀) _ _ Kc hG char D₁ G) iR iI T'
    monodromy Ssym (extrasJ G T' hZ) (extrasJBraided G T' hZ) passageUnitary (extrasτ G T' hZ)
    (extrasτ_monoidal G T' hZ) hfib Ssym.dim Ssym.basis fibreAdjoint fibreTensor fibreUnit hA hU hT N iN S hK hr hlabel
    hsa htw hpair letter fin hτu hpassF sq hS hL squares (Ssym.dim (stateNeutralEven hsa htw)) (Ssym.basis
      (stateNeutralEven hsa htw)) hb
  note_app hFr := (@Palette.stateNeutralCut_specialDaggerFrobeniusMatrix _ _ _ _ _ _ (physPaletteData Lf hdiag scale
    frt hr₀ hrh₀ hW₀) _ (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀) _ _ Kc hG char D₁ G)
    hK iR iI T' monodromy Ssym (extrasJ G T' hZ) (extrasJBraided G T' hZ)
    (paletteDagger.fullSubcategory (G.paletteGrades.evenProperty T')) KF passageUnitary (extrasτ G T' hZ)
    (extrasτ_monoidal G T' hZ) hτu N iN (InvertibleLabel (Karoubi (Opened (centralImage (G.paletteGrades.evenCenter
      T')) Ssym.fib))) (show _root_.Group (InvertibleLabel (Karoubi (Opened (centralImage
        (G.paletteGrades.evenCenter T')) Ssym.fib))) from inferInstance) S hr hlabel hsa htw
      (Ssym.dim (stateNeutralEven hsa htw))
    (Ssym.basis (stateNeutralEven hsa htw)) hb
  note_app hUn := (@Palette.stateNeutralCut_unitNorm _ _ _ _ _ _ (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) _
    (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀) _ _ Kc hG char D₁ G)
    hK iR iI T' monodromy Ssym (extrasJ G T' hZ) (extrasJBraided G T' hZ)
    (paletteDagger.fullSubcategory (G.paletteGrades.evenProperty T')) KF passageUnitary (extrasτ G T' hZ)
    (extrasτ_monoidal G T' hZ) hτu N iN (InvertibleLabel (Karoubi (Opened (centralImage (G.paletteGrades.evenCenter
      T')) Ssym.fib))) (show _root_.Group (InvertibleLabel (Karoubi (Opened (centralImage
        (G.paletteGrades.evenCenter T')) Ssym.fib))) from inferInstance) S hr hlabel hsa htw
      (Ssym.dim (stateNeutralEven hsa htw))
    (Ssym.basis (stateNeutralEven hsa htw)) hb hC
  have Zb := Classical.choice (nonempty_evenBlocks (coordAlgebra hFr hUn))
  note_app hPP := (@Palette.stateNeutralCut_pointsPass _ _ _ _ _ _ (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) _
    (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀) _ _ Kc hG char D₁ G) iR iI T'
    monodromy Ssym hZ hsa htw (paletteDagger.fullSubcategory (G.paletteGrades.evenProperty T')) KF passageUnitary N iN
    (InvertibleLabel (Karoubi (Opened (centralImage (G.paletteGrades.evenCenter T')) Ssym.fib))) (show _root_.Group
      (InvertibleLabel (Karoubi (Opened (centralImage (G.paletteGrades.evenCenter T')) Ssym.fib))) from inferInstance) S
      (Ssym.dim (stateNeutralEven hsa htw)) (Ssym.basis (stateNeutralEven hsa htw)) hb
  have hPt := hPP (fun _ => rfl)
  have hv := Palette.statePalette_vacuum_one (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag
    scale frt hr₀ hrh₀ hW₀) Kc hG char D₁ G hK hlabel
  have hpz := Palette.stateNeutral_pzScale (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale
    frt hr₀ hrh₀ hW₀) Kc hG char G hlabel
  have hd := Palette.stateGrades_d (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀
    hrh₀ hW₀) Kc hG char G hlabel
  have hcp := Palette.statePalettePoints_codePass (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag
    scale frt hr₀ hrh₀ hW₀) Kc hG char D₁ hK hcr
  have hlt := Palette.statePalettePoints_letter (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag
    scale frt hr₀ hrh₀ hW₀) Kc hG char D₁ hK hLC
  have hcopy := Palette.statePalettePoints_copy (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag
    scale frt hr₀ hrh₀ hW₀) Kc hG char D₁ hK
  have hcounit := Palette.statePalettePoints_counit (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf
    hdiag scale frt hr₀ hrh₀ hW₀) Kc hG char D₁ hK
  note_app hcup := (@Palette.stateCut_cupA_standard _ _ _ _ _ _ (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) _
    (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀) _ _ Kc hG char D₁ G) iR iI T' monodromy
    Ssym (extrasJ G T' hZ) (extrasJBraided G T' hZ) passageUnitary (extrasτ G T' hZ) (extrasτ_monoidal G T' hZ) hfib
    Ssym.dim Ssym.basis fibreAdjoint fibreTensor fibreUnit hA hU hT N iN S hpair letter fin hτu hpassF sq hS hL squares
  note_app hRA := (@stateNeutralCut_cutRecordAt _ _ _ _ _ _ _ _ _ _ _ _ _ Kc hG char D₁ G hK) iR iI T' monodromy Ssym
    (extrasJ G T' hZ) (extrasJBraided G T' hZ) (paletteDagger.fullSubcategory (G.paletteGrades.evenProperty T')) KF
    passageUnitary (extrasτ G T' hZ) (extrasτ_monoidal G T' hZ) hτu N iN S hr hlabel hv hpz hsa htw (Ssym.dim
      (stateNeutralEven hsa htw))
    (Ssym.basis (stateNeutralEven hsa htw)) hb hC Zb hL hS plain squares hpair hd hcp hlt hcopy hcounit hPt hcup
  obtain ⟨A⟩ := hRA
  exact ⟨_, A.nonempty_inputs (cut_transfer _)⟩

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
