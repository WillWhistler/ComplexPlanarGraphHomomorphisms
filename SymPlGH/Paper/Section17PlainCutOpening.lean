module

public import SymPlGH.Util.SharedProofsInline
public import SymPlGH.Paper.Section17PlainCutFacts
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutInputsAtOpening

/-!
# The coordinates of the plain case at every plain opening datum: the statement

`PlainCoordsAtOpening`: at every opening datum of the palette with field lines on states at the central functor with
the extras, in the plain case of Lemma 17.16(b), the coordinates of the plain case (`PlainFacts`) exist at the cut.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.PlainCut

open SymPlGH.Evaluation.Ordinary.TypedRecord SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Symmetric.CodeOpeningData SymPlGH.ComplexDagger
open SymPlGH.CompactOpening SymPlGH.IdempotentCompletion SymPlGH.Tensor.Opening SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Ordinary.Palette (PLetter statePalette statePinA stateCutReading stateCutPoints
  stateCutNeutralPt statePaletteReading statePaletteReading_unitDetects statePalettePoints stateNeutralι
  stateNeutralEven stateNeutralObj stateNeutralEvenMul stateNeutralEvenUnit stateDatum tagGrade
  tagGrade_bijective gradeIdxOne gradeIdxMul stateCodeVacuum LineExtra lineExtraMat)
open OrderedCoordinateMatrix Matrix SymPlGH.Algebra.SuperStar FinSuperStarAlgebra SymPlGH.CopyPartition
open PlanarCounting.Statement SymPlGH.GHStatement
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


/-! ## The coordinates of the plain case at every plain opening datum -/

section Transfer

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  {Q : Type} [Category.{0} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  {n : ℕ} (u : Fin n → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶
    R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))) (sN : ℂ)
  {Mp : Matrix (Fin n) (Fin n × Fin n) ℂ} {ev : Fin n → ℂ}
  (laws : SpecialDaggerFrobeniusMatrix (sN • Mp) (colOf (sN⁻¹ • ev)) 1) (hn : star (sN⁻¹ • ev) ⬝ᵥ (sN⁻¹ • ev) = n)
  (Zb : (coordAlgebra laws hn).EvenBlocks)

/-- Some coordinate data work for any pointed labels on which the cup is standard. -/
def HasCupCoordinates : Prop :=
  ∃ (m : ℕ) (v : Fin m → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶
        R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))))
      (s : ℂ) (M : Matrix (Fin m) (Fin m × Fin m) ℂ) (e : Fin m → ℂ)
      (hl : SpecialDaggerFrobeniusMatrix (s • M) (colOf (s⁻¹ • e)) 1)
      (hh : star (s⁻¹ • e) ⬝ᵥ (s⁻¹ • e) = m) (z : (coordAlgebra hl hh).EvenBlocks) (r : ℕ),
    GivenCup R v s hl hh z r

variable {R u sN laws hn Zb}

theorem GivenCup.exists_coordinates (h : ∃ r, GivenCup R u sN laws hn Zb r) : HasCupCoordinates R := by
  obtain ⟨r, hr⟩ := h
  exact ⟨n, u, sN, Mp, ev, laws, hn, Zb, r, hr⟩

end Transfer

section Opening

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

set_option hygiene false in
local notation "Pd" => physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀
set_option hygiene false in
local notation "Wd" => physWords Lf hdiag scale frt hr₀ hrh₀ hW₀

set_option maxHeartbeats 1700000 in
set_option linter.unusedVariables false in
with_shared_proofs_inline
/-- **The coordinates of the plain case at every plain opening datum**: for the data of the opening datum of the
palette with field lines on states at the central functor with the extras (`stateOpening_elim_extras`), when the grade
of labels of the completed second opening has a trivial kernel (the plain case of Lemma 17.16(b)), the cut reading
of the selected orbit has coordinates of the plain case (`PlainFacts`) over every pointed labels with a standard cup,
and its cup is standard over the roster. -/
def PlainCoordsAtOpening : Prop :=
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
        (Kf : DaggerFibre (G.paletteGrades.evenDagger T' paletteDagger)
          (paletteDagger₂ (stateDatum (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt
            hr₀ hrh₀ hW₀) Kc hG char)) (centralImage (extrasJ G T' hZ)) Ssym.fib)
        (passageUnitary : ∀ (X : G.paletteGrades.Even T') (Y : UnitPalette₂ (stateDatum (physPaletteData Lf hdiag scale
          frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀) Kc hG char)),
          (paletteDagger₂ (stateDatum (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt
            hr₀ hrh₀ hW₀) Kc hG char)).adjoint (centralPassage (extrasJ G T' hZ) X Y).hom =
            (centralPassage (extrasJ G T' hZ) X Y).inv)
      (hτu : ∀ A, (paletteDagger₂ (stateDatum (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag
        scale frt hr₀ hrh₀ hW₀) Kc hG char)).adjoint ((extrasτ G T' hZ).hom.app A) =
        (extrasτ G T' hZ).inv.app A)
      (hA : ∀ {X Y : G.paletteGrades.Even T'} (f : X ⟶ Y),
          (paletteDagger₂ (stateDatum (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt
            hr₀ hrh₀ hW₀) Kc hG char)).adjoint ((centralImage (extrasJ G T' hZ)).map f) =
            (centralImage (extrasJ G T' hZ)).map
              ((G.paletteGrades.evenDagger T' paletteDagger).adjoint f))
        (hU : (paletteDagger₂ (stateDatum (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale
          frt hr₀ hrh₀ hW₀) Kc hG char)).adjoint
            (Functor.LaxMonoidal.ε (centralImage (extrasJ G T' hZ))) =
          Functor.OplaxMonoidal.η (centralImage (extrasJ G T' hZ)))
        (hT : ∀ A B, (paletteDagger₂ (stateDatum (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag
          scale frt hr₀ hrh₀ hW₀) Kc hG char)).adjoint
          (Functor.OplaxMonoidal.δ (centralImage (extrasJ G T' hZ)) A B) =
            Functor.LaxMonoidal.μ (centralImage (extrasJ G T' hZ)) A B)
      (hKf : @Eq (DaggerFibre (G.paletteGrades.evenDagger T' paletteDagger)
          (paletteDagger₂ (stateDatum (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt
            hr₀ hrh₀ hW₀) Kc hG char)) (centralImage (extrasJ G T' hZ)) Ssym.fib) Kf
        (daggerFibreOfUnitaryCoordinates (G.paletteGrades.evenDagger T' paletteDagger)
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
    ∀ (plain : ∀ a : InvertibleLabel (Karoubi (Opened (centralImage (G.paletteGrades.evenCenter T')) Ssym.fib)),
        (GradeProjectors.toStructuralGrading (GradeProjectors.karoubi (GradeProjectors.opened
          (GradeProjectors.evenCenter G.paletteGrades T') Ssym.fib G.paletteGrades
          (GradeProjectors.evenCenter_neutral G.paletteGrades T')))).labelGrade
            (openedKaroubiUnit_scalarSimple (GradeProjectors.evenCenter G.paletteGrades T') Ssym.fib) a = 1 → a = 1),
      let Rcut := stateCutReading Pd Wd Kf passageUnitary N S (statePaletteReading Pd Wd Kc hG char D₁)
        (statePaletteReading_unitDetects Pd Wd Kc hG char D₁)
      HasCupCoordinates Rcut ∧ CupStandard (orbitCutRegularFibre S squares Rcut) (Palette.stateCupA Pd Wd)

end Opening

end SymPlGH.Paper.PlainCut
