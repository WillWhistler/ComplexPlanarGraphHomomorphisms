module

public import SymPlGH.Evaluation.Ordinary.Palette.StateNeutralFermionSuper
public import SymPlGH.Evaluation.Ordinary.Palette.StateCutSuperInputs
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Ordinary.Palette.Notation

/-!
# Super points of the read strand at the fermionic cut, as one statement

See Section 17. The super points of `exists_stateCutSuperPoints`, without its
centrality clauses, in the form `StateCutSuperPointsExist` (`exists_stateCutSuperPointsExist`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Symmetric.CodeOpeningData SymPlGH.CompactOpening
open SymPlGH.Tensor.Opening SymPlGH.ComplexDagger SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open SymPlGH.Algebra.SuperStar SymPlGH.CopyPartition
open scoped Matrix Kronecker

without_info_trees
variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))
  {Φ : TypedFamily (liftAlph L P.hdiag P.frt)} {Kin : Structural.CodeOpeningInput Φ.passage}
  (Kc : CodeOpeningData Φ Kin)
  (hG : ∀ A, PassesExtras (Φ := Φ) (E := LineExtra P words) (t := lineExtraMat P words)
    ((centralImage Kc.J).obj A))
  (char : letI := (Kc.extensionOfPassing (LineExtra P words) (lineExtraMat P words) hG).openedMonoidal₂
      UnitCharacter (Kc.extensionOfPassing (LineExtra P words) (lineExtraMat P words) hG).openedDagger₂)
  (D₁ : LetterDuals (liftAlph L P.hdiag P.frt))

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

without_info_trees
local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))
without_info_trees
local notation "χ" => stateDatum P words Kc hG char

without_info_trees
variable (G : Kc.OpenedGrades (stateDatum P words Kc hG char)) (hK : Kin.code = codePK P.atoms)
  [RigidCategory (UnitPalette (stateDatum P words Kc hG char))]
  [IsIdempotentComplete (UnitPalette (stateDatum P words Kc hG char))]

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

without_info_trees
variable {T' : G.paletteGrades.toStructuralGrading.Balanced}
  {monodromy : ∀ X Y : UnitPalette (stateDatum P words Kc hG char), (β_ X Y).hom ≫ (β_ Y X).hom =
    ∑ a, ∑ b, T'.phase a b • ((G.paletteGrades.projection a).app X ⊗ₘ (G.paletteGrades.projection b).app Y)}
  (Ssym : SymmetryInput G.paletteGrades T' monodromy)

attribute [local instance] gradeSplitInst1 gradeSplitInst2 gradeSplitInst3 gradeSplitInst4 gradeSplitInst5
  gradeSplitInst6 gradeSplitInst7 gradeSplitInst8 gradeSplitInst9 gradeSplitInst10 gradeSplitInst11

without_info_trees
variable {J' : G.paletteGrades.Even T' ⥤ Center (UnitPalette₂ (stateDatum P words Kc hG char))} [J'.Braided]
  {dE : MonoidalDagger (G.paletteGrades.Even T')}
  (Kf : DaggerFibre dE (paletteDagger₂ (stateDatum P words Kc hG char)) (centralImage J') Ssym.fib)
  (passageUnitary : ∀ (X : G.paletteGrades.Even T') (Y : UnitPalette₂ (stateDatum P words Kc hG char)),
    (paletteDagger₂ (stateDatum P words Kc hG char)).adjoint (centralPassage J' X Y).hom =
      (centralPassage J' X Y).inv)
  (τ : centralImage J' ≅ centralImage (G.paletteGrades.evenCenter T') ⋙
    paletteInclusion (stateDatum P words Kc hG char)) [NatTrans.IsMonoidal τ.hom]
  (hτ : ∀ X, (paletteDagger₂ (stateDatum P words Kc hG char)).adjoint (τ.hom.app X) = τ.inv.app X)
  (N : CStarNorm (daggerMonoidalOpened Kf passageUnitary).toComplexDagger) [hN : N.TensorContractive]
  (S : CompletedOrbitSelection (completedProjectionNorm N)
    (InvertibleLabel (Karoubi (Opened (centralImage (G.paletteGrades.evenCenter T')) Ssym.fib))))
  (hr : Kin.reader = codeReader P.atoms) (hlabel : Function.Surjective G.label)
  (hsa : (Kc.componentDagger (stateDatum P words Kc hG char)).adjoint ((G.grades.projection 1).app
      ((toComponent (stateDatum P words Kc hG char)).obj Kc.openedStrand)) =
    (G.grades.projection 1).app ((toComponent (stateDatum P words Kc hG char)).obj Kc.openedStrand))

without_info_trees
local notation "OCd" => orbitCutDagger (completedProjectionNorm N) S.dagger S.dagger_eq S.labels.obj
  S.labels.inverse S.labels.unitIso S.labels.tensorIso S.point
without_info_trees
local notation "OCt" => OrbitCut (completedProjectionNorm N) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
without_info_trees
local notation "DKs" => GradeProjectors.karoubi (GradeProjectors.opened (G.paletteGrades.evenCenter T') Ssym.fib
  G.paletteGrades (GradeProjectors.evenCenter_neutral G.paletteGrades T'))
without_info_trees
set_option quotPrecheck false in
local notation "Hs" => mapOpened (centralImage (G.paletteGrades.evenCenter T')) (centralImage J')
  (paletteInclusion χ) τ Ssym.fib


without_info_trees
set_option quotPrecheck false in
local notation "SRK" => stateCutReading P words Kf passageUnitary N S (statePaletteReading P words Kc hG char D₁)
  (statePaletteReading_unitDetects P words Kc hG char D₁)

without_info_trees
set_option quotPrecheck false in
local notation "ιc" => (paletteOrbitCut Kf passageUnitary N S).map (stateNeutralSector P words Kc hG char D₁ G hsa)

without_info_trees
set_option quotPrecheck false in
local notation "ιS" => stateCutSector P words Ssym Kf passageUnitary N S (statePaletteReading P words Kc hG char D₁)
  (statePaletteReading_unitDetects P words Kc hG char D₁) (stateNeutralSector P words Kc hG char D₁ G hsa)

without_info_trees
set_option quotPrecheck false in
local notation "NO" => (paletteOrbitCut Kf passageUnitary N S).obj ((paletteInclusion χ).obj
  (stateNeutralObj P words Kc hG char G hsa))

without_info_trees
variable (hZ : CodeOpeningData.ZeroGradePasses (stateDatum P words Kc hG char) G)
  (hJ : ExtrasPassages P words Kc hG char G τ hZ)

without_info_trees
open scoped Notation.bS

without_info_trees
open scoped Notation.tS

without_info_trees
open scoped Notation.bN

without_info_trees
set_option maxHeartbeats 4000000 in
include hK hr hlabel hZ hJ in
/-- **Super points of the read strand at the fermionic cut** (Lemmas 17.16 and 17.19): the conclusion of
`exists_stateCutSuperPoints` without its centrality clauses, as `StateCutSuperPointsExist`. -/
theorem exists_stateCutSuperPointsExist
    (hcr : ∀ y : PLetter L.period, Φ.passage.c (letterWordL P (some CompiledLetter.even)) (letterWordL P y) =
      crossing (liftAlph L P.hdiag P.frt) (codeCross P.tri (codePK P.atoms))
        (letterWordL P (some CompiledLetter.even)) (letterWordL P y))
    (hS : StructuralPointedPalette Ssym)
    (fl : InvertibleLabel (Karoubi (Opened (centralImage (G.paletteGrades.evenCenter T')) Ssym.fib)))
    (hf : NeutralFermionLabel Ssym fl)
    (hL : ∀ x, S.labels.obj x = (completedProjectionFunctor (daggerMonoidalOpened Kf passageUnitary) N).obj
      ((IdempotentCompletion.liftFunctor (Hs)).obj x.obj))
    (squares : ∀ {X Y : (completedProjectionNorm N).Completed} (f : X ⟶ Y),
      ∃ g : X ⟶ X, f ≫ (completedProjectionNorm N).dagger.adjoint f = g ≫ (completedProjectionNorm N).dagger.adjoint g)
    (cf : CutFermion S squares) (hcf : cf.obj = orbitLabelCut S fl)
    (hstd : Ordinary.CupStandard (orbitCutRegularFibre S squares (SRK)) (stateCupA P words))  :
    StateCutSuperPointsExist P words Kf passageUnitary N S (statePaletteReading P words Kc hG char D₁)
      (statePaletteReading_unitDetects P words Kc hG char D₁) squares cf
      (stateNeutralSector P words Kc hG char D₁ G hsa)
      ((Real.sqrt ((Fintype.card G.Γ : ℕ) : ℝ) : ℝ) : ℂ) := by
  obtain ⟨cf', hobj, B, m, m', U, V, M, e, hP, hpU, hpV, -, -, n, eqv, laws, hn⟩ :=
    exists_stateCutSuperPoints P words Kc hG char D₁ G hK Ssym Kf passageUnitary τ N S hr hlabel hsa hZ hJ hcr hS fl hf
      hL squares cf hcf hstd
  exact ⟨cf', hobj, B, m, m', U, V, M, e, hP, hpU, hpV, n, eqv, laws, hn⟩

end SymPlGH.Evaluation.Ordinary.Palette
