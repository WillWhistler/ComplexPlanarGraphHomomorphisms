module

public import SymPlGH.Evaluation.Ordinary.Palette.StateNeutralSector
public import SymPlGH.Evaluation.Symmetric.FermionNeutralCutReading
public import SymPlGH.Evaluation.Symmetric.FermionNeutralSectorFrame
public import SymPlGH.Evaluation.Symmetric.GradeRangeNeutralFermion
public import SymPlGH.Evaluation.Symmetric.ExtrasCutFermion
public import SymPlGH.Evaluation.Ordinary.Palette.StateNeutralSectorVac
public import SymPlGH.Evaluation.Symmetric.FermionSelectionCut

/-!
# The neutral frame of the fermionic fibre of the strand at the pointed cut category

Lemma 17.16. Outside the plain case, for a fermion of the
pointed cut category that is the image of the neutral fermion label of the completed second opening, the neutral part
of the strand is neutral in the completed second opening (`stateNeutralObj_karoubi_neutral`), so it is resolved by
copies of the unit and of the fermion label, and its image in the completed projection palette by copies of the unit
and of the image of the label (`completedImage_resolution_cut`); that image has a unitary square and no points
(`completedImage_square_cut`, `completedImage_pointFree_cut`). The neutral sector of the strand is
an isometry whose range is closed under the read product and contains the read unit (`stateNeutralSector_mul_absorb`,
`stateNeutralSector_unit_absorb`). So the images of orthonormal even and odd points of the neutral part are an
orthonormal neutral frame of the part of the fermionic fibre of the strand over the pairs fixed by the fibre of the
image of its range projection, with the coordinates of the read product and unit on the points
(`exists_stateRangeNeutralFrame_fermion`, from `exists_paletteSectorFrame_of_neutralFermion`).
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

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))
local notation "χ" => stateDatum P words Kc hG char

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

variable {T' : G.paletteGrades.toStructuralGrading.Balanced}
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
  (hτ : ∀ X, (paletteDagger₂ (stateDatum P words Kc hG char)).adjoint (τ.hom.app X) = τ.inv.app X)
  (N : CStarNorm (daggerMonoidalOpened Kf passageUnitary).toComplexDagger) [hN : N.TensorContractive]
  (S : CompletedOrbitSelection (completedProjectionNorm N)
    (InvertibleLabel (Karoubi (Opened (centralImage (G.paletteGrades.evenCenter T')) Ssym.fib))))

variable (hr : Kin.reader = codeReader P.atoms) (hlabel : Function.Surjective G.label)
  (hsa : (Kc.componentDagger (stateDatum P words Kc hG char)).adjoint ((G.grades.projection 1).app
      ((toComponent (stateDatum P words Kc hG char)).obj Kc.openedStrand)) =
    (G.grades.projection 1).app ((toComponent (stateDatum P words Kc hG char)).obj Kc.openedStrand))

local notation "OCd" => orbitCutDagger (completedProjectionNorm N) S.dagger S.dagger_eq S.labels.obj
  S.labels.inverse S.labels.unitIso S.labels.tensorIso S.point
local notation "OCt" => OrbitCut (completedProjectionNorm N) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "DKs" => GradeProjectors.karoubi (GradeProjectors.opened (G.paletteGrades.evenCenter T') Ssym.fib
  G.paletteGrades (GradeProjectors.evenCenter_neutral G.paletteGrades T'))
set_option quotPrecheck false in
local notation "Hs" => mapOpened (centralImage (G.paletteGrades.evenCenter T')) (centralImage J')
  (paletteInclusion χ) τ Ssym.fib

set_option quotPrecheck false in
local notation "preV" => (completedProjectionNorm N).toCompleted.obj
  ((projectionIncl (CStarNorm.monoidalDaggerCompleted (daggerMonoidalOpened Kf passageUnitary) N hN)).obj
    (N.toCompleted.obj ((inclusion (centralImage J') Ssym.fib).obj
      ((paletteInclusion χ).obj (stateNeutralObj P words Kc hG char G hsa)))))

set_option quotPrecheck false in
local notation "Rc" => paletteCutReading Kf passageUnitary N S (statePaletteReading P words Kc hG char D₁)
  (statePaletteReading_unitDetects P words Kc hG char D₁)

set_option quotPrecheck false in
local notation "ιc" => (paletteOrbitCut Kf passageUnitary N S).map (stateNeutralSector P words Kc hG char D₁ G hsa)

set_option maxHeartbeats 310000 in
/-- The neutral part of the strand is neutral in the completed second opening. -/
theorem stateNeutralObj_karoubi_neutral :
    ((DKs).projection 1).app ((Idempotents.toKaroubi (Opened (centralImage (G.paletteGrades.evenCenter T'))
      Ssym.fib)).obj ((inclusion (centralImage (G.paletteGrades.evenCenter T')) Ssym.fib).obj
        (stateNeutralObj P words Kc hG char G hsa))) = 𝟙 _ := by
  rw [karoubiOpened_projection_toKaroubi G.paletteGrades T' Ssym.fib 1 (stateNeutralObj P words Kc hG char G hsa)]
  have h : (G.paletteGrades.projection 1).app (stateNeutralObj P words Kc hG char G hsa) = 𝟙 _ :=
    stateNeutralObj_homogeneous hsa
  exact (congrArg (fun t => (Idempotents.toKaroubi _).map
      ((inclusion (centralImage (G.paletteGrades.evenCenter T')) Ssym.fib).map t)) h).trans
    ((congrArg (Idempotents.toKaroubi _).map
      ((inclusion (centralImage (G.paletteGrades.evenCenter T')) Ssym.fib).map_id _)).trans
      ((Idempotents.toKaroubi _).map_id _))

set_option maxHeartbeats 220000 in
/-- **The passages of a central functor are the half-braidings by the extras**: the passage of every object of the
plus part past a palette object, transported along `τ`, is the half-braiding by the extras. -/
def ExtrasPassages (hZ : CodeOpeningData.ZeroGradePasses χ G) : Prop :=
  ∀ (A : G.paletteGrades.Even T') (Y : UnitPalette₂ χ),
    (centralPassage J' A Y).hom ≫ (Y ◁ τ.hom.app A) =
      (τ.hom.app A ▷ Y) ≫ (CodeOpeningData.hbIso G hZ A.obj (CodeOpeningData.even_grade G T' A) Y).hom

set_option maxHeartbeats 260000 in
/-- The passages of the plus part preserve the sector passages, from the half-braidings by the extras. -/
theorem stateCut_extrasPassage (hZ : CodeOpeningData.ZeroGradePasses χ G)
    (hJ : ExtrasPassages P words Kc hG char G τ hZ) :
    PreservesSectorPassage (paletteInclusion χ) (G.paletteGrades.evenCenter T') J' τ :=
  CodeOpeningData.extras_passage_of_hbIso G hZ T' τ hJ

/-- The half-braiding by the extras of a palette object of grade one. -/
abbrev stateCutExtrasHB (hZ : CodeOpeningData.ZeroGradePasses χ G) (X : UnitPalette χ)
    (hX : G.paletteGrades.Homogeneous X 1) : HalfBraiding ((paletteInclusion χ).obj X) :=
  CodeOpeningData.extrasHalfBraiding G hZ X (CodeOpeningData.extras_grade_of_homogeneous G hX)

set_option maxHeartbeats 260000 in
/-- The half-braiding by the extras of a palette object of grade one inverts the passages of the plus part. -/
theorem stateCutExtrasHB_transparent (hZ : CodeOpeningData.ZeroGradePasses χ G)
    (hJ : ExtrasPassages P words Kc hG char G τ hZ) (X : UnitPalette χ) (hX : G.paletteGrades.Homogeneous X 1)
    (B : G.paletteGrades.Even T') :
    (centralPassage J' B ((paletteInclusion χ).obj X)).inv =
      ((stateCutExtrasHB P words Kc hG char G hZ X hX).β ((centralImage J').obj B)).hom :=
  CodeOpeningData.extras_transparent G hZ T' τ hJ hX B

set_option quotPrecheck false in
set_option hygiene false in
local notation "FKs" => (completedProjectionFunctor (daggerMonoidalOpened Kf passageUnitary) N).obj
  ((IdempotentCompletion.liftFunctor (Hs)).obj fl.obj)

end SymPlGH.Evaluation.Ordinary.Palette
