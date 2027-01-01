module

public import SymPlGH.Evaluation.Ordinary.Palette.StateCutStandardCup
public import SymPlGH.Evaluation.Ordinary.Palette.StateNeutralCutCup

/-!
# The cup coordinates of the neutral part are unitary at the opening datum

Lemmas 17.16 and 17.19,
with Lemma 15.17.

At the dagger fibre of the unitary coordinates of the even fibre the COPY cup of the strand is standard at the pointed
cut category (`stateCut_cupA_standard`), so the cup coordinates of the neutral part are unitary
(`stateNeutralCut_cupCoord_unitary_std`, from `stateNeutralCut_cupCoord_unitary`), and the scaled unit of the neutral
part has squared norm the number of points (`stateNeutralCut_unitNorm_std`, from `stateNeutralCut_unitNorm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Symmetric.CodeOpeningData SymPlGH.Tensor.Opening
open Functor.LaxMonoidal (ε μ)
open Functor.OplaxMonoidal (η δ)
open scoped Matrix

/-! ## The read COPY cup of the strand in the palette with the extras -/

section Link

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open scoped Kronecker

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
attribute [local instance] to_ext_component_additive to_ext_component_linear

attribute [local instance high] MonoidalCategory.toMonoidalCategoryStruct

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

set_option quotPrecheck false in
local notation "χs" => stateDatum P words Kc hG char
set_option quotPrecheck false in
local notation "Rχ" => statePaletteReading P words Kc hG char D₁
set_option quotPrecheck false in
local notation "sχ" => (toComponent (stateDatum P words Kc hG char)).obj Kc.openedStrand
set_option quotPrecheck false in
local notation "cχ" => Kc.inComponent (stateDatum P words Kc hG char) (strandCup Φ)
set_option quotPrecheck false in
local notation "pIχ" => projectionIncl (component₂Dagger (stateDatum P words Kc hG char))
set_option quotPrecheck false in
local notation "Txχ" => toExtComponent (stateDatum P words Kc hG char)

/-! ### The standard COPY cups at the pointed cut category -/

open SymPlGH.NeutralReconstruction SymPlGH.CompactOpening.GradeProjectors

variable (G : Kc.OpenedGrades (stateDatum P words Kc hG char))

variable [RigidCategory (UnitPalette (stateDatum P words Kc hG char))]
  [IsIdempotentComplete (UnitPalette (stateDatum P words Kc hG char))]
  {T' : G.paletteGrades.toStructuralGrading.Balanced}
  {monodromy : ∀ X Y : UnitPalette (stateDatum P words Kc hG char), (β_ X Y).hom ≫ (β_ Y X).hom =
    ∑ a, ∑ b, T'.phase a b • ((G.paletteGrades.projection a).app X ⊗ₘ (G.paletteGrades.projection b).app Y)}
  (Ssym : SymmetryInput G.paletteGrades T' monodromy)

attribute [local instance] SymmetryInput.braided SymmetryInput.additive SymmetryInput.linear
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
attribute [local instance] gradeSplitInst1 gradeSplitInst2 gradeSplitInst3 gradeSplitInst4 gradeSplitInst5
  gradeSplitInst6 gradeSplitInst7 gradeSplitInst8 gradeSplitInst9 gradeSplitInst10 gradeSplitInst11

variable {J' : G.paletteGrades.Even T' ⥤ Center (UnitPalette₂ (stateDatum P words Kc hG char))} [J'.Braided]
  (passageUnitary : ∀ (X : G.paletteGrades.Even T') (Y : UnitPalette₂ (stateDatum P words Kc hG char)),
    (paletteDagger₂ (stateDatum P words Kc hG char)).adjoint (centralPassage J' X Y).hom =
      (centralPassage J' X Y).inv)
  (τ : centralImage J' ≅ centralImage (G.paletteGrades.evenCenter T') ⋙
    paletteInclusion (stateDatum P words Kc hG char)) [NatTrans.IsMonoidal τ.hom]
  [Ssym.fib.Faithful] {m : G.paletteGrades.Even T' → ℕ} (B : ∀ X, Module.Basis (Fin (m X)) ℂ (Ssym.fib.obj X))
  (fibreAdjoint : ∀ {X Y : G.paletteGrades.Even T'} (f : X ⟶ Y),
    physicalMapRead Ssym.fib (B Y) (B X) ((G.paletteGrades.evenDagger T' paletteDagger).adjoint f) =
      (physicalMapRead Ssym.fib (B X) (B Y) f)ᴴ)
  (fibreTensor : ∀ X Y, (tensoratorMatrix Ssym.fib B X Y)ᴴ * tensoratorMatrix Ssym.fib B X Y = 1)
  (fibreUnit : ∀ v : Ssym.fib.obj (𝟙_ (G.paletteGrades.Even T')), (η Ssym.fib v : ℂ) =
    star ((B (𝟙_ (G.paletteGrades.Even T'))).equivFun (ε Ssym.fib (1 : ℂ))) ⬝ᵥ
      (B (𝟙_ (G.paletteGrades.Even T'))).equivFun v)
  (pAdj : ∀ {X Y : G.paletteGrades.Even T'} (f : X ⟶ Y),
    (paletteDagger₂ (stateDatum P words Kc hG char)).adjoint ((centralImage J').map f) =
      (centralImage J').map ((G.paletteGrades.evenDagger T' paletteDagger).adjoint f))
  (pUnit : (paletteDagger₂ (stateDatum P words Kc hG char)).adjoint (ε (centralImage J')) = η (centralImage J'))
  (pTensor : ∀ X Y, (paletteDagger₂ (stateDatum P words Kc hG char)).adjoint (δ (centralImage J') X Y) =
    μ (centralImage J') X Y)
  (N : CStarNorm (daggerMonoidalOpened (daggerFibreOfUnitaryCoordinates
    (G.paletteGrades.evenDagger T' paletteDagger) (paletteDagger₂ (stateDatum P words Kc hG char))
    (centralImage J') Ssym.fib B fibreAdjoint fibreTensor fibreUnit pAdj pUnit pTensor)
      passageUnitary).toComplexDagger) [hN : N.TensorContractive]
  (S : CompletedOrbitSelection (completedProjectionNorm N)
    (InvertibleLabel (Karoubi (Opened (centralImage (G.paletteGrades.evenCenter T')) Ssym.fib))))

set_option quotPrecheck false in
local notation "SRu" => stateCutReading P words (daggerFibreOfUnitaryCoordinates
  (G.paletteGrades.evenDagger T' paletteDagger) (paletteDagger₂ (stateDatum P words Kc hG char))
  (centralImage J') Ssym.fib B fibreAdjoint fibreTensor fibreUnit pAdj pUnit pTensor) passageUnitary N S
  (statePaletteReading P words Kc hG char D₁) (statePaletteReading_unitDetects P words Kc hG char D₁)

set_option quotPrecheck false in
local notation "Kf0" => daggerFibreOfUnitaryCoordinates (G.paletteGrades.evenDagger T' paletteDagger)
  (paletteDagger₂ (stateDatum P words Kc hG char)) (centralImage J') Ssym.fib B fibreAdjoint fibreTensor fibreUnit pAdj
  pUnit pTensor

variable (hK : Kin.code = codePK P.atoms) (hr : Kin.reader = codeReader P.atoms)
  (hlabel : Function.Surjective G.label)
  (hsa : (Kc.componentDagger (stateDatum P words Kc hG char)).adjoint ((G.grades.projection 1).app
      ((toComponent (stateDatum P words Kc hG char)).obj Kc.openedStrand)) =
    (G.grades.projection 1).app ((toComponent (stateDatum P words Kc hG char)).obj Kc.openedStrand))
  (htw : T'.twist.app (stateNeutralObj P words Kc hG char G hsa) = 𝟙 _)

include D₁ hK hr hlabel in
/-- **The cup coordinates of the neutral part are unitary at the opening datum** (Lemmas 17.16 and 17.19): for a
basis `b` of the fibre of the neutral part orthonormal for the cap, the coordinates `C = M₀^* e₀` of the read
COPY cup on the opened points of the neutral sector satisfy `C C^* = 1`. -/
theorem stateNeutralCut_cupCoord_unitary_std (hpair : Φ.duals.pair () = Equiv.refl _) (letter : Φ.LetterCurlUnitary)
    (fin : ∀ X Y : Kc.Component (stateDatum P words Kc hG char), FiniteDimensional ℂ (X ⟶ Y))
    (hτu : ∀ X, (paletteDagger₂ (stateDatum P words Kc hG char)).adjoint (τ.hom.app X) = τ.inv.app X)
    [hpass : Fact (PreservesSectorPassage (K := paletteInclusion (stateDatum P words Kc hG char))
      (J := G.paletteGrades.evenCenter T') (J' := J') τ)]
    (sq : ∀ X, G.paletteGrades.Homogeneous X 1 → T'.twist.app X ≫ T'.twist.app X = 𝟙 X)
    (hS : StructuralPointedPalette Ssym)
    (hL : ∀ x, S.labels.obj x = (completedProjectionFunctor (daggerMonoidalOpened (daggerFibreOfUnitaryCoordinates
      (G.paletteGrades.evenDagger T' paletteDagger) (paletteDagger₂ (stateDatum P words Kc hG char))
      (centralImage J') Ssym.fib B fibreAdjoint fibreTensor fibreUnit pAdj pUnit pTensor) passageUnitary) N).obj
      ((IdempotentCompletion.liftFunctor (mapOpened (centralImage (G.paletteGrades.evenCenter T'))
        (centralImage J') (paletteInclusion (stateDatum P words Kc hG char)) τ Ssym.fib)).obj x.obj))
    (squares : ∀ {X Y : (completedProjectionNorm N).Completed} (f : X ⟶ Y),
      ∃ g : X ⟶ X, f ≫ (completedProjectionNorm N).dagger.adjoint f =
        g ≫ (completedProjectionNorm N).dagger.adjoint g)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ (Ssym.fib.obj (stateNeutralEven hsa htw)))
    (hb : ∀ i j, fibreCap (F := Ssym.fib) (ε_ (stateNeutralEven hsa htw) ((stateNeutralEven hsa htw)ᘁ))
      ((Kf0).vectors.conjugate (stateNeutralEven hsa htw) (b i)) (b j) = if i = j then 1 else 0) :
    cupCoord (sectorNeutralMulCoord (Kf0) b (stateNeutralEvenMul hsa htw))
        (sectorNeutralUnitCoord (Kf0) b (stateNeutralEvenUnit hsa htw)) *
      (cupCoord (sectorNeutralMulCoord (Kf0) b (stateNeutralEvenMul hsa htw))
        (sectorNeutralUnitCoord (Kf0) b (stateNeutralEvenUnit hsa htw)))ᴴ = 1 :=
  stateNeutralCut_cupCoord_unitary P words Kc hG char D₁ G hK Ssym (Kf0) passageUnitary τ hτu N S hr hlabel hsa htw
    squares
    (stateCut_cupA_standard P words Kc hG char D₁ G Ssym passageUnitary τ B fibreAdjoint fibreTensor
      fibreUnit pAdj pUnit pTensor N S hpair letter fin hτu sq hS hL squares) b hb

end Link

end SymPlGH.Evaluation.Ordinary.Palette
