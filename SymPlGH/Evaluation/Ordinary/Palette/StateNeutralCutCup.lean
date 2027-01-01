module

public import SymPlGH.Evaluation.Ordinary.Palette.StateCutNeutralCup

/-!
# The cup coordinates of the neutral part at the pointed cut category are unitary

Lemma 17.19 (the counit is a trace by the unitarity of the coordinates of the cup and the standardness of the
cup at the cut), Lemma 17.16.

The scaled pin of the grade reader at the neutral point absorbs the first factor of the read product into its output
(`stateNeutralPin_graded`) and, by the right neutral law of the grade indices, the second
(`stateNeutralPin_graded_right`); it is the range projection of the neutral sector and fixes the read unit. So when the
COPY cup of the strand is standard in the regular fibre of the pointed cut category, as it is at the opening datum
(`stateCut_cupA_standard`), the cup coordinates `M₀^* e₀` of the neutral part are unitary
(`stateNeutralCut_cupCoord_unitary`, from `stateCut_cupCoord_unitary_of_standard`).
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
  {Ab : Type} [Group Ab] (S : CompletedOrbitSelection (completedProjectionNorm N) Ab)

variable (hr : Kin.reader = codeReader P.atoms) (hlabel : Function.Surjective G.label)
  (hsa : (Kc.componentDagger (stateDatum P words Kc hG char)).adjoint ((G.grades.projection 1).app
      ((toComponent (stateDatum P words Kc hG char)).obj Kc.openedStrand)) =
    (G.grades.projection 1).app ((toComponent (stateDatum P words Kc hG char)).obj Kc.openedStrand))
  (htw : T'.twist.app (stateNeutralObj P words Kc hG char G hsa) = 𝟙 _)

set_option quotPrecheck false in
local notation "Rχ" => statePaletteReading P words Kc hG char D₁

set_option quotPrecheck false in
local notation "SRK" => stateCutReading P words Kf passageUnitary N S (statePaletteReading P words Kc hG char D₁)
  (statePaletteReading_unitDetects P words Kc hG char D₁)

set_option maxHeartbeats 330000 in
include D₁ hK hτ hr hlabel in
/-- **The cup coordinates of the neutral part at the pointed cut category are unitary** (Lemmas 17.16 and 17.19):
when the COPY cup of the strand is standard at the cut, for a basis `b` of the fibre of the neutral
part orthonormal for the cap, the coordinates `C = M₀^* e₀` of the read COPY cup on the opened points of the neutral
sector satisfy `C C^* = 1`. -/
theorem stateNeutralCut_cupCoord_unitary (squares : ∀ {X Y : (completedProjectionNorm N).Completed} (f : X ⟶ Y),
      ∃ g : X ⟶ X, f ≫ (completedProjectionNorm N).dagger.adjoint f =
        g ≫ (completedProjectionNorm N).dagger.adjoint g)
    (hstd : CupStandard (orbitCutRegularFibre S squares (SRK)) (stateCupA P words))
    {n : ℕ} (b : Module.Basis (Fin n) ℂ (Ssym.fib.obj (stateNeutralEven hsa htw)))
    (hb : ∀ i j, fibreCap (F := Ssym.fib) (ε_ (stateNeutralEven hsa htw) ((stateNeutralEven hsa htw)ᘁ))
      (Kf.vectors.conjugate (stateNeutralEven hsa htw) (b i)) (b j) = if i = j then 1 else 0) :
    cupCoord (sectorNeutralMulCoord Kf b (stateNeutralEvenMul hsa htw))
        (sectorNeutralUnitCoord Kf b (stateNeutralEvenUnit hsa htw)) *
      (cupCoord (sectorNeutralMulCoord Kf b (stateNeutralEvenMul hsa htw))
        (sectorNeutralUnitCoord Kf b (stateNeutralEvenUnit hsa htw)))ᴴ = 1 :=
  stateCut_cupCoord_unitary_of_standard P words Ssym Kf passageUnitary N S (Rχ)
    (statePaletteReading_unitDetects P words Kc hG char D₁) squares hstd (stateNeutralι D₁ τ hsa htw)
    (stateNeutralι_comp_adjoint D₁ τ hτ hsa htw) b hb (stateNeutralEvenMul hsa htw) (stateNeutralEvenUnit hsa htw)
    (stateNeutralι_mulReadA D₁ τ hτ hsa htw) (stateNeutralι_unitReadA D₁ τ hτ hsa htw)
    (graded_of_eq (stateNeutralι_adjoint_comp_pin (P := P) (words := words) (Kc := Kc) (hG := hG) (char := char)
      (D₁ := D₁) (G := G) (hK := hK) (τ := τ) (hτ := hτ) (hr := hr) (hlabel := hlabel) (hsa := hsa) (htw := htw)).symm
      (stateNeutralPin_graded P words Kc hG char D₁ G hK hr hlabel))
    (graded_right_of_eq _ (stateNeutralι_adjoint_comp_pin (P := P) (words := words) (Kc := Kc) (hG := hG) (char := char)
      (D₁ := D₁) (G := G) (hK := hK) (τ := τ) (hτ := hτ) (hr := hr) (hlabel := hlabel) (hsa := hsa) (htw := htw)).symm
      (stateNeutralPin_graded_right P words Kc hG char D₁ G hK hr hlabel))
    (unit_fixed_of_eq (stateNeutralι_adjoint_comp_pin (P := P) (words := words) (Kc := Kc) (hG := hG) (char := char)
      (D₁ := D₁) (G := G) (hK := hK) (τ := τ) (hτ := hτ) (hr := hr) (hlabel := hlabel) (hsa := hsa) (htw := htw)).symm
      (statePalette_unitNeutral P words Kc hG char D₁ G hK hr hlabel))

end Link

end SymPlGH.Evaluation.Ordinary.Palette
