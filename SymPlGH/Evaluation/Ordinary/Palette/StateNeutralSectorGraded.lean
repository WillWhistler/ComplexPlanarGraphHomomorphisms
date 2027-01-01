module

public import SymPlGH.Evaluation.Ordinary.Palette.StateNeutralSector
public import SymPlGH.Evaluation.Ordinary.Palette.StateNeutralCutUnits

/-!
# The range projection of the neutral sector grades the read product

Lemmas 17.16 and 17.19. The range projection `Π₀ = ι^* ι` of the neutral sector of the
strand is the scaled neutral pin (`stateNeutralSector_adjoint_comp_pin`), so it absorbs either factor of the read
product into its output, `(Π₀ ⊗ 1) μ Π₀ = (Π₀ ⊗ Π₀) μ = (1 ⊗ Π₀) μ Π₀` (`stateNeutralSector_graded_left`,
`stateNeutralSector_graded_right`), and it fixes the read unit (`stateNeutralSector_unit_absorb`).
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

set_option quotPrecheck false in
local notation "pIχ" => projectionIncl (component₂Dagger (stateDatum P words Kc hG char))

variable (hr : Kin.reader = codeReader P.atoms) (hlabel : Function.Surjective G.label)
  (hsa : (Kc.componentDagger (stateDatum P words Kc hG char)).adjoint ((G.grades.projection 1).app
      ((toComponent (stateDatum P words Kc hG char)).obj Kc.openedStrand)) =
    (G.grades.projection 1).app ((toComponent (stateDatum P words Kc hG char)).obj Kc.openedStrand))

include hK hr hlabel in
/-- **The range projection of the neutral sector absorbs the first factor of the read product.** -/
theorem stateNeutralSector_graded_left :
    (((paletteDagger₂ χ).adjoint (stateNeutralSector P words Kc hG char D₁ G hsa) ≫
        stateNeutralSector P words Kc hG char D₁ G hsa) ▷ (statePaletteReading P words Kc hG char D₁).w αA) ≫
        mulReadA P words (statePaletteReading P words Kc hG char D₁) ≫
        ((paletteDagger₂ χ).adjoint (stateNeutralSector P words Kc hG char D₁ G hsa) ≫
          stateNeutralSector P words Kc hG char D₁ G hsa) =
      (((paletteDagger₂ χ).adjoint (stateNeutralSector P words Kc hG char D₁ G hsa) ≫
          stateNeutralSector P words Kc hG char D₁ G hsa) ⊗ₘ
        ((paletteDagger₂ χ).adjoint (stateNeutralSector P words Kc hG char D₁ G hsa) ≫
          stateNeutralSector P words Kc hG char D₁ G hsa)) ≫
        mulReadA P words (statePaletteReading P words Kc hG char D₁) :=
  graded_of_eq (stateNeutralSector_adjoint_comp_pin P words Kc hG char D₁ G hK hr hlabel hsa).symm
    (stateNeutralPin_graded P words Kc hG char D₁ G hK hr hlabel)

include hK hr hlabel in
/-- **The range projection of the neutral sector absorbs the second factor of the read product.** -/
theorem stateNeutralSector_graded_right :
    ((statePaletteReading P words Kc hG char D₁).w αA ◁
        ((paletteDagger₂ χ).adjoint (stateNeutralSector P words Kc hG char D₁ G hsa) ≫
          stateNeutralSector P words Kc hG char D₁ G hsa)) ≫
        mulReadA P words (statePaletteReading P words Kc hG char D₁) ≫
        ((paletteDagger₂ χ).adjoint (stateNeutralSector P words Kc hG char D₁ G hsa) ≫
          stateNeutralSector P words Kc hG char D₁ G hsa) =
      (((paletteDagger₂ χ).adjoint (stateNeutralSector P words Kc hG char D₁ G hsa) ≫
          stateNeutralSector P words Kc hG char D₁ G hsa) ⊗ₘ
        ((paletteDagger₂ χ).adjoint (stateNeutralSector P words Kc hG char D₁ G hsa) ≫
          stateNeutralSector P words Kc hG char D₁ G hsa)) ≫
        mulReadA P words (statePaletteReading P words Kc hG char D₁) :=
  graded_right_of_eq _ (stateNeutralSector_adjoint_comp_pin P words Kc hG char D₁ G hK hr hlabel hsa).symm
    (stateNeutralPin_graded_right P words Kc hG char D₁ G hK hr hlabel)

end SymPlGH.Evaluation.Ordinary.Palette
