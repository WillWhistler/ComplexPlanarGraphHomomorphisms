module

public import SymPlGH.Evaluation.Ordinary.Palette.StateNeutralSector

/-!
# The special law of the read product on the neutral sector

See Section 17. The range projection of the neutral sector is the included neutral projector
of the strand (`stateNeutralSector_adjoint_comp`), so the read product cut down to it is a coisometry onto it up to
the number of grades (`stateNeutralSector_special`, from `stateNeutralProj_coisometry`).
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


set_option quotPrecheck false in
local notation "ιN" => stateNeutralSector P words Kc hG char D₁ G hsa

/-- **The range projection of the neutral sector is the included neutral projector of the strand.** -/
theorem stateNeutralSector_adjoint_comp :
    (paletteDagger₂ χ).adjoint (ιN) ≫ ιN =
      stateStrandIn P words Kc hG char ≫ (pIχ).map ((toExtComponent χ).map
        ((G.grades.projection 1).app ((toComponent χ).obj Kc.openedStrand))) ≫ stateStrandOut P words Kc hG char := by
  rw [stateNeutralSector_adjoint, stateNeutralSector]
  exact (Category.assoc _ _ _).trans (congrArg (stateStrandIn P words Kc hG char ≫ ·)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ stateStrandOut P words Kc hG char)
      (stateNeutralIncl₂_adjoint_comp hsa))))

/-- **The read product cut down to the neutral sector is a coisometry onto it up to the number of grades**
(Section 17): `|Γ| ((Π ⊗ Π) μ)^* (Π ⊗ Π) μ = Π` for the range projection `Π` of the neutral sector. -/
theorem stateNeutralSector_special :
    ((Fintype.card G.Γ : ℕ) : ℂ) •
        ((paletteDagger₂ χ).adjoint ((((paletteDagger₂ χ).adjoint (ιN) ≫ ιN) ⊗ₘ ((paletteDagger₂ χ).adjoint (ιN) ≫ ιN))
            ≫ mulReadA P words (statePaletteReading P words Kc hG char D₁)) ≫
          ((((paletteDagger₂ χ).adjoint (ιN) ≫ ιN) ⊗ₘ ((paletteDagger₂ χ).adjoint (ιN) ≫ ιN)) ≫
            mulReadA P words (statePaletteReading P words Kc hG char D₁))) =
      (paletteDagger₂ χ).adjoint (ιN) ≫ ιN := by
  rw [stateNeutralSector_adjoint_comp]
  exact stateNeutralProj_coisometry (P := P) (words := words) (Kc := Kc) (hG := hG) (char := char) (G := G) D₁

end SymPlGH.Evaluation.Ordinary.Palette
