module

public import SymPlGH.Evaluation.Ordinary.Palette.StateNeutralSector
public import SymPlGH.Evaluation.Ordinary.Palette.StateVacPin
public import SymPlGH.Evaluation.Ordinary.Palette.StateCodeVacuum
public import SymPlGH.Evaluation.Ordinary.Palette.StateXSource

/-!
# The range of the neutral sector is the read vacuum pin

Lemma 17.15 (`p_0 = e_0` in the opening), Lemma 17.16 (`N = V_0` is projected out by `P_0`), Lemma 17.19 (the
vacuum pin `P_0 = √d ρ(e_0 ⊗ 1)`). The range projection of
the neutral sector of the strand is the read vacuum pin (`stateNeutralSector_adjoint_comp_vacPin`): it is `√d` times
the pin of the grade reader at the neutral point, the read vacuum is the opened point at the vacuum label, and the
vacuum label is the label of the neutral grade. A map of the strand whose host matrix is the vacuum atom is the vacuum
pin (`eq_stateVacPin_of_hostA`).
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
/-- **The range projection of the neutral sector is the read vacuum pin** Lemmas 17.15, 17.16 and 17.19. -/
theorem stateNeutralSector_adjoint_comp_vacPin (hpt : Kin.point = (liftCodeOpeningInput L P.hdiag P.scale P.frt).point)
    (hvac : G.label 1 = Kc.vac) (hd : G.d = P.atoms.d) :
    (paletteDagger₂ χ).adjoint (stateNeutralSector P words Kc hG char D₁ G hsa) ≫
        stateNeutralSector P words Kc hG char D₁ G hsa =
      (statePaletteReading P words Kc hG char D₁).G (stateVacPin P words) := by
  rw [stateNeutralSector_adjoint_comp_pin P words Kc hG char D₁ G hK hr hlabel hsa,
    stateVacPin_read P words (statePaletteReading P words Kc hG char D₁) (statePalettePoints P words Kc hG char D₁ hK)
      (statePalettePoints_vacuum P words Kc hG char D₁ hK hpt),
    gradeIdxOne_eq_vac P words Kc hG char G hlabel hvac, hd]

end SymPlGH.Evaluation.Ordinary.Palette
