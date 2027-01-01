module

public import SymPlGH.Evaluation.Ordinary.Palette.StateCodeLetters

/-!
# The opened points of the code letter pass every letter and are copied and read one, in the component and in
the palette

Section 13 and Lemmas 17.7, 17.15 and 17.16,
Theorem 17.23. For code opening data of the lifted family
with input `liftFamilyInput`, from the readings of the code maps in the ranges with the extras
(`stateAmbient_letterPass`, `stateAmbient_copy`, `stateAmbient_counit`): the opened points of the code letter pass
the passage of the code past every letter literally in the extended opening, hence in the component and in the
palette with the extras (`stateComponentPoints_letter`, `statePalettePoints_letter`, instances of
`stateComponentPoints_pass` and `statePalettePoints_pass`); they are copied by `stateCodeCopy` and read one by
`stateCodeCounit` in the component with the extras (`stateComponentPoints_copy`, `stateComponentPoints_counit`) and
in the palette with the extras (`statePalettePoints_copy`, `statePalettePoints_counit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Symmetric.CodeOpeningData SymPlGH.CompactOpening
open SymPlGH.Tensor.Opening SymPlGH.ComplexDagger SymPlGH.Evaluation.Structural
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)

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
attribute [local instance] projectionInclMonoidal

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

variable (Kc : CodeOpeningData (liftTypedFamily L P.hdiag P.scale P.frt) (liftFamilyInput P))
  (hG : ∀ A, PassesExtras (Φ := liftTypedFamily L P.hdiag P.scale P.frt) (E := LineExtra P words)
    (t := lineExtraMat P words) ((centralImage Kc.J).obj A))
  (char : letI := (Kc.extensionOfPassing (LineExtra P words) (lineExtraMat P words) hG).openedMonoidal₂
      UnitCharacter (Kc.extensionOfPassing (LineExtra P words) (lineExtraMat P words) hG).openedDagger₂)
  (D₁ : LetterDuals (liftAlph L P.hdiag P.frt))
  (hK : (liftFamilyInput P).code = codePK P.atoms)
  (hcode : LineCodePasses P words)

set_option maxHeartbeats 4000000 in
include hcode in
/-- **The opened points of the code letter pass the passage of the code past every letter literally in the
component with the extras** Lemmas 17.15 and 17.16. -/
theorem stateComponentPoints_letter (y : CompiledLetter L.period) :
    PassLiteral P words (stateComponentReading P words Kc hG char D₁) (stateComponentPoints P words Kc hG char D₁ hK)
      (.letter (some y)) (stateCodePassage P words (.letter (some y))) :=
  stateComponentPoints_pass P words Kc hG char D₁ hK (.letter (some y)) (stateCodePassage P words (.letter (some y)))
    fun j => Extension.readingToOpened₂_wordPass (stateDatum P words Kc hG char).ext (hG Kc.code)
      (extensionOfPassing_codePassage (K := Kc) (E := LineExtra P words) (t := lineExtraMat P words) (hG := hG))
      (codeRange_passesExtras (lineCodeExtras P words hcode)) D₁ (stateDatum P words Kc hG char).char
      (stateAmbientReading P words) (codeRangeIso P words hK) (codeRangeIso_unitary P words hK)
      (.letter (some y)) (stateCodePassage P words (.letter (some y)))
      (stateAmbient_letterPass P words hK (codeRange_passesExtras (lineCodeExtras P words hcode)) y) j

set_option maxHeartbeats 4000000 in
/-- **The opened points of the code letter are copied by the coproduct of the code in the component with the
extras** Section 13. -/
theorem stateComponentPoints_copy :
    CopyPassLiteral P words (stateComponentReading P words Kc hG char D₁)
      (stateComponentPoints P words Kc hG char D₁ hK) := fun i =>
  readingToComponent₂_copy (stateDatum P words Kc hG char) D₁ (stateAmbientReading P words)
    (codeRangeIso P words hK) (codeRangeIso_unitary P words hK) (stateCodeCopy P words)
    (fun j => Extension.readingToOpened₂_copy (stateDatum P words Kc hG char).ext D₁
      (stateDatum P words Kc hG char).char (stateAmbientReading P words) (codeRangeIso P words hK)
      (codeRangeIso_unitary P words hK) (stateCodeCopy P words) (stateAmbient_copy P words hK) j) i

set_option maxHeartbeats 4000000 in
/-- **The opened points of the code letter are read one by the counit of the code in the component with the
extras** Section 13. -/
theorem stateComponentPoints_counit :
    CounitPassLiteral P words (stateComponentReading P words Kc hG char D₁)
      (stateComponentPoints P words Kc hG char D₁ hK) := fun i =>
  readingToComponent₂_counit (stateDatum P words Kc hG char) D₁ (stateAmbientReading P words)
    (codeRangeIso P words hK) (codeRangeIso_unitary P words hK) (stateCodeCounit P words)
    (fun j => Extension.readingToOpened₂_counit (stateDatum P words Kc hG char).ext D₁
      (stateDatum P words Kc hG char).char (stateAmbientReading P words) (codeRangeIso P words hK)
      (codeRangeIso_unitary P words hK) (stateCodeCounit P words) (stateAmbient_counit P words hK) j) i

set_option maxHeartbeats 4000000 in
include hcode in
/-- **The opened points of the code letter pass the passage of the code past every letter literally in the
palette with the extras** (Theorem 13.16 and Lemma 17.16). -/
theorem statePalettePoints_letter (y : CompiledLetter L.period) :
    PassLiteral P words (statePaletteReading P words Kc hG char D₁) (statePalettePoints P words Kc hG char D₁ hK)
      (.letter (some y)) (stateCodePassage P words (.letter (some y))) :=
  statePalettePoints_pass P words Kc hG char D₁ hK (.letter (some y)) (stateCodePassage P words (.letter (some y)))
    (stateComponentPoints_letter P words Kc hG char D₁ hK hcode y)

set_option maxHeartbeats 4000000 in
/-- **The opened points of the code letter are copied by the coproduct of the code in the palette with the
extras.** -/
theorem statePalettePoints_copy :
    CopyPassLiteral P words (statePaletteReading P words Kc hG char D₁)
      (statePalettePoints P words Kc hG char D₁ hK) := by
  unfold CopyPassLiteral statePaletteReading statePalettePoints GeneratedReading.toProjections
  intro i
  exact (stateComponentReading P words Kc hG char D₁).copy_comp
    (projectionIncl (component₂Dagger (stateDatum P words Kc hG char)))
    (projectionIncl_daggerTensor (component₂Dagger (stateDatum P words Kc hG char))).map_adjoint
    (projectionIncl_daggerTensor (component₂Dagger (stateDatum P words Kc hG char))).μ_unitary
    (projectionIncl_daggerTensor (component₂Dagger (stateDatum P words Kc hG char))).ε_unitary
    (fun f h => GeneratedReading.faithful_of_unitDetects
      (stateComponentReading_unitDetects P words Kc hG char D₁) _
      (palette₂_unit_live (stateDatum P words Kc hG char)) f h)
    (stateComponentPoints P words Kc hG char D₁ hK) (stateCodeCopy P words)
    (stateComponentPoints_copy P words Kc hG char D₁ hK) i

set_option maxHeartbeats 4000000 in
/-- **The opened points of the code letter are read one by the counit of the code in the palette with the
extras.** -/
theorem statePalettePoints_counit :
    CounitPassLiteral P words (statePaletteReading P words Kc hG char D₁)
      (statePalettePoints P words Kc hG char D₁ hK) := by
  unfold CounitPassLiteral statePaletteReading statePalettePoints GeneratedReading.toProjections
  intro i
  exact (stateComponentReading P words Kc hG char D₁).counit_comp
    (projectionIncl (component₂Dagger (stateDatum P words Kc hG char)))
    (projectionIncl_daggerTensor (component₂Dagger (stateDatum P words Kc hG char))).map_adjoint
    (projectionIncl_daggerTensor (component₂Dagger (stateDatum P words Kc hG char))).μ_unitary
    (projectionIncl_daggerTensor (component₂Dagger (stateDatum P words Kc hG char))).ε_unitary
    (fun f h => GeneratedReading.faithful_of_unitDetects
      (stateComponentReading_unitDetects P words Kc hG char D₁) _
      (palette₂_unit_live (stateDatum P words Kc hG char)) f h)
    (stateComponentPoints P words Kc hG char D₁ hK) (stateCodeCounit P words)
    (stateComponentPoints_counit P words Kc hG char D₁ hK) i

end SymPlGH.Evaluation.Ordinary.Palette
