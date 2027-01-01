module

public import SymPlGH.Evaluation.Ordinary.Palette.StateCodePass
public import SymPlGH.Evaluation.Ordinary.Palette.StateComponent
public import SymPlGH.Evaluation.Ordinary.Palette.StateOrbitCut
public import SymPlGH.Evaluation.Symmetric.CodeComponentPass

/-!
# The opened points of the code letter in the palette with the extras, and the plain palette at the cut

Lemmas 17.6, 17.7, 17.15 and 17.16 (the central functor from the zero-grade part). Let every sector
of the first opening of the code
of an ordinary sheet pass the extras of the palette, let the typed family pass the pair past the pair by the
cabled four-cycle, and let the code opening input have the code projection `P_K`. The opened points of the
code, carried by the unitary code iso and the code projection to the code letter of the palette, are complete
orthonormal opened points of the code letter in the palette with the extras (`statePalettePoints`).

The opened points pass a passage `g` of the code past a word `Y` literally (`PassLiteral`) in the component with
the extras once they do so in the extended opening (`stateComponentPoints_pass`, from
`readingToComponent₂_wordPass`), and in the palette with the extras once they do so in the component
(`statePalettePoints_pass`, from `GeneratedReading.wordPass_comp`), for every word and every passage. At the
passage of the code past the code they do so in the extended opening (`readingToOpened₂_codePass`): in the ranges
with the extras this passage is the braiding of the code range (`stateAmbient_codePass`), which the opened points
of the first opening pass as every point of a braided category does. So they pass it literally in the component
(`stateComponentPoints_codePass`) and in the palette (`statePalettePoints_codePass`).

For every selected orbit of an opening of the palette with the extras, the regular fibre of the palette at the
pointed cut category over the roster therefore carries the plain palette of Lemma 17.16 once the passage of
the code is natural (`statePaletteCutPlainPalette`).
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

local notation "κ" => (Word.letter (none : PLetter L.period))

variable {Φ : TypedFamily (liftAlph L P.hdiag P.frt)} {Kin : Structural.CodeOpeningInput Φ.passage}
  (Kc : CodeOpeningData Φ Kin)
  (hG : ∀ A, PassesExtras (Φ := Φ) (E := LineExtra P words) (t := lineExtraMat P words)
    ((centralImage Kc.J).obj A))
  (char : letI := (Kc.extensionOfPassing (LineExtra P words) (lineExtraMat P words) hG).openedMonoidal₂
      UnitCharacter (Kc.extensionOfPassing (LineExtra P words) (lineExtraMat P words) hG).openedDagger₂)
  (D₁ : LetterDuals (liftAlph L P.hdiag P.frt))
  (hK : Kin.code = codePK P.atoms)
  (hc : Φ.passage.c pair pair = crossing (liftAlph L P.hdiag P.frt) (codeCross P.tri (codePK P.atoms)) pair pair)

/-- **The opened points of the code letter in the component with the extras.** -/
def stateComponentPoints :
    OpenedPoints (component₂Dagger (stateDatum P words Kc hG char))
      ((stateComponentReading P words Kc hG char D₁).w (.letter none)) (Fintype.card Kc.Point) :=
  componentCodePoints (stateDatum P words Kc hG char) (codeRangeIso P words hK) (codeRangeIso_unitary P words hK)

set_option maxHeartbeats 4000000 in
/-- **A literal passage of the code at the opened points passes to the component with the extras**: for every
word `Y` and every passage `g` of the code past `Y` that the opened points of the code range pass literally in
the extended opening Theorem 13.16 and Lemma 17.16. -/
theorem stateComponentPoints_pass (Y : Word (PLetter L.period))
    (g : (statePalette P words).homSpan (.tensor κ Y) (.tensor Y κ))
    (hg : PassLiteral P words ((stateDatum P words Kc hG char).ext.readingToOpened₂ D₁
        (stateDatum P words Kc hG char).char (stateAmbientReading P words))
      ((stateDatum P words Kc hG char).ext.codePoints₂ (codeRangeIso P words hK) (codeRangeIso_unitary P words hK))
      Y g) :
    PassLiteral P words (stateComponentReading P words Kc hG char D₁) (stateComponentPoints P words Kc hG char D₁ hK)
      Y g := fun i =>
  readingToComponent₂_wordPass (stateDatum P words Kc hG char) D₁ (stateAmbientReading P words)
    (codeRangeIso P words hK) (codeRangeIso_unitary P words hK) Y g hg i

set_option maxHeartbeats 4000000 in
include hc in
/-- The opened points of the code letter pass the passage of the code past the code literally in the
component with the extras. -/
theorem stateComponentPoints_codePass :
    CodePassLiteral P words (stateComponentReading P words Kc hG char D₁)
      (stateComponentPoints P words Kc hG char D₁ hK) :=
  stateComponentPoints_pass P words Kc hG char D₁ hK κ (statePassage P words κ) fun j =>
    Extension.readingToOpened₂_codePass (stateDatum P words Kc hG char).ext D₁ (stateDatum P words Kc hG char).char
      (stateAmbientReading P words) (codeRangeIso P words hK) (codeRangeIso_unitary P words hK)
      (statePassage P words κ) (stateAmbient_codePass P words hK hc) j

/-- **The opened points of the code letter in the palette with the extras** (Theorem 13.16): the opened points
of the code carried to the code letter, complete and orthonormal. -/
def statePalettePoints :
    OpenedPoints (paletteDagger₂ (stateDatum P words Kc hG char))
      ((statePaletteReading P words Kc hG char D₁).w (.letter none)) (Fintype.card Kc.Point) :=
  (stateComponentPoints P words Kc hG char D₁ hK).map
    (projectionIncl (component₂Dagger (stateDatum P words Kc hG char)))
    (projectionIncl_daggerTensor (component₂Dagger (stateDatum P words Kc hG char)))

set_option maxHeartbeats 4000000 in
/-- **A literal passage of the code in the component passes to the palette with the extras**, for every word
`Y` and every passage `g` of the code past `Y` Theorem 13.16 and Lemma 17.16. -/
theorem statePalettePoints_pass (Y : Word (PLetter L.period))
    (g : (statePalette P words).homSpan (.tensor κ Y) (.tensor Y κ))
    (hg : PassLiteral P words (stateComponentReading P words Kc hG char D₁)
      (stateComponentPoints P words Kc hG char D₁ hK) Y g) :
    PassLiteral P words (statePaletteReading P words Kc hG char D₁) (statePalettePoints P words Kc hG char D₁ hK)
      Y g := by
  unfold PassLiteral statePaletteReading statePalettePoints GeneratedReading.toProjections
  intro i
  exact (stateComponentReading P words Kc hG char D₁).wordPass_comp
    (projectionIncl (component₂Dagger (stateDatum P words Kc hG char)))
    (projectionIncl_daggerTensor (component₂Dagger (stateDatum P words Kc hG char))).map_adjoint
    (projectionIncl_daggerTensor (component₂Dagger (stateDatum P words Kc hG char))).μ_unitary
    (projectionIncl_daggerTensor (component₂Dagger (stateDatum P words Kc hG char))).ε_unitary
    (fun f h => GeneratedReading.faithful_of_unitDetects
      (stateComponentReading_unitDetects P words Kc hG char D₁) _
      (palette₂_unit_live (stateDatum P words Kc hG char)) f h)
    (stateComponentPoints P words Kc hG char D₁ hK) Y g hg i

set_option maxHeartbeats 4000000 in
include hc in
/-- **The opened points of the code letter pass the passage of the code past the code literally in the
palette with the extras** Lemmas 17.6, 17.7, 17.15 and 17.16. -/
theorem statePalettePoints_codePass :
    CodePassLiteral P words (statePaletteReading P words Kc hG char D₁)
      (statePalettePoints P words Kc hG char D₁ hK) :=
  statePalettePoints_pass P words Kc hG char D₁ hK κ (statePassage P words κ)
    (stateComponentPoints_codePass P words Kc hG char D₁ hK hc)

end SymPlGH.Evaluation.Ordinary.Palette
