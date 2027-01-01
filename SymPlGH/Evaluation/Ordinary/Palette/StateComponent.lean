module

public import SymPlGH.Evaluation.Ordinary.Palette.StatePalette
public import SymPlGH.Evaluation.Ordinary.Palette.LineZeroGrade
public import SymPlGH.Evaluation.Symmetric.ReadingComponent
public import SymPlGH.Evaluation.Symmetric.ComponentOrbitCut
public import SymPlGH.Evaluation.Symmetric.ReadingSteps

/-!
# The palette with field lines on states, read in the component with its extras

Lemma 17.16 (the central functor from the zero-grade part). Let every sector of the first opening of the code of an
ordinary sheet pass the extras of the palette (for a realized code this holds when the code passes the
extras, `CodeRealization.sector_passesExtras`). The extension of the first opening by these extras, with
a unit character of the extended opening, is a component datum (`stateDatum`). The reading of the palette in the ranges with the
extras (`stateAmbientReading`) is read in the component with the extras (`stateComponentReading`), where
every nonzero read map generates the unit (`stateComponentReading_unitDetects`), and in its projection
completion, the palette with the extras (`statePaletteReading`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Symmetric.CodeOpeningData SymPlGH.CompactOpening
open SymPlGH.Tensor.Opening SymPlGH.ComplexDagger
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

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))
  {Φ : TypedFamily (liftAlph L P.hdiag P.frt)} {Kin : Structural.CodeOpeningInput Φ.passage}
  (Kc : CodeOpeningData Φ Kin)
  (hG : ∀ A, PassesExtras (Φ := Φ) (E := LineExtra P words) (t := lineExtraMat P words)
    ((centralImage Kc.J).obj A))

/-- **The component datum of the palette**: the extension of the first opening by the extras of the
palette, with a unit character of the extended opening. -/
def stateDatum
    (char : letI := (Kc.extensionOfPassing (LineExtra P words) (lineExtraMat P words) hG).openedMonoidal₂
      UnitCharacter (Kc.extensionOfPassing (LineExtra P words) (lineExtraMat P words) hG).openedDagger₂) :
    Kc.ComponentDatum :=
  ⟨Kc.extensionOfPassing (LineExtra P words) (lineExtraMat P words) hG, char⟩

variable (char : letI := (Kc.extensionOfPassing (LineExtra P words) (lineExtraMat P words) hG).openedMonoidal₂
      UnitCharacter (Kc.extensionOfPassing (LineExtra P words) (lineExtraMat P words) hG).openedDagger₂)
  (D₁ : LetterDuals (liftAlph L P.hdiag P.frt))

/-- **The palette read in the component with the extras** (Lemma 17.16). -/
def stateComponentReading :
    GeneratedReading (component₂Dagger (stateDatum P words Kc hG char)) (statePalette P words) :=
  readingToComponent₂ (stateDatum P words Kc hG char) D₁ (stateAmbientReading P words)

/-- The component reading of a map is the inclusion of its state palette reading. -/
theorem stateComponentReading_G {X Y : Word (PLetter L.period)} (f : (statePalette P words).homSpan X Y) :
    (stateComponentReading P words Kc hG char D₁).G f =
      (toComponent₂ (stateDatum P words Kc hG char)).map
        ((Extension.ι₂ (stateDatum P words Kc hG char).ext).map ((stateAmbientReading P words).G f)) :=
  rfl

/-- **Every nonzero read map of the palette in the component with the extras generates the unit.** -/
theorem stateComponentReading_unitDetects : (stateComponentReading P words Kc hG char D₁).UnitDetects := by
  intro X Y f hf
  have hu : (stateAmbientReading P words).G f ≠ 0 := by
    intro h
    apply hf
    refine (stateComponentReading_G P words Kc hG char D₁ f).trans ?_
    refine (congrArg (fun u => (toComponent₂ (stateDatum P words Kc hG char)).map
      ((Extension.ι₂ (stateDatum P words Kc hG char).ext).map u)) h).trans ?_
    exact (congrArg (toComponent₂ (stateDatum P words Kc hG char)).map
      ((Extension.ι₂ (stateDatum P words Kc hG char).ext).map_zero _ _)).trans
      ((toComponent₂ (stateDatum P words Kc hG char)).map_zero _ _)
  exact ambient_component₂_unitInIdeal (stateDatum P words Kc hG char) D₁ _ hu

/-- **The palette read in the palette with the extras**, the projection completion of the component. -/
def statePaletteReading :
    GeneratedReading (paletteDagger₂ (stateDatum P words Kc hG char)) (statePalette P words) :=
  (stateComponentReading P words Kc hG char D₁).toProjections
    (stateComponentReading_unitDetects P words Kc hG char D₁) (palette₂_unit_live (stateDatum P words Kc hG char))

/-- The reading of the state palette in the component detects the unit. -/
theorem statePaletteReading_unitDetects :
    (statePaletteReading P words Kc hG char D₁).UnitDetects :=
  (stateComponentReading P words Kc hG char D₁).toProjections_unitDetects
    (stateComponentReading_unitDetects P words Kc hG char D₁) (palette₂_unit_live (stateDatum P words Kc hG char))

end SymPlGH.Evaluation.Ordinary.Palette
