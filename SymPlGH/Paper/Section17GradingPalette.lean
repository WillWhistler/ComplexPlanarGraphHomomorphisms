module

public import SymPlGH.Evaluation.Ordinary.Palette.StatePaletteAddPass
public import SymPlGH.Paper.Section17GradingCut

/-!
# Lemma 17.15(a) for the palette with the extras, as a scaled coisometry family

The scaled pins of the grade reader of the palette with field lines on states with the extras are a scaled coisometry
for the product of the strand (`statePalette_coisometryR`), in the form `CoisometryFamily` of Lemma 17.15(a)
(`statePalette_coisometryFamily`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17

open SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Symmetric.CodeOpeningData SymPlGH.CompactOpening
open SymPlGH.Tensor.Opening SymPlGH.ComplexDagger SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open scoped Matrix Kronecker

/-! ## Products of points along a monoidal functor -/

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

section PaletteGroupLaw

variable {Φ : TypedFamily (liftAlph L P.hdiag P.frt)} {Kin : SymPlGH.Evaluation.Structural.CodeOpeningInput Φ.passage}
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

set_option quotPrecheck false in
local notation "Rχ" => statePaletteReading P words Kc hG char D₁

variable (G : Kc.OpenedGrades (stateDatum P words Kc hG char)) (hK : Kin.code = codePK P.atoms)
  [RigidCategory (UnitPalette (stateDatum P words Kc hG char))]
  [IsIdempotentComplete (UnitPalette (stateDatum P words Kc hG char))]

set_option maxHeartbeats 1000000 in
/-- **Lemma 17.15(a) for the palette with the extras**: the scaled pins of the grade reader are a scaled coisometry for
the product of the strand, the indices multiplying as the grades of the points. -/
theorem statePalette_coisometryFamily (hr : Kin.reader = codeReader P.atoms) (hlabel : Function.Surjective G.label) :
    CoisometryFamily P words (Rχ)
      (fun t => (((Real.sqrt G.d : ℝ) : ℂ)) • statePinA P words (Rχ) (statePalettePoints P words Kc hG char D₁ hK) t)
      (Fintype.card G.Γ : ℂ) (gradeIdxMul (tagGrade_bijective P words Kc hG char G hlabel)) :=
  statePalette_coisometryR P words Kc hG char D₁ G hK hr hlabel

end PaletteGroupLaw

end SymPlGH.Paper.Section17
