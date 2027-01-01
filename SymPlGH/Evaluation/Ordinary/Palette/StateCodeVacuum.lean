module

public import SymPlGH.Evaluation.Symmetric.CodeVacuumPoints
public import SymPlGH.Evaluation.Ordinary.Palette.StateCodeLetters
public import SymPlGH.Evaluation.Ordinary.Palette.StateRecordPalette
public import SymPlGH.Evaluation.Ordinary.Palette.StatePaletteCentre

/-!
# The vacuum of the code letter at the opened points of the palette with the extras

Theorem 13.16 and Lemma 17.16,
Lemma 17.19 (the vacuum pin `P_0 = √d ρ(e_0 ⊗ 1)`). For code opening data whose input
has the code projection `P_K` and the vacuum `e_0` of the lifted input, the vacuum of the code letter reads in the
ranges with the extras as the vacuum point of the code range carried along the code projection
(`stateAmbient_vacuum`). So the read vacuum is the opened point at the vacuum label in the component with the
extras (`stateComponentPoints_vacuum`) and in the palette with the extras (`statePalettePoints_vacuum`). When the
vacuum label is the label of the neutral grade, it is the neutral index of the opened points
(`gradeIdxOne_eq_vac`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Symmetric.CodeOpeningData SymPlGH.CompactOpening
open SymPlGH.Tensor.Opening SymPlGH.ComplexDagger SymPlGH.Evaluation.Structural
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open scoped Matrix Kronecker

section Matrices

variable {α δ : Type} [Fintype α] [Fintype δ] [DecidableEq α] [DecidableEq δ]

/-- The reading of the vacuum of the code letter and the vacuum point carried along the code projection: both are
`P_K e_0`. -/
theorem vacuum_read (c : Matrix α δ ℂ) (p p' : Matrix α Unit ℂ) (h : p' = p) :
    c * (cᴴ * p * (1 : Matrix Unit Unit ℂ)) * (1 : Matrix Unit Unit ℂ)ᴴ =
      c * cᴴ * p' * (1 : Matrix Unit Unit ℂ) *
        ((1 : Matrix Unit Unit ℂ) * ((1 : Matrix Unit Unit ℂ) * (1 : Matrix Unit Unit ℂ)ᴴ)) := by
  subst h
  simp only [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.mul_assoc]

end Matrices

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

local notation "Kl" => liftCodeOpeningInput L P.hdiag P.scale P.frt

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

variable {Φ : TypedFamily (liftAlph L P.hdiag P.frt)} {Kin : Structural.CodeOpeningInput Φ.passage}

/-- **The vacuum of the code letter reads as the vacuum point of the code range** carried along the code
projection, in the ranges with the extras, for an input with the code projection `P_K` and the vacuum of the lifted
input. -/
theorem stateAmbient_vacuum (hK : Kin.code = codePK P.atoms) (hpt : Kin.point = (Kl).point) :
    (stateAmbientReading P words).G (stateCodeVacuum P words) =
      (stateAmbientReading P words).e₀.hom ≫ extCodePointAlong (codeRangeIso (Φ := Φ) P words hK) := by
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  apply Obj.read_injective
  exact vacuum_read (codeIso P.atoms) (Kl).point Kin.point hpt

variable (Kc : CodeOpeningData Φ Kin)
  (hG : ∀ A, PassesExtras (Φ := Φ) (E := LineExtra P words) (t := lineExtraMat P words)
    ((centralImage Kc.J).obj A))
  (char : letI := (Kc.extensionOfPassing (LineExtra P words) (lineExtraMat P words) hG).openedMonoidal₂
      UnitCharacter (Kc.extensionOfPassing (LineExtra P words) (lineExtraMat P words) hG).openedDagger₂)
  (D₁ : LetterDuals (liftAlph L P.hdiag P.frt))
  (hK : Kin.code = codePK P.atoms)

set_option maxHeartbeats 300000 in
/-- **The read vacuum is the opened point at the vacuum label in the component with the extras** (Theorem 13.16). -/
theorem stateComponentPoints_vacuum (hpt : Kin.point = (Kl).point) :
    (stateComponentReading P words Kc hG char D₁).e₀.inv ≫
        (stateComponentReading P words Kc hG char D₁).G (stateCodeVacuum P words) =
      (stateComponentPoints P words Kc hG char D₁ hK).pt (Fintype.equivFin Kc.Point Kc.vac) :=
  readingToComponent₂_vacuum (stateDatum P words Kc hG char) D₁ (stateAmbientReading P words)
    (codeRangeIso P words hK) (codeRangeIso_unitary P words hK) (stateCodeVacuum P words)
    (Extension.readingToOpened₂_vacuum (stateDatum P words Kc hG char).ext D₁ (stateDatum P words Kc hG char).char
      (stateAmbientReading P words) (codeRangeIso P words hK) (codeRangeIso_unitary P words hK)
      (stateCodeVacuum P words) (stateAmbient_vacuum P words hK hpt))

/-- **The read vacuum is the opened point at the vacuum label in the palette with the extras** (Theorem 13.16). -/
theorem statePalettePoints_vacuum (hpt : Kin.point = (Kl).point) :
    (statePaletteReading P words Kc hG char D₁).e₀.inv ≫
        (statePaletteReading P words Kc hG char D₁).G (stateCodeVacuum P words) =
      (statePalettePoints P words Kc hG char D₁ hK).pt (Fintype.equivFin Kc.Point Kc.vac) := by
  unfold statePaletteReading statePalettePoints GeneratedReading.toProjections
  exact (stateComponentReading P words Kc hG char D₁).vacuum_comp
    (projectionIncl (component₂Dagger (stateDatum P words Kc hG char)))
    (projectionIncl_daggerTensor (component₂Dagger (stateDatum P words Kc hG char))).map_adjoint
    (projectionIncl_daggerTensor (component₂Dagger (stateDatum P words Kc hG char))).μ_unitary
    (projectionIncl_daggerTensor (component₂Dagger (stateDatum P words Kc hG char))).ε_unitary
    (fun f h => GeneratedReading.faithful_of_unitDetects
      (stateComponentReading_unitDetects P words Kc hG char D₁) _
      (palette₂_unit_live (stateDatum P words Kc hG char)) f h)
    (stateComponentPoints P words Kc hG char D₁ hK) (stateCodeVacuum P words) _
    (stateComponentPoints_vacuum P words Kc hG char D₁ hK hpt)

section Grades

variable [RigidCategory (UnitPalette (stateDatum P words Kc hG char))]
  [IsIdempotentComplete (UnitPalette (stateDatum P words Kc hG char))]
  (G : Kc.OpenedGrades (stateDatum P words Kc hG char))

attribute [local instance] OpenedGrades.group OpenedGrades.fintype OpenedGrades.decEq

/-- **The vacuum label is the neutral index of the opened points** when it is the label of the neutral grade. -/
theorem gradeIdxOne_eq_vac (hlabel : Function.Surjective G.label) (hvac : G.label 1 = Kc.vac) :
    gradeIdxOne (tagGrade_bijective P words Kc hG char G hlabel) = Fintype.equivFin Kc.Point Kc.vac := by
  apply (tagGrade_bijective P words Kc hG char G hlabel).1
  rw [gradeIdxOne_apply (tagGrade_bijective P words Kc hG char G hlabel), eq_comm, tagGrade_eq_iff,
    Equiv.symm_apply_apply, hvac]

end Grades

end SymPlGH.Evaluation.Ordinary.Palette
