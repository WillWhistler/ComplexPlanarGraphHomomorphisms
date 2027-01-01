module

public import SymPlGH.Evaluation.Ordinary.Palette.StateNeutralPoints
public import SymPlGH.Evaluation.Symmetric.SectorNeutralCut

/-!
# The coordinate algebra of the neutral part at the pointed cut category

Lemmas 17.16 and 17.19. The neutral grade projector of the strand absorbs the
first factor of the read product into its output (`stateNeutralPin_graded`), and the range projection of the neutral
sector is the scaled pin of the grade reader at the neutral point (`stateNeutralι_adjoint_comp_pin`). With the
identifications and (4′) of `StateNeutralPoints`, the opened points of the neutral part at the pointed cut
category carry the read product of the strand, cut down by the neutral projector and scaled by the square root of the
number of grades, and the read unit, scaled inversely, as a special dagger Frobenius matrix algebra
(`stateNeutralCut_specialDaggerFrobeniusMatrix`).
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

/-! ## The neutral pin in the palette with the extras -/

section Pin

variable (hr : Kin.reader = codeReader P.atoms) (hlabel : Function.Surjective G.label)

include hr in
/-- **The neutral pin absorbs the first factor of the read product into its output**:
`(P̂₀ ⊗ 1) μ P̂₀ = (P̂₀ ⊗ P̂₀) μ` for the scaled pin `P̂₀` of the grade reader at the neutral point. -/
theorem stateNeutralPin_graded :
    (((((Real.sqrt G.d : ℝ) : ℂ)) • statePinA P words (statePaletteReading P words Kc hG char D₁)
        (statePalettePoints P words Kc hG char D₁ hK) (gradeIdxOne (tagGrade_bijective P words Kc hG char G hlabel))) ▷
          (statePaletteReading P words Kc hG char D₁).w αA) ≫
        mulReadA P words (statePaletteReading P words Kc hG char D₁) ≫
        ((((Real.sqrt G.d : ℝ) : ℂ)) • statePinA P words (statePaletteReading P words Kc hG char D₁)
          (statePalettePoints P words Kc hG char D₁ hK)
          (gradeIdxOne (tagGrade_bijective P words Kc hG char G hlabel))) =
      (((((Real.sqrt G.d : ℝ) : ℂ)) • statePinA P words (statePaletteReading P words Kc hG char D₁)
          (statePalettePoints P words Kc hG char D₁ hK) (gradeIdxOne (tagGrade_bijective P words Kc hG char G hlabel)))
          ⊗ₘ ((((Real.sqrt G.d : ℝ) : ℂ)) • statePinA P words (statePaletteReading P words Kc hG char D₁)
          (statePalettePoints P words Kc hG char D₁ hK) (gradeIdxOne (tagGrade_bijective P words Kc hG char G hlabel))))
        ≫ mulReadA P words (statePaletteReading P words Kc hG char D₁) :=
  neutral_absorb_of_graded (mulReadA P words (statePaletteReading P words Kc hG char D₁))
    (fun t => (((Real.sqrt G.d : ℝ) : ℂ)) • statePinA P words (statePaletteReading P words Kc hG char D₁)
      (statePalettePoints P words Kc hG char D₁ hK) t)
    (gradeIdxMul (tagGrade_bijective P words Kc hG char G hlabel))
    (gradeIdxOne (tagGrade_bijective P words Kc hG char G hlabel))
    (statePalette_gradedMulR P words Kc hG char D₁ G hK hr hlabel)
    (gradeIdxMul_one_left (tagGrade_bijective P words Kc hG char G hlabel))
    (statePalette_pinA_orth P words Kc hG char D₁ hK G hr hlabel)
    (statePalette_pinA_total P words Kc hG char D₁ hK G hr hlabel)

end Pin

/-! ## The coordinate algebra at the pointed cut category -/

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

include hτ hr in
/-- **The range projection of the neutral sector is the neutral pin.** -/
theorem stateNeutralι_adjoint_comp_pin :
    (paletteDagger₂ χ).adjoint (stateNeutralι D₁ τ hsa htw) ≫ stateNeutralι D₁ τ hsa htw =
      (((Real.sqrt G.d : ℝ) : ℂ)) • statePinA P words (statePaletteReading P words Kc hG char D₁)
        (statePalettePoints P words Kc hG char D₁ hK) (gradeIdxOne (tagGrade_bijective P words Kc hG char G hlabel)) :=
  (stateNeutralι_adjoint_comp D₁ τ hτ hsa htw).trans
    ((congrArg (fun g => stateStrandIn P words Kc hG char ≫ (projectionIncl (component₂Dagger χ)).map
        ((toExtComponent χ).map ((G.grades.projection g).app ((toComponent χ).obj Kc.openedStrand))) ≫
        stateStrandOut P words Kc hG char)
      (gradeIdxOne_apply (tagGrade_bijective P words Kc hG char G hlabel)).symm).trans
      (statePalette_pinA_incl P words Kc hG char D₁ G hK hr hlabel
        (gradeIdxOne (tagGrade_bijective P words Kc hG char G hlabel))).symm)

set_option maxHeartbeats 500000 in
include D₁ hK passageUnitary hτ N S hr hlabel in
/-- **The coordinate algebra of the neutral part at the pointed cut category** (Lemma 17.19): on the opened points of
the neutral sector for a basis `b` of the fibre of the neutral part orthonormal for the cap, the read product of the
strand cut down by the neutral projector and scaled by `√s` (`s` the number of grades), and the read unit scaled by
`√s⁻¹`, have the coordinates of a special dagger Frobenius matrix algebra. -/
theorem stateNeutralCut_specialDaggerFrobeniusMatrix {n : ℕ}
    (b : Module.Basis (Fin n) ℂ (Ssym.fib.obj (stateNeutralEven hsa htw)))
    (hb : ∀ i j, fibreCap (F := Ssym.fib) (ε_ (stateNeutralEven hsa htw) ((stateNeutralEven hsa htw)ᘁ))
      (Kf.vectors.conjugate (stateNeutralEven hsa htw) (b i)) (b j) = if i = j then 1 else 0) :
    SpecialDaggerFrobeniusMatrix
      ((((Real.sqrt (Fintype.card G.Γ) : ℝ) : ℂ)) • sectorNeutralMulCoord Kf b (stateNeutralEvenMul hsa htw))
      (colOf ((((Real.sqrt (Fintype.card G.Γ) : ℝ) : ℂ))⁻¹ •
        sectorNeutralUnitCoord Kf b (stateNeutralEvenUnit hsa htw))) 1 := by
  have hpin := stateNeutralι_adjoint_comp_pin (P := P) (words := words) (Kc := Kc) (hG := hG) (char := char)
    (D₁ := D₁) (G := G) (hK := hK) (τ := τ) (hτ := hτ) (hr := hr) (hlabel := hlabel) (hsa := hsa) (htw := htw)
  have hgr := graded_of_eq hpin.symm (stateNeutralPin_graded P words Kc hG char D₁ G hK hr hlabel)
  have hηP := unit_fixed_of_eq hpin.symm (statePalette_unitNeutral P words Kc hG char D₁ G hK hr hlabel)
  have hco := coisometry_of_eq (paletteDagger₂ χ) (stateNeutralι_adjoint_comp D₁ τ hτ hsa htw).symm
    (stateNeutralProj_coisometry D₁ (G := G))
  have hcard : (0 : ℝ) < Fintype.card G.Γ := Nat.cast_pos.mpr Fintype.card_pos
  have hs : (((Real.sqrt (Fintype.card G.Γ) : ℝ) : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hcard)
  have hsc : (((Real.sqrt (Fintype.card G.Γ) : ℝ) : ℂ)) * star (((Real.sqrt (Fintype.card G.Γ) : ℝ) : ℂ)) =
      ((Fintype.card G.Γ : ℕ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hcard.le]
    norm_cast
  exact sectorNeutral_specialDaggerFrobeniusMatrix_of_cut Kf passageUnitary N S (stateNeutralι D₁ τ hsa htw) b hb
    (mulReadA P words (statePaletteReading P words Kc hG char D₁))
    (unitReadA P words (statePaletteReading P words Kc hG char D₁))
    (stateNeutralι_comp_adjoint D₁ τ hτ hsa htw) (stateNeutralEvenMul hsa htw) (stateNeutralEvenUnit hsa htw)
    (stateNeutralι_mulReadA D₁ τ hτ hsa htw) (stateNeutralι_unitReadA D₁ τ hτ hsa htw) hgr hηP hco hs hsc
    (mulReadA P words (stateCutReading P words Kf passageUnitary N S (statePaletteReading P words Kc hG char D₁)
      (statePaletteReading_unitDetects P words Kc hG char D₁)))
    (stateCut_mulReadA P words Ssym Kf passageUnitary N S (statePaletteReading P words Kc hG char D₁)
      (statePaletteReading_unitDetects P words Kc hG char D₁))
    (unitReadA P words (stateCutReading P words Kf passageUnitary N S (statePaletteReading P words Kc hG char D₁)
      (statePaletteReading_unitDetects P words Kc hG char D₁)))
    (stateCut_unitReadA P words Ssym Kf passageUnitary N S (statePaletteReading P words Kc hG char D₁)
      (statePaletteReading_unitDetects P words Kc hG char D₁))
    (mulReadA_assoc P words (stateCutReading P words Kf passageUnitary N S
      (statePaletteReading P words Kc hG char D₁) (statePaletteReading_unitDetects P words Kc hG char D₁)))
    (unitReadA_mul P words (stateCutReading P words Kf passageUnitary N S
      (statePaletteReading P words Kc hG char D₁) (statePaletteReading_unitDetects P words Kc hG char D₁)))
    (mulReadA_unit P words (stateCutReading P words Kf passageUnitary N S
      (statePaletteReading P words Kc hG char D₁) (statePaletteReading_unitDetects P words Kc hG char D₁)))
    (mulReadA_frobenius P words (stateCutReading P words Kf passageUnitary N S
      (statePaletteReading P words Kc hG char D₁) (statePaletteReading_unitDetects P words Kc hG char D₁)))

end Link

end SymPlGH.Evaluation.Ordinary.Palette
