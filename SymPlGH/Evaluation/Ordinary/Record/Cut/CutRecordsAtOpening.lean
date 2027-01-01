module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutRecordsAtCut
public import SymPlGH.Evaluation.Ordinary.Palette.StateNeutralCentre
public import SymPlGH.Evaluation.Ordinary.Palette.StatePaletteCutTags
public import SymPlGH.Evaluation.Ordinary.Palette.StateCutLoopAverage
public import SymPlGH.Evaluation.Ordinary.Palette.StateCutCupClosure
public import SymPlGH.Evaluation.Ordinary.Palette.StatePaletteFusion
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The inputs of the records assembly at the cut of the palette with the extras in the plain case

Theorem 17.23 and Lemmas 17.15, 17.16 and 17.19. At the pointed cut category of a selected orbit of
the labels of the completed second
opening of the palette with field lines on states with the extras, in the plain case (the grade of labels has trivial
kernel), with an even neutral part, a unitary matrix of cup coordinates of its points passing the crossings literally
and a standard read cup of the strand, the inputs of the records assembly at the cut by their producers exist
(`stateNeutralCut_cutRecordAt`): the data of `selCut_cutRecordAt` are the read vacuum at the neutral point, the
scaled pins of the palette, the passages of the opened points of the code, the grade labels of the roster and the
closure of the read cup by the scaled pins.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Symmetric.CodeOpeningData SymPlGH.ComplexDagger
open SymPlGH.CompactOpening SymPlGH.IdempotentCompletion SymPlGH.Tensor.Opening SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Ordinary.Palette (PLetter statePalette statePinA stateCutReading stateCutPoints
  stateCutNeutralPt statePaletteReading statePaletteReading_unitDetects statePalettePoints stateNeutralι
  stateNeutralEven stateNeutralObj stateNeutralEvenMul stateNeutralEvenUnit stateDatum tagGrade
  tagGrade_bijective gradeIdxOne gradeIdxMul stateCodeVacuum LineExtra lineExtraMat)
open OrderedCoordinateMatrix Matrix SymPlGH.Algebra.SuperStar FinSuperStarAlgebra SymPlGH.CopyPartition
open PlanarCounting.Statement SymPlGH.GHStatement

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

/-- A family of idempotents with vanishing products of distinct members multiplies as `if g = g' then p g else 0`. -/
theorem comp_eq_ite_of_idem_orth {C : Type*} [Category C] [Preadditive C] {X : C} {ι : Type*} [DecidableEq ι]
    (p : ι → (X ⟶ X)) (hi : ∀ g, p g ≫ p g = p g) (ho : ∀ g g', g ≠ g' → p g ≫ p g' = 0) (g g' : ι) :
    p g ≫ p g' = if g = g' then p g else 0 := by
  by_cases h : g = g'
  · subst h
    rw [ite_eq_left rfl, hi]
  · rw [ite_eq_right h, ho g g' h]

section Link

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]

open scoped Notation.Pd Notation.Wd

variable {Φ : TypedFamily (liftAlph Lf (Pd).hdiag (Pd).frt)} {Kin : Structural.CodeOpeningInput Φ.passage}
  (Kc : CodeOpeningData Φ Kin)
  (hG : ∀ A, PassesExtras (Φ := Φ) (E := LineExtra Pd Wd) (t := lineExtraMat Pd Wd)
    ((centralImage Kc.J).obj A))
  (char : letI := (Kc.extensionOfPassing (LineExtra Pd Wd) (lineExtraMat Pd Wd) hG).openedMonoidal₂
      UnitCharacter (Kc.extensionOfPassing (LineExtra Pd Wd) (lineExtraMat Pd Wd) hG).openedDagger₂)
  (D₁ : LetterDuals (liftAlph Lf (Pd).hdiag (Pd).frt))

variable (G : Kc.OpenedGrades (stateDatum Pd Wd Kc hG char)) (hK : Kin.code = codePK (Pd).atoms)
  [RigidCategory (UnitPalette (stateDatum Pd Wd Kc hG char))]
  [IsIdempotentComplete (UnitPalette (stateDatum Pd Wd Kc hG char))]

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
attribute [local instance] Palette.paletteOrbitCut_additive Palette.paletteOrbitCut_linear

variable {T' : G.paletteGrades.toStructuralGrading.Balanced}
  {monodromy : ∀ X Y : UnitPalette (stateDatum Pd Wd Kc hG char), (β_ X Y).hom ≫ (β_ Y X).hom =
    ∑ a, ∑ b, T'.phase a b • ((G.paletteGrades.projection a).app X ⊗ₘ (G.paletteGrades.projection b).app Y)}
  (Ssym : SymmetryInput G.paletteGrades T' monodromy)

attribute [local instance] gradeSplitInst1 gradeSplitInst2 gradeSplitInst3 gradeSplitInst4 gradeSplitInst5
  gradeSplitInst6 gradeSplitInst7 gradeSplitInst8 gradeSplitInst9 gradeSplitInst10 gradeSplitInst11

variable {J' : G.paletteGrades.Even T' ⥤ Center (UnitPalette₂ (stateDatum Pd Wd Kc hG char))} [J'.Braided]
  {dE : MonoidalDagger (G.paletteGrades.Even T')}
  (Kf : DaggerFibre dE (paletteDagger₂ (stateDatum Pd Wd Kc hG char)) (centralImage J') Ssym.fib)
  (passageUnitary : ∀ (X : G.paletteGrades.Even T') (Y : UnitPalette₂ (stateDatum Pd Wd Kc hG char)),
    (paletteDagger₂ (stateDatum Pd Wd Kc hG char)).adjoint (centralPassage J' X Y).hom =
      (centralPassage J' X Y).inv)
  (τ : centralImage J' ≅ centralImage (G.paletteGrades.evenCenter T') ⋙
    paletteInclusion (stateDatum Pd Wd Kc hG char)) [NatTrans.IsMonoidal τ.hom]
  (hτ : ∀ X, (paletteDagger₂ (stateDatum Pd Wd Kc hG char)).adjoint (τ.hom.app X) = τ.inv.app X)
  (N : CStarNorm (daggerMonoidalOpened Kf passageUnitary).toComplexDagger) [hN : N.TensorContractive]
  (S : CompletedOrbitSelection (completedProjectionNorm N)
    (InvertibleLabel (Karoubi (Opened (centralImage (G.paletteGrades.evenCenter T')) Ssym.fib))))

variable (hr : Kin.reader = codeReader (Pd).atoms) (hlabel : Function.Surjective G.label)
  (hvac : (statePaletteReading Pd Wd Kc hG char D₁).e₀.inv ≫
      (statePaletteReading Pd Wd Kc hG char D₁).G (stateCodeVacuum Pd Wd) =
    (statePalettePoints Pd Wd Kc hG char D₁ hK).pt (gradeIdxOne (tagGrade_bijective Pd Wd Kc hG char G hlabel)))
  (hscale : Palette.pzScale Pd * ((((Real.sqrt G.d : ℝ) : ℂ))⁻¹) ^ 20 =
    (((Real.sqrt (Fintype.card G.Γ) : ℝ) : ℂ)) * star (((Real.sqrt (Fintype.card G.Γ) : ℝ) : ℂ)))
  (hsa : (Kc.componentDagger (stateDatum Pd Wd Kc hG char)).adjoint ((G.grades.projection 1).app
      ((toComponent (stateDatum Pd Wd Kc hG char)).obj Kc.openedStrand)) =
    (G.grades.projection 1).app ((toComponent (stateDatum Pd Wd Kc hG char)).obj Kc.openedStrand))
  (htw : T'.twist.app (stateNeutralObj Pd Wd Kc hG char G hsa) = 𝟙 _)
  {n : ℕ} (b : Module.Basis (Fin n) ℂ (Ssym.fib.obj (stateNeutralEven hsa htw)))
  (hb : ∀ i j, fibreCap (F := Ssym.fib) (ε_ (stateNeutralEven hsa htw) ((stateNeutralEven hsa htw)ᘁ))
    (Kf.vectors.conjugate (stateNeutralEven hsa htw) (b i)) (b j) = if i = j then 1 else 0)
  (hC : cupCoord (sectorNeutralMulCoord Kf b (stateNeutralEvenMul hsa htw))
      (sectorNeutralUnitCoord Kf b (stateNeutralEvenUnit hsa htw)) *
    (cupCoord (sectorNeutralMulCoord Kf b (stateNeutralEvenMul hsa htw))
      (sectorNeutralUnitCoord Kf b (stateNeutralEvenUnit hsa htw)))ᴴ = 1)
  (Zb : (coordAlgebra (Palette.stateNeutralCut_specialDaggerFrobeniusMatrix Pd Wd Kc hG char D₁ G hK Ssym Kf
    passageUnitary τ hτ N S hr hlabel hsa htw b hb)
    (Palette.stateNeutralCut_unitNorm Pd Wd Kc hG char D₁ G hK Ssym Kf passageUnitary τ hτ N S
      hr hlabel hsa htw b hb hC)).EvenBlocks)
  (hL : ∀ x, S.labels.obj x = (completedProjectionFunctor (daggerMonoidalOpened Kf passageUnitary) N).obj
    ((IdempotentCompletion.liftFunctor (mapOpened (centralImage (G.paletteGrades.evenCenter T'))
      (centralImage J') (paletteInclusion (stateDatum Pd Wd Kc hG char)) τ Ssym.fib)).obj x.obj))
  (hS : StructuralPointedPalette Ssym)
  (plain : ∀ a : InvertibleLabel (Karoubi (Opened (centralImage (G.paletteGrades.evenCenter T')) Ssym.fib)),
    (GradeProjectors.toStructuralGrading (GradeProjectors.karoubi (GradeProjectors.opened
      (GradeProjectors.evenCenter G.paletteGrades T') Ssym.fib G.paletteGrades
      (GradeProjectors.evenCenter_neutral G.paletteGrades T')))).labelGrade
        (openedKaroubiUnit_scalarSimple (GradeProjectors.evenCenter G.paletteGrades T') Ssym.fib) a = 1 → a = 1)
  (squares : ∀ {X Y : (completedProjectionNorm N).Completed} (f : X ⟶ Y),
    ∃ g : X ⟶ X, f ≫ (completedProjectionNorm N).dagger.adjoint f =
      g ≫ (completedProjectionNorm N).dagger.adjoint g)
  (hpair : Φ.duals.pair () = Equiv.refl _)

attribute [local irreducible] paletteInclusion in
include hτ hr hvac hscale hb hC Zb hL hS plain hpair in
/-- **The inputs of the records assembly at the cut of the palette with the extras in the plain
case** (Lemmas 17.27, 17.19 and 17.16): when the grades have the rank of the atoms and the opened points of the code
pass the code maps, the letters, the copies and the counits literally, then with an even neutral part whose points pass
the crossings literally at the cut, a unitary matrix of cup coordinates and a standard read cup of the strand over the
roster, the inputs at the cut by their producers exist (`selCut_cutRecordAt`). -/
theorem stateNeutralCut_cutRecordAt (hd : G.d = (Pd).atoms.d)
    (hKK : Palette.CodePassLiteral Pd Wd (statePaletteReading Pd Wd Kc hG char D₁)
      (statePalettePoints Pd Wd Kc hG char D₁ hK))
    (hlet : ∀ y, Palette.PassLiteral Pd Wd (statePaletteReading Pd Wd Kc hG char D₁)
      (statePalettePoints Pd Wd Kc hG char D₁ hK) (.letter (some y))
      (Palette.stateCodePassage Pd Wd (.letter (some y))))
    (hcopy : Palette.CopyPassLiteral Pd Wd (statePaletteReading Pd Wd Kc hG char D₁)
      (statePalettePoints Pd Wd Kc hG char D₁ hK))
    (hcounit : Palette.CounitPassLiteral Pd Wd (statePaletteReading Pd Wd Kc hG char D₁)
      (statePalettePoints Pd Wd Kc hG char D₁ hK))
    (hpass : Palette.PointsPass (stateCutReading Pd Wd Kf passageUnitary N S (statePaletteReading Pd Wd Kc hG char D₁)
        (statePaletteReading_unitDetects Pd Wd Kc hG char D₁))
      (stateCutNeutralPt Pd Wd Ssym Kf passageUnitary N S (statePaletteReading Pd Wd Kc hG char D₁)
        (statePaletteReading_unitDetects Pd Wd Kc hG char D₁) (stateNeutralι D₁ τ hsa htw) b))
    (hcup : CupStandard (orbitCutRegularFibre S squares (stateCutReading Pd Wd Kf passageUnitary N S
      (statePaletteReading Pd Wd Kc hG char D₁) (statePaletteReading_unitDetects Pd Wd Kc hG char D₁)))
        (Palette.stateCupA Pd Wd)) :
    Nonempty (CutRecordAt.{0, 0} Lf hdiag scale frt hr₀ hrh₀ hW₀) := by
  let := Palette.stateCutAction Pd Wd Kc hG char G Ssym Kf passageUnitary N S hS plain squares
  have hpin := Palette.stateNeutralι_adjoint_comp_pin (P := Pd) (words := Wd) (Kc := Kc) (hG := hG) (char := char)
    (D₁ := D₁) (G := G) (hK := hK) (τ := τ) (hτ := hτ) (hr := hr) (hlabel := hlabel) (hsa := hsa) (htw := htw)
  have hgrL := graded_of_eq hpin.symm (Palette.stateNeutralPin_graded Pd Wd Kc hG char D₁ G hK hr hlabel)
  have hgrR := Palette.graded_right_of_eq _ hpin.symm
    (Palette.stateNeutralPin_graded_right Pd Wd Kc hG char D₁ G hK hr hlabel)
  have hηP := unit_fixed_of_eq hpin.symm
    (Palette.statePalette_unitNeutral Pd Wd Kc hG char D₁ G hK hr hlabel)
  have hs₀r := Palette.star_sqrt_grades_d Pd Wd Kc hG char G
  have hs₀d : ((Real.sqrt G.d : ℝ) : ℂ) = ((Real.sqrt (Pd).atoms.d : ℝ) : ℂ) := by
    rw [hd]
  have hcomp₀ := comp_eq_ite_of_idem_orth _
    (fun g => Palette.statePalette_pinA_idem Pd Wd Kc hG char D₁ hK G hr hlabel g)
    (fun g g' h => Palette.statePalette_pinA_orth Pd Wd Kc hG char D₁ hK G hr hlabel g g' h)
  have hc : (((Real.sqrt G.d : ℝ) : ℂ) * (Fintype.card G.Γ : ℂ))⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero (Palette.sqrt_grades_d_ne_zero Pd Wd Kc hG char G)
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
  have hca : (((Real.sqrt G.d : ℝ) : ℂ) * (Fintype.card G.Γ : ℂ))⁻¹ ∈
      SymPlGH.Evaluation.Odd.Overlap.ShiftClock.algNum :=
    inv_mem (mul_mem (Palette.sqrtNat_mem_algNum _) (natCast_mem_algNum _))
  have e1 := Palette.stateNeutralι_comp_adjoint D₁ τ hτ hsa htw
  have e2 := Palette.sqrt_grades_d_ne_zero Pd Wd Kc hG char G
  have e3 := Palette.stateNeutralι_mulReadA D₁ τ hτ hsa htw
  have e4 := Palette.stateNeutralι_unitReadA D₁ τ hτ hsa htw
  have e5 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hC
  have e6 := Palette.statePalette_gradedMulR Pd Wd Kc hG char D₁ G hK hr hlabel
  have e7 := Palette.statePalette_unitNeutral Pd Wd Kc hG char D₁ G hK hr hlabel
  have e8 := Palette.statePalette_pinA_total Pd Wd Kc hG char D₁ hK G hr hlabel
  have e9 := Palette.statePalette_pinA_adj Pd Wd Kc hG char D₁ hK G hr hlabel
  have e10 := Palette.statePalette_addPassLiteral Pd Wd Kc hG char D₁ G hK hr hlabel (hlet .even)
  have e15 := Palette.stateCut_tagLabel_bijective Pd Wd Kc hG char G Ssym hS plain hlabel
  have e16 := fun t => Palette.orbitRosterPointed_labelSupport Kf passageUnitary N S squares
    (Palette.statePaletteCut_gradeLabel Pd Wd Kc hG char D₁ hK G Ssym Kf passageUnitary τ N S hr hL hS plain
      hlabel squares t)
  have e17 := Palette.statePalette_cupClosure Pd Wd Kc hG char D₁ G hK hr hlabel hpair
  have hb' := tagGrade_bijective Pd Wd Kc hG char G hlabel
  have e18 := fun t a => (rosterAction_smul S squares (gradeLabelOf Ssym hS) (gradeLabelOf_mul Ssym hS plain)
    (tagGrade Pd Wd Kc hG char G hlabel t) a).symm
  exact selCut_cutRecordAt Ssym Kf passageUnitary N S (statePaletteReading Pd Wd Kc hG char D₁)
    (statePaletteReading_unitDetects Pd Wd Kc hG char D₁) (statePalettePoints Pd Wd Kc hG char D₁ hK) squares
    (stateNeutralι D₁ τ hsa htw) b hb e1 hvac e2 hs₀r hpin (stateNeutralEvenMul hsa htw) e3
    (stateNeutralEvenUnit hsa htw) e4 e5 _ _ Zb hscale hpass rfl (Palette.sqrt_card_grades_ne_zero (G := G)) hs₀d
    hgrL hgrR hηP e6 (Palette.gradeIdxMul_one_left hb') (Palette.gradeIdxMul_one_right hb')
    (Palette.gradeIdxMul_comm hb') (Palette.gradeIdxMul_assoc hb')
    (fun g h k e => Palette.gradeIdxMul_right_cancel hb' k e) e7 hcomp₀ e8 e9 hc hca e10 hKK hlet hcopy hcounit
    (fun t => gradeLabelOf Ssym hS (tagGrade Pd Wd Kc hG char G hlabel t)) e15 e16
    (tagGrade Pd Wd Kc hG char G hlabel) hb' e18 (Palette.gradeIdxMul_apply hb')
    (Palette.gradeIdxOne_apply hb') hcup (Nat.cast_ne_zero.mpr G.d_pos.ne') e17

end Link

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
