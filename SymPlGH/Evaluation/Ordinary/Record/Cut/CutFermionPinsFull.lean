module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionPins
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The grade pins at the pointed cut category over the full subcategory of the even grades

See Lemmas 17.27, 17.19 and 17.16.
The grade pins and the passages at the pointed cut category (`stateCut_fermionCutPins_of`,
`stateCut_fermionCutPins`) with the dagger fibre over the full subcategory of the even grades with its restricted
dagger (`stateCut_fermionCutPins_of_full`, `stateCut_fermionCutPins_full`), the form of the fibre in the statements
of the records assembly.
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


section Finite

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
attribute [local instance] openedOrbitCutMonoidal openedOrbitCut_additive openedOrbitCut_linear

variable {C : Type} {cC : Category.{0} C} {pC : Preadditive C} {lC : Linear ℂ C} {mC : MonoidalCategory C}
  {mpC : MonoidalPreadditive C} {mlC : MonoidalLinear ℂ C} {paletteDagger : MonoidalDagger C}
variable {E : Type} {cE : Category.{0} E} {mE : MonoidalCategory E} {bE : BraidedCategory E} {pE : Preadditive E}
  {lE : Linear ℂ E} [RightRigidCategory E] {dE : MonoidalDagger E}
  {J' : E ⥤ Center C} {bJ : J'.Braided} {F : E ⥤ ModuleCat.{0} ℂ} {bF : F.LaxBraided}
  (Kf : DaggerFibre dE paletteDagger (centralImage J') F)
  (passageUnitary : ∀ (X : E) (Y : C), paletteDagger.adjoint (centralPassage J' X Y).hom =
    (centralPassage J' X Y).inv)
  (N : CStarNorm (daggerMonoidalOpened Kf passageUnitary).toComplexDagger) [N.TensorContractive]
  {Ab : Type} [_root_.Group Ab] (S : CompletedOrbitSelection (completedProjectionNorm N) Ab)

/-- **The Hom spaces of the pointed cut category of a selected orbit are finite-dimensional** (Lemma 17.16), over
any dagger fibre (`orbitCut_pointedLabels`). -/
theorem orbitCut_finiteHomsAtFibre
    (squares : ∀ {X Y : (completedProjectionNorm N).Completed} (f : X ⟶ Y),
      ∃ g : X ⟶ X, f ≫ (completedProjectionNorm N).dagger.adjoint f =
        g ≫ (completedProjectionNorm N).dagger.adjoint g) :
    Palette.FiniteHomsAt (orbitCutDagger (completedProjectionNorm N) S.dagger S.dagger_eq S.labels.obj
      S.labels.inverse S.labels.unitIso S.labels.tensorIso S.point) := by
  haveI := S.finiteLabels
  haveI := S.resolves
  exact (orbitCut_pointedLabels (completedProjectionNorm N) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point squares).1

end Finite

section Transfer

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
attribute [local instance] openedOrbitCutMonoidal openedOrbitCut_additive openedOrbitCut_linear

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]

open scoped Notation.PDt_PWt

variable {C : Type} {cC : Category.{0} C} {mC : MonoidalCategory C} {bC : BraidedCategory C}
  {pC : Preadditive C} {lC : Linear ℂ C} {mpC : MonoidalPreadditive C} {mlC : MonoidalLinear ℂ C}
  [RigidCategory C] [IsIdempotentComplete C]
  {Γ : Type} {gΓ : CommGroup Γ} {fΓ : Fintype Γ} {Gp : GradeProjectors C Γ} {T : Gp.toStructuralGrading.Balanced}
  {monodromy : ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom =
    ∑ a, ∑ b, T.phase a b • ((Gp.projection a).app X ⊗ₘ (Gp.projection b).app Y)}
  (Ssym : SymmetryInput Gp T monodromy)

variable {Pc : Type} {cP : Category.{0} Pc} {pP : Preadditive Pc} {lProgram : Linear ℂ Pc} {mP : MonoidalCategory Pc}
  {mpP : MonoidalPreadditive Pc} {mlP : MonoidalLinear ℂ Pc} {paletteDagger : MonoidalDagger Pc}
  {J' : Gp.Even T ⥤ Center Pc} [J'.Braided] {dC : MonoidalDagger C}
  (Kf : DaggerFibre (dC.fullSubcategory (Gp.evenProperty T)) paletteDagger (centralImage J') Ssym.fib)
  (passageUnitary : ∀ (X : Gp.Even T) (Y : Pc), paletteDagger.adjoint (centralPassage J' X Y).hom =
    (centralPassage J' X Y).inv)

variable (N : CStarNorm (daggerMonoidalOpened Kf passageUnitary).toComplexDagger) [hN : N.TensorContractive]

variable {Ab : Type} {gAb : _root_.Group Ab} (Sel : CompletedOrbitSelection (completedProjectionNorm N) Ab)

variable (R : GeneratedReading paletteDagger (statePalette (PDt) (PWt))) (hR : R.UnitDetects)
  {D : ℕ} (O : OpenedPoints paletteDagger (R.w (.letter none)) D)

/-- `stateCut_fermionCutPins_of` with the dagger fibre over the full subcategory of the even grades with its
restricted dagger. -/
theorem stateCut_fermionCutPins_of_full
    (hfin : Palette.FiniteHomsAt (orbitCutDagger (completedProjectionNorm N) Sel.dagger Sel.dagger_eq Sel.labels.obj
      Sel.labels.inverse Sel.labels.unitIso Sel.labels.tensorIso Sel.point))
    (c cA : ℂ) (mulIdx : Fin D → Fin D → Fin D) (t₀ : Fin D)
    (hidem : ∀ g, (c • statePinA (PDt) (PWt) R O g) ≫ (c • statePinA (PDt) (PWt) R O g) =
      c • statePinA (PDt) (PWt) R O g)
    (horth : ∀ g g', g ≠ g' → (c • statePinA (PDt) (PWt) R O g) ≫ (c • statePinA (PDt) (PWt) R O g') = 0)
    (hadj : ∀ g, paletteDagger.adjoint (c • statePinA (PDt) (PWt) R O g) = c • statePinA (PDt) (PWt) R O g)
    (htot : ∑ g, c • statePinA (PDt) (PWt) R O g = 𝟙 _)
    (hmul : Palette.GradedMulR (PDt) (PWt) R (fun t => c • statePinA (PDt) (PWt) R O t) mulIdx)
    (hunit : Palette.unitReadA (PDt) (PWt) R ≫ (c • statePinA (PDt) (PWt) R O t₀) =
      Palette.unitReadA (PDt) (PWt) R)
    (hvac : R.e₀.inv ≫ R.G (Palette.stateCodeVacuum (PDt) (PWt)) = O.pt t₀)
    (hlet : ∀ y, Palette.PassLiteral (PDt) (PWt) R O (.letter (some y))
      (Palette.stateCodePassage (PDt) (PWt) (.letter (some y))))
    (hadd : Palette.AddPassLiteral (PDt) (PWt) R O cA mulIdx)
    (hcode : Palette.CodePassLiteral (PDt) (PWt) R O)
    (hcopy : Palette.CopyPassLiteral (PDt) (PWt) R O)
    (hcounit : Palette.CounitPassLiteral (PDt) (PWt) R O)
    (one_left : ∀ w, mulIdx t₀ w = w) (one_right : ∀ w, mulIdx w t₀ = w)
    (comm : ∀ g h, mulIdx g h = mulIdx h g) (assoc : ∀ g h k, mulIdx (mulIdx g h) k = mulIdx g (mulIdx h k))
    (cancel : ∀ g h k, mulIdx g k = mulIdx h k → g = h) :
    FermionCutPins (Palette.stateCutReading (PDt) (PWt) Kf passageUnitary N Sel R hR)
      (Palette.stateCutPoints (PDt) (PWt) Kf passageUnitary N Sel R hR O) c cA mulIdx t₀ := by
  exact stateCut_fermionCutPins_of Ssym Kf passageUnitary N Sel R hR O hfin c cA mulIdx t₀ hidem horth hadj htot hmul
    hunit hvac hlet hadd hcode hcopy hcounit one_left one_right comm assoc cancel

end Transfer

section Link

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

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]

open scoped Notation.Pd Notation.Wd

variable (Kc : @CodeOpeningData (liftAlph Lf (Pd).hdiag (Pd).frt)
    (liftTypedFamily Lf (Pd).hdiag (Pd).scale (Pd).frt)
    (Palette.liftFamilyInput Pd))
  (hG : ∀ A, PassesExtras (Φ := liftTypedFamily Lf (Pd).hdiag (Pd).scale (Pd).frt) (E := LineExtra Pd Wd)
    (t := lineExtraMat Pd Wd)
    ((centralImage Kc.J).obj A))
  (char : letI := (Kc.extensionOfPassing (LineExtra Pd Wd) (lineExtraMat Pd Wd) hG).openedMonoidal₂
      UnitCharacter (Kc.extensionOfPassing (LineExtra Pd Wd) (lineExtraMat Pd Wd) hG).openedDagger₂)
  (D₁ : LetterDuals (liftAlph Lf (Pd).hdiag (Pd).frt))

variable (G : Kc.OpenedGrades (stateDatum Pd Wd Kc hG char))
  (hK : (Palette.liftFamilyInput Pd).code = codePK (Pd).atoms)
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
  (Kf : DaggerFibre (paletteDagger.fullSubcategory (G.paletteGrades.evenProperty T'))
    (paletteDagger₂ (stateDatum Pd Wd Kc hG char)) (centralImage J') Ssym.fib)
  (passageUnitary : ∀ (X : G.paletteGrades.Even T') (Y : UnitPalette₂ (stateDatum Pd Wd Kc hG char)),
    (paletteDagger₂ (stateDatum Pd Wd Kc hG char)).adjoint (centralPassage J' X Y).hom =
      (centralPassage J' X Y).inv)
  (τ : centralImage J' ≅ centralImage (G.paletteGrades.evenCenter T') ⋙
    paletteInclusion (stateDatum Pd Wd Kc hG char)) [NatTrans.IsMonoidal τ.hom]
  (hτ : ∀ X, (paletteDagger₂ (stateDatum Pd Wd Kc hG char)).adjoint (τ.hom.app X) = τ.inv.app X)
  (N : CStarNorm (daggerMonoidalOpened Kf passageUnitary).toComplexDagger) [hN : N.TensorContractive]
  (S : CompletedOrbitSelection (completedProjectionNorm N)
    (InvertibleLabel (Karoubi (Opened (centralImage (G.paletteGrades.evenCenter T')) Ssym.fib))))

variable (hr : (Palette.liftFamilyInput Pd).reader = codeReader (Pd).atoms) (hlabel : Function.Surjective G.label)
  (squares : ∀ {X Y : (completedProjectionNorm N).Completed} (f : X ⟶ Y),
    ∃ g : X ⟶ X, f ≫ (completedProjectionNorm N).dagger.adjoint f =
      g ≫ (completedProjectionNorm N).dagger.adjoint g)

set_option maxHeartbeats 1000000 in
include hr hlabel squares in
/-- **The grade pins and the passages at the pointed cut category of a selected orbit**, the dagger fibre over the
full subcategory of the even grades Lemmas 17.27 and 17.19: at the scale `√d`, the multiplication of the grade
indices with unit the index of the unit grade and the constant `(√d |Γ|)⁻¹` (`stateCut_fermionCutPins_of_full`). -/
theorem stateCut_fermionCutPins_full
    (hlet : ∀ y, Palette.PassLiteral Pd Wd (statePaletteReading Pd Wd Kc hG char D₁)
      (statePalettePoints Pd Wd Kc hG char D₁ hK) (.letter (some y))
      (Palette.stateCodePassage Pd Wd (.letter (some y))) := by
      exact fun y => Palette.statePalettePoints_letter _ _ _ _ _ _ _ (by assumption) y)
    (hcp : Palette.CodePassLiteral Pd Wd (statePaletteReading Pd Wd Kc hG char D₁)
      (statePalettePoints Pd Wd Kc hG char D₁ hK) := by
      exact Palette.statePalettePoints_codePass _ _ _ _ _ _ _ (by assumption)) :
    FermionCutPins
      (stateCutReading Pd Wd Kf passageUnitary N S (statePaletteReading Pd Wd Kc hG char D₁)
        (statePaletteReading_unitDetects Pd Wd Kc hG char D₁))
      (stateCutPoints Pd Wd Kf passageUnitary N S (statePaletteReading Pd Wd Kc hG char D₁)
        (statePaletteReading_unitDetects Pd Wd Kc hG char D₁) (statePalettePoints Pd Wd Kc hG char D₁ hK))
      (((Real.sqrt G.d : ℝ) : ℂ)) ((((Real.sqrt G.d : ℝ) : ℂ)) * (Fintype.card G.Γ : ℂ))⁻¹
      (gradeIdxMul (tagGrade_bijective Pd Wd Kc hG char G hlabel))
      (gradeIdxOne (tagGrade_bijective Pd Wd Kc hG char G hlabel)) := by
  have hfd := orbitCut_finiteHomsAtFibre Kf passageUnitary N S squares
  have bj := tagGrade_bijective Pd Wd Kc hG char G hlabel
  have hidem := Palette.statePalette_pinA_idem Pd Wd Kc hG char D₁ hK G hr hlabel
  have horth := Palette.statePalette_pinA_orth Pd Wd Kc hG char D₁ hK G hr hlabel
  have hadj := Palette.statePalette_pinA_adj Pd Wd Kc hG char D₁ hK G hr hlabel
  have htot := Palette.statePalette_pinA_total Pd Wd Kc hG char D₁ hK G hr hlabel
  have hmul := Palette.statePalette_gradedMulR Pd Wd Kc hG char D₁ G hK hr hlabel
  have hunit := Palette.statePalette_unitNeutral Pd Wd Kc hG char D₁ G hK hr hlabel
  have hvac := Palette.statePalette_vacuum_one Pd Wd Kc hG char D₁ G hK hlabel
  have hadd := Palette.statePalette_addPassLiteral Pd Wd Kc hG char D₁ G hK hr hlabel (hlet .even)
  have hcopy := Palette.statePalettePoints_copy Pd Wd Kc hG char D₁ hK
  have hcounit := Palette.statePalettePoints_counit Pd Wd Kc hG char D₁ hK
  have key := stateCut_fermionCutPins_of_full Ssym Kf passageUnitary N S (statePaletteReading Pd Wd Kc hG char D₁)
    (statePaletteReading_unitDetects Pd Wd Kc hG char D₁) (statePalettePoints Pd Wd Kc hG char D₁ hK) hfd
    (((Real.sqrt G.d : ℝ) : ℂ)) ((((Real.sqrt G.d : ℝ) : ℂ)) * (Fintype.card G.Γ : ℂ))⁻¹
    (gradeIdxMul (tagGrade_bijective Pd Wd Kc hG char G hlabel))
    (gradeIdxOne (tagGrade_bijective Pd Wd Kc hG char G hlabel)) hidem horth hadj htot hmul hunit hvac
    hlet hadd hcp hcopy hcounit (Palette.gradeIdxMul_one_left bj) (Palette.gradeIdxMul_one_right bj)
    (Palette.gradeIdxMul_comm bj) (Palette.gradeIdxMul_assoc bj)
    (fun g h k e => Palette.gradeIdxMul_right_cancel bj k e)
  exact key

end Link

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
