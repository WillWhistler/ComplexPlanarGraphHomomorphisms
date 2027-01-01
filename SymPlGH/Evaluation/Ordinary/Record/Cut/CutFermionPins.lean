module

public import SymPlGH.Evaluation.Ordinary.Palette.GradeFactors
public import SymPlGH.Evaluation.Ordinary.Palette.StateCutPinLaws
public import SymPlGH.Evaluation.Ordinary.Palette.StateCentreCut
public import SymPlGH.Evaluation.Ordinary.Palette.StateCodeOps
public import SymPlGH.Evaluation.Ordinary.Palette.StatePaletteAddPass
public import SymPlGH.Evaluation.Ordinary.Palette.StatePaletteFusion
public import SymPlGH.Evaluation.Ordinary.Palette.StateNeutralCentre
public import SymPlGH.Evaluation.Ordinary.Palette.StateCentreConstants
public import SymPlGH.Evaluation.Ordinary.Palette.StateOpeningExtras
public import SymPlGH.Evaluation.Ordinary.Palette.StateNeutralCutCupStandard
public import SymPlGH.Evaluation.Ordinary.Palette.StateCodeLiterals
public import SymPlGH.Evaluation.Ordinary.Palette.StateCodePoints
public import SymPlGH.Evaluation.Ordinary.Record.PhysOpeningDatum
public import SymPlGH.Evaluation.Ordinary.Palette.StateCutNeutralPoints
public import SymPlGH.Evaluation.Ordinary.Palette.StateNeutralCutUnits
public import SymPlGH.Evaluation.Ordinary.Palette.StatePaletteCutTags
public import SymPlGH.Evaluation.Ordinary.Palette.StateCutGradeGroup
public import SymPlGH.Evaluation.Ordinary.Palette.StateGradeLabel
public import SymPlGH.Evaluation.Ordinary.Palette.LineExtras
public import SymPlGH.Evaluation.Symmetric.ExtensionWords
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The grade pins and the passages of the opened points of the code at the pointed cut category

See Lemmas 17.27, 17.19 and 17.16.
The data of the records assembly at the cut that come from the palette and not from the points of the strand: the
scaled pins of the opened points of the code are grade factors grading the read product by the multiplication of the
grade indices, the pin of the unit grade absorbs the read unit and is the vacuum, the code passes the opened points
literally (`FermionCutPins`), and the grade readers are the inverse scale times the scaled pins
(`FermionCutPins.pinned`). At the pointed cut category of a selected orbit of the palette with field lines on states
with the extras, at the scale `√d` and the multiplication of the grade indices, they hold by the images of their
palette forms (`stateCut_fermionCutPins`), at every orbit.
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

section Pins

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  {Q : Type} {cQ : Category.{0} Q} {pQ : Preadditive Q} {lQ : Linear ℂ Q} {mQ : MonoidalCategory Q}
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}

set_option hygiene false in
local notation "PDp" => physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀
set_option hygiene false in
local notation "PWp" => physWords Lf hdiag scale frt hr₀ hrh₀ hW₀

/-- **The grade pins and the passages of the opened points of the code at a reading** (Lemmas 17.27 and 17.19):
the scaled pins `cg • pin t` are grade factors grading the read product by `mulIdx`, a commutative, associative and
cancellative multiplication with unit `t₀`; the pin of `t₀` absorbs the read unit and the read vacuum is the point
`t₀`; and the code passes the opened points literally, adding them with the constant `c`. -/
structure FermionCutPins (R : GeneratedReading d (statePalette (PDp) (PWp)))
    {D : ℕ} (O₀ : OpenedPoints d (R.w (Word.letter (none : PLetter Lf.period))) D)
    (cg c : ℂ) (mulIdx : Fin D → Fin D → Fin D) (t₀ : Fin D) : Prop where
  factors : Palette.GradeFactorsA _ _ R (fun t => cg • statePinA _ _ R O₀ t)
  graded : Palette.GradedMulR _ _ R (fun t => cg • statePinA _ _ R O₀ t) mulIdx
  one_left : ∀ w, mulIdx t₀ w = w
  one_right : ∀ w, mulIdx w t₀ = w
  comm : ∀ g h, mulIdx g h = mulIdx h g
  assoc : ∀ g h k, mulIdx (mulIdx g h) k = mulIdx g (mulIdx h k)
  cancel : ∀ g h k, mulIdx g k = mulIdx h k → g = h
  unit : Palette.unitReadA _ _ R ≫ (cg • statePinA _ _ R O₀ t₀) = Palette.unitReadA _ _ R
  vacuum : R.e₀.inv ≫ R.G (Palette.stateCodeVacuum _ _) = O₀.pt t₀
  letter : ∀ y, Palette.PassLiteral _ _ R O₀ (.letter (some y)) (Palette.stateCodePassage _ _ (.letter (some y)))
  add : Palette.AddPassLiteral _ _ R O₀ c mulIdx
  code : Palette.CodePassLiteral _ _ R O₀
  copy : Palette.CopyPassLiteral _ _ R O₀
  counit : Palette.CounitPassLiteral _ _ R O₀

/-- **The grade readers are the inverse scale times the scaled pins.** -/
theorem FermionCutPins.pinned {R : GeneratedReading d (statePalette (PDp) (PWp))}
    {D : ℕ} (O₀ : OpenedPoints d (R.w (Word.letter (none : PLetter Lf.period))) D)
    {cg : ℂ} (hcg : cg ≠ 0) (g : Fin D) :
    R.pinned O₀ (Palette.stateReadA _ _) g = cg⁻¹ • (cg • statePinA _ _ R O₀ g) :=
  Palette.pinned_eq_smul_pin R O₀ hcg g

end Pins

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
  {J' : Gp.Even T ⥤ Center Pc} [J'.Braided] {dE : MonoidalDagger (Gp.Even T)}
  (Kf : DaggerFibre dE paletteDagger (centralImage J') Ssym.fib)
  (passageUnitary : ∀ (X : Gp.Even T) (Y : Pc), paletteDagger.adjoint (centralPassage J' X Y).hom =
    (centralPassage J' X Y).inv)

variable (N : CStarNorm (daggerMonoidalOpened Kf passageUnitary).toComplexDagger) [hN : N.TensorContractive]

variable {Ab : Type} {gAb : _root_.Group Ab} (Sel : CompletedOrbitSelection (completedProjectionNorm N) Ab)

variable (R : GeneratedReading paletteDagger (statePalette (PDt) (PWt))) (hR : R.UnitDetects)
  {D : ℕ} (O : OpenedPoints paletteDagger (R.w (.letter none)) D)

/-- **The grade pins and the passages at the pointed cut category from their palette forms**: the cut images of
scaled pins that are orthogonal self-adjoint idempotents adding up to the identity, grade the read product and absorb
the read unit, of a vacuum equal to the unit point and of opened points passing the code literally. -/
theorem stateCut_fermionCutPins_of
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
  have hFD : ∀ X Y : OrbitCut (completedProjectionNorm N) Sel.dagger Sel.dagger_eq Sel.labels.obj
    Sel.labels.inverse Sel.labels.unitIso Sel.labels.tensorIso Sel.point, FiniteDimensional ℂ (X ⟶ Y) := hfin
  have a5 := Palette.stateCut_pins_comp (PDt) (PWt) Ssym Kf passageUnitary N Sel R hR O c (fun g g' => by
    by_cases h : g = g'
    · subst h
      rw [ite_eq_left rfl]
      exact hidem g
    · rw [ite_eq_right h]
      exact horth g g' h)
  exact
    { factors := ⟨fun t => (a5 t t).trans (ite_eq_left rfl), fun t s h => (a5 t s).trans (ite_eq_right h),
        Palette.stateCut_pins_adj (PDt) (PWt) Ssym Kf passageUnitary N Sel R hR O c hadj,
        Palette.stateCut_pins_total (PDt) (PWt) Ssym Kf passageUnitary N Sel R hR O c htot⟩
      graded := Palette.stateCut_pins_gradedMulR (PDt) (PWt) Ssym Kf passageUnitary N Sel R hR O c hmul
      one_left := one_left
      one_right := one_right
      comm := comm
      assoc := assoc
      cancel := cancel
      unit := Palette.stateCut_pins_unitNeutral (PDt) (PWt) Ssym Kf passageUnitary N Sel R hR O c hunit
      vacuum := Palette.stateCut_vacuum (PDt) (PWt) Ssym Kf passageUnitary N Sel R hR O hvac
      letter := fun y => Palette.stateCutPoints_pass (PDt) (PWt) Kf passageUnitary N Sel R hR O (hlet y)
      add := Palette.stateCutPoints_add (PDt) (PWt) Kf passageUnitary N Sel R hR O hadd
      code := Palette.stateCutPoints_codePass (PDt) (PWt) Kf passageUnitary N Sel R hR O hcode
      copy := Palette.stateCutPoints_copy (PDt) (PWt) Kf passageUnitary N Sel R hR O hcopy
      counit := Palette.stateCutPoints_counit (PDt) (PWt) Kf passageUnitary N Sel R hR O hcounit }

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

variable (hr : (Palette.liftFamilyInput Pd).reader = codeReader (Pd).atoms) (hlabel : Function.Surjective G.label)
  (squares : ∀ {X Y : (completedProjectionNorm N).Completed} (f : X ⟶ Y),
    ∃ g : X ⟶ X, f ≫ (completedProjectionNorm N).dagger.adjoint f =
      g ≫ (completedProjectionNorm N).dagger.adjoint g)


end Link

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
