module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutCoreSums
public import SymPlGH.Evaluation.Ordinary.Palette.StateRecordZLoop
public import SymPlGH.Evaluation.Ordinary.Palette.CutUnitReadings

/-!
# The loop average of the records assembly at the cut

See Lemmas 17.26, 17.19 and 17.16.

The code passes every letter literally at the cut, so every power of the code does (`cutPassageK`). At a selected
orbit of the completion the readings of a map of code legs at the cut depend on a roster label only through its left
unit point (`cutLoop_dep`), and the loop weights of the record cup of the strand average every function of the left
unit point over the roster (`cutLoop_wt`): the fields `Mk`, `hMk`, `hpass`, `hdep` and `hwt` of the loop average.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (PLetter ZChart recordZPalette recordZReading statePalette)
open PlanarCounting.Statement SymPlGH.GHStatement

universe u v

section Generic

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {Lab : Type} [Fintype Lab] [DecidableEq Lab] (Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) Lab)
  {Dp : ℕ} (O : OpenedPoints (DaggerKaroubi.monoidalDagger d) ((cutReadingB pd R).w (.letter none)) Dp)

/-- **Every power of the code passes a letter literally at the cut** (Lemma 17.24: the tag legs pass the loop
literally) once the code maps are literal there: the fields `Mk`, `hMk` and `hpass` of the loop average. -/
theorem cutPassageK (hO : OpsLiteral (cutCodeFibre pd R Pl O) (cutOpsB pd)) (y : CompiledLetter Lf.period) (m : ℕ) :
    ∃ (M : Mat (cutPalB pd).dim (.tensor (kWord (ι := CompiledLetter Lf.period) m) (.letter (some y)))
      (.tensor (.letter (some y)) (kWord (ι := CompiledLetter Lf.period) m))) (hM : RReal M),
      PassageK (cutCodeFibre pd R Pl O) m M hM.mem :=
  passageK_exists ((cutOpsB pd).crossKY_real y) (hO.crossKY y) m

/-- **The loop weights at the cut are the weights of the inner labels of the cup in the record palette at refined
tags.** -/
theorem cutLoopWeight_record {Ab Aw : Word (PLetter Lf.period)} (ω : Mat (cutPalB pd).dim .empty (.tensor Ab Aw))
    (hB : ω ∈ (cutPalB pd).homSpan _ _) (hZ : ω ∈ (recordZPalette _ _ pd.Z).homSpan _ _) (x b : Lab) :
    loopWeight (cutPlain pd R Pl).fibre ω hB x b = Palette.cupWeight Pl (recordZReading pd.Z R) ⟨ω, hZ⟩ x b :=
  rfl

end Generic

section Cut

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)

variable {C : Type} [Category.{0} C] [MonoidalCategory C] [BraidedCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [RigidCategory C] [IsIdempotentComplete C]
  {Γ : Type} [CommGroup Γ] [Fintype Γ] {G : GradeProjectors C Γ} {T : G.toStructuralGrading.Balanced}
  {monodromy : ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom =
    ∑ a, ∑ b, T.phase a b • ((G.projection a).app X ⊗ₘ (G.projection b).app Y)}
  (Ssym : SymmetryInput G T monodromy)

variable {Pc : Type} [Category.{0} Pc] [Preadditive Pc] [Linear ℂ Pc] [MonoidalCategory Pc]
  [MonoidalPreadditive Pc] [MonoidalLinear ℂ Pc] {paletteDagger : MonoidalDagger Pc}
  {J' : G.Even T ⥤ Center Pc} [J'.Braided] {dE : MonoidalDagger (G.Even T)}
  (Kf : DaggerFibre dE paletteDagger (centralImage J') Ssym.fib)
  (passageUnitary : ∀ (X : G.Even T) (Y : Pc), paletteDagger.adjoint (centralPassage J' X Y).hom =
    (centralPassage J' X Y).inv)

attribute [local instance] readingCutOpenedMonoidal readingCutOpenedPreadditive readingCutOpenedLinear
  readingCutInclusion

variable (N : CStarNorm (daggerMonoidalOpened Kf passageUnitary).toComplexDagger) [hN : N.TensorContractive]

attribute [local instance] readingCutCompletedMonoidal readingCutCompletedPreadditive readingCutCompletedLinear
  readingCutToCompleted readingCutNKaroubiLinear readingCutNKaroubiMonoidal readingCutNKaroubiPreadditive
  readingCutNKaroubiMonoidalLinear readingCutProjectionMonoidal readingCutProjectionIncl
  readingCutDCProjectionMonoidal readingCutProjectionContractive readingCutProjectionCompleted
  readingCutProjectionCompletedPreadditive readingCutProjectionCompletedLinear readingCutProjectionToCompleted

variable {Ag : Type} [_root_.Group Ag] (Sel : CompletedOrbitSelection (completedProjectionNorm N) Ag)

attribute [local instance] readingCutResolves readingCutCongruence readingCutQuotientMonoidal
  readingCutQuotientProjection readingCutQuotientPreadditive readingCutQuotientLinear readingCutKaroubiMonoidal
  readingCutKaroubiLinear readingCutKaroubiPreadditive readingCutKaroubiMonoidalLinear
  readingCutCutProjectionMonoidal readingCutCutIncl paletteOrbitCutMonoidal
attribute [local instance] Palette.paletteOrbitCut_additive Palette.paletteOrbitCut_linear

variable (R : GeneratedReading paletteDagger
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  (hR : R.UnitDetects)
  (squares : ∀ {X Y : (completedProjectionNorm N).Completed} (f : X ⟶ Y),
    ∃ g : X ⟶ X, f ≫ (completedProjectionNorm N).dagger.adjoint f =
      g ≫ (completedProjectionNorm N).dagger.adjoint g)

/-- **The readings of a map of code legs at the cut depend on a roster label only through its left unit point**
(Lemma 17.19, the value `d_y` at the unit point `y`): the field `hdep` of the loop average. -/
theorem cutLoop_dep {Dp : ℕ}
    (O : OpenedPoints (orbitCutDagger (completedProjectionNorm N) Sel.dagger Sel.dagger_eq Sel.labels.obj
      Sel.labels.inverse Sel.labels.unitIso Sel.labels.tensorIso Sel.point)
      ((cutReadingB pd (Palette.stateCutReading _ _ Kf passageUnitary N Sel R hR)).w (.letter none)) Dp)
    {X : Word (PLetter Lf.period)} (M : Mat (cutPalB pd).dim X .empty) (hM : M ∈ (cutPalB pd).homSpan X .empty)
    (w : PIdx Dp X) :
    haveI := Palette.orbitCut_finiteHomsAt Ssym Kf passageUnitary N Sel squares
    ∃ f : Palette.OrbitPoint Sel → ℂ, ∀ b,
      rval (cutCodeFibre pd (Palette.stateCutReading _ _ Kf passageUnitary N Sel R hR)
        (orbitRosterPointed Sel squares) O) b M hM w = f (Palette.rosterLeftPoint Sel b) :=
  haveI := Palette.orbitCut_finiteHomsAt Ssym Kf passageUnitary N Sel squares
  Palette.cut_rval_through_points Sel squares
    (cutReadingB pd (Palette.stateCutReading _ _ Kf passageUnitary N Sel R hR))
    O (cutPlain pd (Palette.stateCutReading _ _ Kf passageUnitary N Sel R hR) (orbitRosterPointed Sel squares)) M hM w

/-- **The loop weights of the record cup of the strand at the cut average every function of the left unit point over
the roster** (Lemmas 17.19 and 17.26), with the factor `D z`, under the hypotheses of `recordZCut_loopWeight_of` on
the grade factors: the field `hwt` of the loop average, for the cup of the loop the record cup of the strand. -/
theorem cutLoop_wt {D : ℕ} (O : OpenedPoints paletteDagger (R.w (.letter none)) D) (c z : ℂ)
    {shift : Fin D → OrbitRoster Sel → OrbitRoster Sel}
    (HG : haveI := Palette.orbitCut_finiteHomsAt Ssym Kf passageUnitary N Sel squares
      Palette.GradeTagsA _ _ (Palette.stateCutReading _ _ Kf passageUnitary N Sel R hR) (orbitRosterPointed Sel squares)
        (Palette.stateCutGradeOf _ _ Ssym Kf passageUnitary N Sel R hR O c) shift)
    (τ : Fin D → Ag) (hτ : Function.Bijective τ)
    (hshift : ∀ t a, shift t a = (letI := Sel.finiteLabels
      letI := completedUnitAction (completedProjectionNorm N) Sel.dagger Sel.dagger_eq Sel.labels.obj
        Sel.labels.inverse Sel.labels.unitIso Sel.labels.tensorIso
      rosterShift Sel (τ t) a))
    (hpal : ∀ t, (R.e₀.inv ≫ R.G (Palette.stateCupA _ _)) ≫
      ((R.e (Word.letter (some CompiledLetter.even : PLetter Lf.period))
          (Word.letter (some CompiledLetter.even : PLetter Lf.period))).hom ≫
        ((c • Palette.statePinA _ _ R O t) ▷ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))) ≫
          (R.e (Word.letter (some CompiledLetter.even : PLetter Lf.period))
            (Word.letter (some CompiledLetter.even : PLetter Lf.period))).inv) ≫
        paletteDagger.adjoint (R.e₀.inv ≫ R.G (Palette.stateCupA _ _)) = z • 𝟙 _)
    (ω : Mat (cutPalB pd).dim .empty (.tensor (Word.letter (some CompiledLetter.even : PLetter Lf.period))
      (Word.letter (some CompiledLetter.even : PLetter Lf.period))))
    (hω : ω ∈ (cutPalB pd).homSpan _ _) (heq : ω = (Palette.recordZCupA pd.Z).1)
    (x₀ : OrbitRoster Sel) (f : Palette.OrbitPoint Sel → ℂ) :
    haveI := Palette.orbitCut_finiteHomsAt Ssym Kf passageUnitary N Sel squares
    ∑ b, loopWeight (cutPlain pd (Palette.stateCutReading _ _ Kf passageUnitary N Sel R hR)
        (orbitRosterPointed Sel squares)).fibre ω hω x₀ b * f (Palette.rosterLeftPoint Sel b) =
      ((Fintype.card (Fin D) : ℂ) * z) *
        ((Fintype.card (OrbitRoster Sel) : ℂ)⁻¹ * ∑ x, f (Palette.rosterLeftPoint Sel x)) := by
  have := Palette.orbitCut_finiteHomsAt Ssym Kf passageUnitary N Sel squares
  subst heq
  rw [Finset.sum_congr rfl fun b _ => congrArg (· * f (Palette.rosterLeftPoint Sel b))
    (cutLoopWeight_record pd (Palette.stateCutReading _ _ Kf passageUnitary N Sel R hR) (orbitRosterPointed Sel squares)
      _ hω (Palette.recordZCupA pd.Z).2 x₀ b)]
  exact Palette.recordZCut_cupWeight_average_of _ _ Ssym Kf passageUnitary N Sel R hR O pd.Z squares c z HG τ hτ hshift
    hpal x₀ f

end Cut

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
