module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutCoreLoop
public import SymPlGH.Paper.Section17FamilyMeanLoop
public import SymPlGH.Util.KernelRefl

/-!
# Lemma 17.24, last sentence, at the cut

At a selected orbit of the completion, for the record cup of the strand: every map of code legs `N` (a diagram of
the scheme), enclosed in the loop of the record cup and divided by the factor `D z` of the loop weights, is again a
diagram of the scheme, and its reading at every roster label is the mean over the roster of the readings of `N`
(`cut_loop_mean_at_every_label`): its table is the mean table. The inputs are the loop weights at the cut
(`cutLoop_wt`), the literal passages of the code (`cutPassageK`) and the dependence of the readings on the left unit
point (`cutLoop_dep`), all of which hold at every label; the generic step is `cutLoop_mean_of`.

The code fibre is taken at a given proof that the Hom spaces of the projection completion are finite dimensional
(`cutCodeFibreAt`), with the structures of the category read off the reading (`ReadingFiniteHoms`); at the cut this
proof is `stateCut_readingFiniteHoms`.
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

section CodeAt

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Q : Type} [Category.{0} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  {Lab : Type} [Fintype Lab] [DecidableEq Lab] (Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) Lab)
  {Dp : ℕ} (O : OpenedPoints (DaggerKaroubi.monoidalDagger d) ((cutReadingB pd R).w (.letter none)) Dp)

/-- The Hom spaces of the projection completion are finite dimensional. -/
abbrev FiniteKaroubiHoms (d : MonoidalDagger Q) : Prop :=
  ∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)

/-- The Hom spaces of the projection completion of the category of a reading are finite dimensional, with the
structures of the category read off the reading. -/
abbrev ReadingFiniteHoms {Q : Type} {c : Category.{0} Q} {p : Preadditive Q} {l : Linear ℂ Q}
    {m : MonoidalCategory Q} [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
    {L : Type} {F : Alphabet L} (_R : GeneratedReading (DaggerKaroubi.monoidalDagger d) F) : Prop :=
  FiniteKaroubiHoms d

/-- **The code fibre at the cut, with the finite dimensional Hom spaces given**: `cutCodeFibre` at the finite
dimensional Hom spaces `fin`. -/
def cutCodeFibreAt (fin : ReadingFiniteHoms R) : CodeFibre (haveI := fin; (cutPlain pd R Pl).fibre) Dp :=
  haveI := fin; cutCodeFibre pd R Pl O

end CodeAt

section Generic

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Q : Type} [Category.{0} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [fin : FiniteKaroubiHoms d]
  {Lab : Type} [Fintype Lab] [DecidableEq Lab] (Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) Lab)
  {Dp : ℕ} (O : OpenedPoints (DaggerKaroubi.monoidalDagger d) ((cutReadingB pd R).w (.letter none)) Dp)

/-- **The loop of a map of code legs at the cut has the mean reading at every label**, for a cup of the strand whose
loop weights average, at every label, every function of the labels through which the readings of the maps of code
legs factor. -/
theorem cutLoop_mean_of (hO : OpsLiteral (cutCodeFibreAt pd R Pl O fin) (cutOpsB pd))
    (ω : Mat (cutPalB pd).dim .empty (.tensor (Word.letter (some CompiledLetter.even : PLetter Lf.period))
      (Word.letter (some CompiledLetter.even : PLetter Lf.period)))) (hωR : RReal ω)
    {Y : Type} (y : Lab → Y) (qw : ℂ) (hqw : qw ≠ 0)
    (hdep : ∀ (m : ℕ) (M : Mat (cutPalB pd).dim (kWord (ι := CompiledLetter Lf.period) m) .empty)
      (hM : M ∈ (cutPalB pd).homSpan _ .empty) (w : PIdx Dp (kWord (ι := CompiledLetter Lf.period) m)),
      ∃ f : Y → ℂ, ∀ b, rval (cutCodeFibreAt pd R Pl O fin) b M hM w = f (y b))
    (hwt : ∀ (x : Lab) (f : Y → ℂ), ∑ b, loopWeight (cutPlain pd R Pl).fibre ω hωR.mem x b * f (y b) =
      qw * ((Fintype.card Lab : ℂ)⁻¹ * ∑ x', f (y x')))
    (m : ℕ) (Nm : Mat (cutPalB pd).dim (kWord (ι := CompiledLetter Lf.period) m) .empty) (hNm : RReal Nm) :
    ∃ M' : Mat (cutPalB pd).dim (kWord (ι := CompiledLetter Lf.period) m) .empty, ∃ hM' : RReal M',
      ∀ (x : Lab) (w : PIdx Dp (kWord (ι := CompiledLetter Lf.period) m)),
        rval (cutCodeFibreAt pd R Pl O fin) x M' hM'.mem w =
          (Fintype.card Lab : ℂ)⁻¹ * ∑ x', rval (cutCodeFibreAt pd R Pl O fin) x' Nm hNm.mem w := by
  choose Mk hMk hpass using fun m' => cutPassageK pd R Pl O hO CompiledLetter.even m'
  obtain ⟨hM', h⟩ := loop_mean_at_every_label (cutCodeFibre pd R Pl O) hωR Mk hMk hpass y qw hqw
    (fun m' M hM w => hdep m' M hM.mem w) hwt m Nm hNm
  exact ⟨_, hM', h⟩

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

include Ssym Kf passageUnitary squares in
/-- The Hom spaces of the pointed cut category of a selected orbit are finite dimensional. -/
theorem stateCut_readingFiniteHoms : ReadingFiniteHoms (Palette.stateCutReading _ _ Kf passageUnitary N Sel R hR) := by
  kernel_exact Palette.orbitCut_finiteHomsAt Ssym Kf passageUnitary N Sel squares

set_option hygiene false in
local notation "finC" => stateCut_readingFiniteHoms Ssym Kf passageUnitary N Sel R hR squares
set_option hygiene false in
local notation "SR" => Palette.stateCutReading _ _ Kf passageUnitary N Sel R hR

/-- **Lemma 17.24, last sentence, at the cut**: under the inputs of the loop weights at the cut, for every map `N` of
code legs the loop of `N` in the record cup divided by `D z` is a map of code legs whose reading at every roster label
`x` and every point `w` is the mean over the roster of the readings of `N`. -/
theorem cut_loop_mean_at_every_label {D : ℕ} (O : OpenedPoints paletteDagger (R.w (.letter none)) D) (c z : ℂ)
    {shift : Fin D → OrbitRoster Sel → OrbitRoster Sel}
    (HG : haveI := Palette.orbitCut_finiteHomsAt Ssym Kf passageUnitary N Sel squares
      Palette.GradeTagsA _ _ (SR) (orbitRosterPointed Sel squares)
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
    (hzq : (Fintype.card (Fin D) : ℂ) * z ≠ 0) (hωR : RReal ω)
    {Dp : ℕ}
    (Oc : OpenedPoints (orbitCutDagger (completedProjectionNorm N) Sel.dagger Sel.dagger_eq Sel.labels.obj
      Sel.labels.inverse Sel.labels.unitIso Sel.labels.tensorIso Sel.point) ((cutReadingB pd (SR)).w (.letter none)) Dp)
    (hO : OpsLiteral (cutCodeFibreAt pd (SR) (orbitRosterPointed Sel squares) Oc finC) (cutOpsB pd))
    (m : ℕ) (Nm : Mat (cutPalB pd).dim (kWord (ι := CompiledLetter Lf.period) m) .empty) (hNm : RReal Nm) :
    ∃ M' : Mat (cutPalB pd).dim (kWord (ι := CompiledLetter Lf.period) m) .empty, ∃ hM' : RReal M',
      ∀ (x : OrbitRoster Sel) (w : PIdx Dp (kWord (ι := CompiledLetter Lf.period) m)),
        rval (cutCodeFibreAt pd (SR) (orbitRosterPointed Sel squares) Oc finC) x M' hM'.mem w =
        (Fintype.card (OrbitRoster Sel) : ℂ)⁻¹ *
          ∑ x', rval (cutCodeFibreAt pd (SR) (orbitRosterPointed Sel squares) Oc finC) x' Nm hNm.mem w := by
  refine cutLoop_mean_of pd (SR) (orbitRosterPointed Sel squares) Oc (fin := finC) hO ω hωR
    (Palette.rosterLeftPoint Sel) _ hzq ?_ ?_ m Nm hNm
  · intro _ M hM w
    kernel_exact cutLoop_dep pd Ssym Kf passageUnitary N Sel R hR squares Oc M hM w
  · intro x f
    kernel_exact cutLoop_wt pd Ssym Kf passageUnitary N Sel R hR squares O c z HG τ hτ hshift hpal ω hω heq x f

end Cut

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
