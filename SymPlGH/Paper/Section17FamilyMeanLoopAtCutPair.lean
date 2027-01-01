module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionCore
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionSuperOps
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionSharedAtOf
public import SymPlGH.Paper.Section17FamilyMeanLoopAtCut

/-!
# Lemma 17.24, last sentence, at the cut on the fermionic fibre

On the fermionic fibre at the cut (labels moved by a fermion, the fibre over the pairs `(c, s)`), for the record cup of
the strand: every map of code legs `N`, enclosed in the loop of the record cup and divided by the factor `qw` of the
loop weights, is again a diagram of the scheme, and its reading at every label is the mean over the labels of the
readings of `N`. The generic step (`cutF_loop_mean_at_every_label`) takes the literal passages of the code on the
fermionic fibre (`cutPassageKF_word`), the dependence of the closed scalars at the labels on a label through its pair
(which gives that of the readings, `cutFermion_rval_dep`, `pairLoop_hdep`), and the weights of the record cup averaging
every function of the pair at the first label of every pair (`pairLoop_hwt`). At a selected orbit with a fermion of
the cut (`cutF_loop_mean_at_cut`) the closed scalars depend on the left unit point of the pair (`cutFermion_hsc`) and
the cup weights average at the first label of every pair (`cutWeightOf`), so the mean holds at every label.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (statePalette PLetter RoleParity StateMatrixUnits)
open PlanarCounting.Statement SymPlGH.GHStatement
open Matrix
open SymPlGH.Algebra.Super (gradingOp sgn)
open scoped Matrix

section FermionCodeAt

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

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
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  (Mv : FermionMove Pl fo ε)
  {Dp : ℕ} (O : OpenedPoints (DaggerKaroubi.monoidalDagger d) ((cutReadingB pd R).w (.letter none)) Dp)

/-- A reading in the projection completion of the category of the labels of a fermion move, with the structures of
the category read off the move. -/
abbrev MoveReading {Q : Type} {c : Category.{0} Q} {p : Preadditive Q} {l : Linear ℂ Q} {m : MonoidalCategory Q}
    [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q} {J₀ : Type}
    {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)} {fo : DaggerKaroubi d.toComplexDagger}
    {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)} (_Mv : FermionMove Pl fo ε) {L : Type} (F : Alphabet L) :
    Type :=
  GeneratedReading (DaggerKaroubi.monoidalDagger d) F

/-- Opened points of an object of the projection completion of the category of a reading, with the structures of the
category read off the reading. -/
abbrev ReadingOpenedPoints {Q : Type} {c : Category.{0} Q} {p : Preadditive Q} {l : Linear ℂ Q}
    {m : MonoidalCategory Q} [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q} {L : Type}
    {F : Alphabet L} (_R : GeneratedReading (DaggerKaroubi.monoidalDagger d) F) (X : DaggerKaroubi d.toComplexDagger)
    (D : ℕ) : Type :=
  OpenedPoints (DaggerKaroubi.monoidalDagger d) X D

/-- **The code fibre on the fermionic fibre at the cut, with the finite dimensional Hom spaces given**:
`cutCodeFibreF` at the finite dimensional Hom spaces `fin`. -/
def cutCodeFibreFAt (fin : ReadingFiniteHoms R) : CodeFibre (haveI := fin; (cutPlainF pd R Mv).fibre) Dp :=
  haveI := fin; cutCodeFibreF pd R Mv O

end FermionCodeAt

section FermionGeneric

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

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
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  (Mv : FermionMove Pl fo ε)
  {Dp : ℕ} (O : OpenedPoints (DaggerKaroubi.monoidalDagger d) ((cutReadingB pd R).w (.letter none)) Dp)

variable {pd R Mv O}

/-- **Lemma 17.24, last sentence, on the fermionic fibre at the cut**: for the record cup `ω` of the strand, with
the closed scalars at the labels depending on a label through its pair and the cup weights of the record cup
averaging every function of the pair at the first label of every pair, for every map `N` of code legs the loop of `N`
in `ω` divided by `qw` is a map of code legs whose reading at every label `x` and every point `w` is the mean over the
labels of the readings of `N`. -/
theorem cutF_loop_mean_at_every_label (hO : OpsLiteral (cutCodeFibreF pd R Mv O) (cutOpsB pd))
    (ω : Mat (cutPalB pd).dim .empty (.tensor (Word.letter (some CompiledLetter.even : PLetter Lf.period))
      (Word.letter (some CompiledLetter.even : PLetter Lf.period)))) (hωR : RReal ω)
    (heq : ω = (Palette.recordZCupA pd.Z).1)
    {Y : Type} (y : J₀ → Y)
    (hY : ∀ E : 𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ 𝟙_ (DaggerKaroubi d.toComplexDagger), ∃ g : Y → ℂ, ∀ b,
      Pl.coeff b ((λ_ (Pl.obj b)).inv ≫ (E ▷ Pl.obj b) ≫ (λ_ (Pl.obj b)).hom) = g (y b.1))
    (qw : ℂ) (hqw : qw ≠ 0)
    (hwt : ∀ (x : J₀) (g : Y → ℂ), ∑ b : J₀ × Bool,
        Palette.cupWeight Pl (Palette.recordZReading pd.Z R) (Palette.recordZCupA pd.Z) (x, false) b * g (y b.1) =
      qw * ((Fintype.card (J₀ × Bool) : ℂ)⁻¹ * ∑ x' : J₀ × Bool, g (y x'.1)))
    (m : ℕ) (Nm : Mat (cutPalB pd).dim (kWord (ι := CompiledLetter Lf.period) m) .empty) (hN : RReal Nm) :
    ∃ M' : Mat (cutPalB pd).dim (kWord (ι := CompiledLetter Lf.period) m) .empty, ∃ hM' : RReal M',
      ∀ (x : J₀) (w : PIdx Dp (kWord (ι := CompiledLetter Lf.period) m)),
        rval (cutCodeFibreF pd R Mv O) x M' hM'.mem w =
          (Fintype.card J₀ : ℂ)⁻¹ * ∑ x', rval (cutCodeFibreF pd R Mv O) x' Nm hN.mem w := by
  choose Mk hMk hpass using fun m' => cutPassageKF_word hO (W := Word.letter (some CompiledLetter.even)) rfl m'
  have hwtR : ∀ (x : J₀) (g : Y → ℂ), ∑ b : J₀ × Bool,
      loopWeight (cutPlainR pd R Pl).fibre ω hωR.mem (x, false) b * g (y b.1) =
        qw * ((Fintype.card (J₀ × Bool) : ℂ)⁻¹ * ∑ x' : J₀ × Bool, g (y x'.1)) := by
    subst heq
    exact hwt
  have hbar := ((rreal_loopMat hωR (hMk m) (rreal_codeState hN)).comp
    (rreal_unitL (kWord (ι := CompiledLetter Lf.period) m))).adj
  refine ⟨_, hbar.smul (star qw)⁻¹, fun x w => ?_⟩
  obtain ⟨f, hf⟩ := pairLoop_hdep (cutFermionFibre pd R Mv) (cutPlainF pd R Mv) (cutPlainR pd R Pl)
    (cutCodeFibreR pd R Pl O) Nm hN.mem w y (cutFermion_rval_dep R pd Pl y hY O Nm hN.mem w)
  rw [rval_smul (cutCodeFibreF pd R Mv O) x hbar.mem,
    rval_loopMat (cutCodeFibreF pd R Mv O) hωR (hMk m) (hpass m) hN x w]
  have hf' : ∀ b, rval (cutCodeFibreF pd R Mv O) b Nm hN.mem w = f (y b) := hf
  have hw := pairLoop_hwt (cutFermionFibre pd R Mv) (cutPlainF pd R Mv) (cutPlainR pd R Pl) ω hωR.mem x y qw
    (hwtR x) f
  rw [Finset.sum_congr rfl fun b _ => congrArg _ (hf' b), Finset.sum_congr rfl fun x' _ => hf' x']
  erw [hw]
  rw [star_inv₀, star_star, ← mul_assoc, inv_mul_cancel₀ hqw, one_mul]

end FermionGeneric

section FermionCut

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Symmetric.CodeOpeningData SymPlGH.ComplexDagger
open SymPlGH.CompactOpening SymPlGH.IdempotentCompletion SymPlGH.Tensor.Opening SymPlGH.Evaluation.Frames
open SymPlGH.NeutralReconstruction
open SymPlGH.Evaluation.Ordinary.Palette (PLetter statePalette stateCutReading statePaletteReading
  statePaletteReading_unitDetects statePalettePoints stateNeutralι stateNeutralEven stateNeutralObj
  stateNeutralEvenMul stateNeutralEvenUnit stateDatum tagGrade tagGrade_bijective LineExtra lineExtraMat
  LineCodePasses liftFamilyInput stateCutPoints)
open OrderedCoordinateMatrix Matrix SymPlGH.Algebra.SuperStar FinSuperStarAlgebra
open SymPlGH.CopyPartition (SpecialDaggerFrobeniusMatrix)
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
attribute [local instance] gradeSplitInst1 gradeSplitInst2 gradeSplitInst3 gradeSplitInst4 gradeSplitInst5
  gradeSplitInst6 gradeSplitInst7 gradeSplitInst8 gradeSplitInst9 gradeSplitInst10 gradeSplitInst11
attribute [local instance] extrasJBraided extrasτ_monoidal
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]

set_option hygiene false in
local notation "Pd" => physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀
set_option hygiene false in
local notation "Wd" => physWords Lf hdiag scale frt hr₀ hrh₀ hW₀

variable {C : Type} [Category.{0} C] [MonoidalCategory C] [BraidedCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [RigidCategory C] [IsIdempotentComplete C]
  {Γ : Type} [CommGroup Γ] [Fintype Γ] {G : GradeProjectors C Γ} {T : G.toStructuralGrading.Balanced}
  {monodromy : ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom =
    ∑ a, ∑ b, T.phase a b • ((G.projection a).app X ⊗ₘ (G.projection b).app Y)}
  (Ssym : SymmetryInput G T monodromy) {dC : MonoidalDagger C}
variable {Pc : Type} [Category.{0} Pc] [Preadditive Pc] [Linear ℂ Pc] [MonoidalCategory Pc]
  [MonoidalPreadditive Pc] [MonoidalLinear ℂ Pc] {paletteDagger : MonoidalDagger Pc}
  (A : C ⥤ Pc) [A.Monoidal] [A.Additive] [A.Linear ℂ]
  {J' : G.Even T ⥤ Center Pc} [J'.Braided]
  (Kf : DaggerFibre (dC.fullSubcategory (G.evenProperty T)) paletteDagger (centralImage J') Ssym.fib)
  (passageUnitary : ∀ (X : G.Even T) (Y : Pc), paletteDagger.adjoint (centralPassage J' X Y).hom =
    (centralPassage J' X Y).inv)
  (τ : centralImage J' ≅ centralImage (G.evenCenter T) ⋙ A) [NatTrans.IsMonoidal τ.hom]
  (N : CStarNorm (daggerMonoidalOpened Kf passageUnitary).toComplexDagger) [N.TensorContractive]
  (Sel : CompletedOrbitSelection (completedProjectionNorm N)
    (InvertibleLabel (Karoubi (Opened (centralImage (GradeProjectors.evenCenter G T)) Ssym.fib))))
  (R : GeneratedReading paletteDagger (statePalette Pd Wd)) (hR : R.UnitDetects)
  {D : ℕ} (O : OpenedPoints paletteDagger (R.w (.letter none)) D)

set_option hygiene false in
local notation "lgrG" => (GradeProjectors.toStructuralGrading (GradeProjectors.karoubi (GradeProjectors.opened
  (GradeProjectors.evenCenter G T) Ssym.fib G (GradeProjectors.evenCenter_neutral G T)))).labelGrade
    (openedKaroubiUnit_scalarSimple (GradeProjectors.evenCenter G T) Ssym.fib)

/-- **The reading at the cut as a reading of the category of the labels of a fermion of the cut**: the reading
`stateCutReading` at a selected orbit, with the structures of its category read off the move of the fermion. -/
def stateCutReadingF (squares : ∀ {X Y : (completedProjectionNorm N).Completed} (f : X ⟶ Y),
      ∃ g : X ⟶ X, f ≫ (completedProjectionNorm N).dagger.adjoint f =
        g ≫ (completedProjectionNorm N).dagger.adjoint g) (cf : CutFermion Sel squares) :
    MoveReading cf.move (statePalette Pd Wd) := by
  kernel_exact Palette.stateCutReading Pd Wd Kf passageUnitary N Sel R hR

/-- The Hom spaces of the pointed cut category of a selected orbit are finite dimensional, as those of the category
of the reading `stateCutReadingF`. -/
theorem stateCutF_readingFiniteHoms (squares : ∀ {X Y : (completedProjectionNorm N).Completed} (f : X ⟶ Y),
      ∃ g : X ⟶ X, f ≫ (completedProjectionNorm N).dagger.adjoint f =
        g ≫ (completedProjectionNorm N).dagger.adjoint g) (cf : CutFermion Sel squares) :
    ReadingFiniteHoms (stateCutReadingF Ssym Kf passageUnitary N Sel R hR squares cf) := by
  kernel_exact Palette.orbitCut_finiteHomsAt Ssym Kf passageUnitary N Sel squares

set_option hygiene false in
local notation "SRF" => stateCutReadingF Ssym Kf passageUnitary N Sel R hR squares cf
set_option hygiene false in
local notation "finF" => stateCutF_readingFiniteHoms Ssym Kf passageUnitary N Sel R hR squares cf

/-- **Lemma 17.24, last sentence, at the cut on the fermionic fibre**: at a selected orbit with a fermion `cf` of the
cut, under the inputs of the weights of the record cup at the labels of the fermion (those of `cutWeightOf`), for
every map `N` of code legs the loop of `N` in the record cup `ω` divided by `D z` is a map of code legs whose reading
at every pair `x` and every point `w` is the mean over the pairs of the readings of `N`. -/
theorem cutF_loop_mean_at_cut (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (hZalg : ∀ r a, IsAlgebraic ℚ (pd.Z.iso r a)) (hZproj : pd.Z.proj = Palette.statePZ Pd Wd)
    (hS : StructuralPointedPalette Ssym)
    (hL : ∀ x, Sel.labels.obj x = (completedProjectionFunctor (daggerMonoidalOpened Kf passageUnitary) N).obj
      ((IdempotentCompletion.liftFunctor (mapOpened (centralImage (GradeProjectors.evenCenter G T))
        (centralImage J') A τ Ssym.fib)).obj x.obj))
    (squares : ∀ {X Y : (completedProjectionNorm N).Completed} (f : X ⟶ Y),
      ∃ g : X ⟶ X, f ≫ (completedProjectionNorm N).dagger.adjoint f =
        g ≫ (completedProjectionNorm N).dagger.adjoint g)
    (tg : Fin D → Γ) (V : C)
    (hpin : ∀ t, ∃ (Y : Pc) (a : R.w (.letter (some CompiledLetter.even)) ⟶ Y) (c : ℂ) (u : Y ⟶ A.obj V)
      (v : A.obj V ⟶ Y) (b : Y ⟶ R.w (.letter (some CompiledLetter.even))),
      pin paletteDagger (R.G (Palette.stateReadA Pd Wd) ≫
          (R.e (.letter none) (.letter (some CompiledLetter.even))).hom) (O.pt t) =
        a ≫ (c • (u ≫ A.map ((G.projection (tg t)).app V) ≫ v)) ≫ b)
    (cf : CutFermion Sel squares)
    {fl : InvertibleLabel (Karoubi (Opened (centralImage (GradeProjectors.evenCenter G T)) Ssym.fib))}
    (hf : (GradeProjectors.toStructuralGrading (GradeProjectors.karoubi (GradeProjectors.opened
          (GradeProjectors.evenCenter G T) Ssym.fib G (GradeProjectors.evenCenter_neutral G T)))).NeutralFermion
        (openedKaroubiBalancedOfMonodromySum (GradeProjectors.evenCenter G T) Ssym.fib T G
          (GradeProjectors.evenCenter_neutral G T) (GradeProjectors.evenCenter_neutral G T)
          (GradeProjectors.evenCenter_even G T) (G.evenCenter_passage T) monodromy)
        (openedKaroubiUnit_scalarSimple (GradeProjectors.evenCenter G T) Ssym.fib) fl)
    (hσe : (orbitRosterPointed Sel squares).labelShift cf.square =
      (letI := Sel.finiteLabels
       letI := completedUnitAction (completedProjectionNorm N) Sel.dagger Sel.dagger_eq Sel.labels.obj
         Sel.labels.inverse Sel.labels.unitIso Sel.labels.tensorIso
       rosterShift Sel fl))
    (hcent : OrbitUnitCentral Sel (Sel.labels.obj fl))
    (τl : Fin D → InvertibleLabel (Karoubi (Opened (centralImage (GradeProjectors.evenCenter G T)) Ssym.fib)))
    (hτl : ∀ t, lgrG (τl t) = tg t)
    (hτ : Function.Bijective fun ts : Fin D × Bool => cond ts.2 (fl * τl ts.1) (τl ts.1))
    (c z : ℂ)
    (hid0 : ∀ t, (c • Palette.statePinA Pd Wd R O t) ≫ (c • Palette.statePinA Pd Wd R O t) =
      c • Palette.statePinA Pd Wd R O t)
    (hor0 : ∀ t s, t ≠ s → (c • Palette.statePinA Pd Wd R O t) ≫ (c • Palette.statePinA Pd Wd R O s) = 0)
    (had0 : ∀ t, paletteDagger.adjoint (c • Palette.statePinA Pd Wd R O t) = c • Palette.statePinA Pd Wd R O t)
    (hto0 : ∑ t, c • Palette.statePinA Pd Wd R O t = 𝟙 _)
    (hpal : ∀ t, (R.e₀.inv ≫ R.G (Palette.stateCupA Pd Wd)) ≫
      ((R.e (Word.letter (some CompiledLetter.even : PLetter Lf.period))
          (Word.letter (some CompiledLetter.even : PLetter Lf.period))).hom ≫
        ((c • Palette.statePinA Pd Wd R O t) ▷ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))) ≫
        (R.e (Word.letter (some CompiledLetter.even : PLetter Lf.period))
          (Word.letter (some CompiledLetter.even : PLetter Lf.period))).inv) ≫
        paletteDagger.adjoint (R.e₀.inv ≫ R.G (Palette.stateCupA Pd Wd)) = z • 𝟙 _)
    (hzq : (Fintype.card (Fin D) : ℂ) * z ≠ 0)
    {Dp : ℕ} (Oc : ReadingOpenedPoints (SRF) ((cutReadingB pd (SRF)).w (.letter none)) Dp)
    (hO : OpsLiteral (cutCodeFibreFAt pd (SRF) cf.move Oc finF) (cutOpsB pd))
    (ω : Mat (cutPalB pd).dim .empty (.tensor (Word.letter (some CompiledLetter.even : PLetter Lf.period))
      (Word.letter (some CompiledLetter.even : PLetter Lf.period)))) (hωR : RReal ω)
    (heq : ω = (Palette.recordZCupA pd.Z).1)
    (m : ℕ) (Nm : Mat (cutPalB pd).dim (kWord (ι := CompiledLetter Lf.period) m) .empty) (hNm : RReal Nm) :
    ∃ M' : Mat (cutPalB pd).dim (kWord (ι := CompiledLetter Lf.period) m) .empty, ∃ hM' : RReal M',
      ∀ (x : cf.Pairs) (w : PIdx Dp (kWord (ι := CompiledLetter Lf.period) m)),
        rval (cutCodeFibreFAt pd (SRF) cf.move Oc finF) x M' hM'.mem w =
          (Fintype.card cf.Pairs : ℂ)⁻¹ * ∑ x', rval (cutCodeFibreFAt pd (SRF) cf.move Oc finF) x' Nm hNm.mem w := by
  refine cutF_loop_mean_at_every_label (fin := finF) hO ω hωR heq (Palette.cutFermionLeftPoint Sel squares cf) ?_
    ((Fintype.card (Fin D) : ℂ) * z) hzq ?_ m Nm hNm
  · kernel_exact Palette.cutFermion_hsc Sel squares cf fl hσe hcent
  · intro x
    kernel_exact cutWeightOf (Pg := Pd) (wg := Wd) (Ssym := Ssym) (A := A) (Kf := Kf) (passageUnitary := passageUnitary)
      (τ := τ) (N := N) (Sel := Sel) (R := R) (hR := hR) (O := O) (hS := hS) (hL := hL) (squares := squares)
      (fin := Palette.orbitCut_finiteHomsAt Ssym Kf passageUnitary N Sel squares) (tg := tg) (V := V) (hpin := hpin)
      (cf := cf) (hf := hf) (hσe := hσe) (hcent := hcent) (τl := τl) (hτl := hτl) (hτ := hτ) (c := c) (z := z)
      (hid0 := hid0) (hor0 := hor0) (had0 := had0) (hto0 := hto0) (hpal := hpal) (x₀ := x) pd.Z hZalg hZproj

end FermionCut

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
