module

public import SymPlGH.Paper.Section17ReaderAdjGoal
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionSharedAtDef
public import SymPlGH.Paper.Section17LoopWeightsShared
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionMatrixInputsDef
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionQueerInputsDef
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionSuperInputsAt

/-!
# The input statements at the fermionic cut with the weights of the loop at every label (Lemma 17.24)

The statements of the shared data and of the inputs at the fermionic cut (`CutFermionSharedAt`,
`CutFermionMatrixInputsAt`, `CutFermionQueerInputsAt`, `CutFermionSuperInputsAt`), with the weights of the loop at every
label.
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
open SymPlGH.NeutralReconstruction
open SymPlGH.Evaluation.Ordinary.Palette (PLetter statePalette stateCutReading statePaletteReading
  statePaletteReading_unitDetects statePalettePoints stateNeutralι stateNeutralEven stateNeutralObj
  stateNeutralEvenMul stateNeutralEvenUnit stateDatum tagGrade tagGrade_bijective LineExtra lineExtraMat
  LineCodePasses liftFamilyInput stateCutPoints gradeIdxMul gradeIdxOne)
open OrderedCoordinateMatrix Matrix SymPlGH.Algebra.SuperStar FinSuperStarAlgebra
open SymPlGH.CopyPartition (SpecialDaggerFrobeniusMatrix)
open PlanarCounting.Statement SymPlGH.GHStatement

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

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

without_info_trees
open scoped Notation.Pd

without_info_trees
open scoped Notation.Wd

without_info_trees
variable {q : ℕ} {P : Presentation q}
  (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
  (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
  (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table))
  {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0) [NeZero Lf.period]

set_option maxHeartbeats 1700000 in
with_proofs_inline
without_info_trees
set_option maxHeartbeats 1700000 in
/-- **The shared data of the records assembly at the fermionic cut at every opening datum, with the weights of the loop
at every label**
(Lemmas 17.27 and 17.16): at every braided cut fermion over a neutral fermion label, super points of
the package form, graded blocks
and block dimension, at the reading, the opened points, the grade pins and the constant of the cut. -/
def CutFermionSharedAtW : Prop :=
  CutFermionSharedG (Φ := liftTypedFamily Lf (Pd).hdiag (Pd).scale (Pd).frt) (Kin := liftFamilyInput Pd) Pd Wd
    (@FermionCutSharedW q P Lf hdiag scale frt r₀ hr₀ hrh₀ hW₀ _)

without_info_trees
set_option maxHeartbeats 1700000 in
with_proofs_inline
/-- **The inputs at the fermionic cut of type M, with the weights of the loop at every label.** -/
def CutFermionMatrixInputsAtW : Prop :=
  CutFermionMatrixInputsG (Φ := liftTypedFamily Lf (Pd).hdiag (Pd).scale (Pd).frt) (Kin := liftFamilyInput Pd) Pd Wd
    (∃ I : CutRecordInputs (PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀),
      SymPlGH.Paper.Section17.cutRecordReadsAll I.toCutRecordCore)

without_info_trees
set_option maxHeartbeats 1700000 in
with_proofs_inline
/-- **The inputs at the fermionic cut of type Q, with the weights of the loop at every label.** -/
def CutFermionQueerInputsAtW : Prop :=
  CutFermionQueerInputsG (Φ := liftTypedFamily Lf (Pd).hdiag (Pd).scale (Pd).frt) (Kin := liftFamilyInput Pd) Pd Wd
    (∃ I : CutRecordInputs (PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀),
      SymPlGH.Paper.Section17.cutRecordReadsAll I.toCutRecordCore)

without_info_trees
set_option maxHeartbeats 1700000 in
with_proofs_inline
/-- **The inputs at the fermionic cut from super points of the neutral sector, with the weights of the loop at every label.** -/
def CutFermionSuperInputsAtW : Prop :=
  CutFermionSuperInputsG (Φ := liftTypedFamily Lf (Pd).hdiag (Pd).scale (Pd).frt) (Kin := liftFamilyInput Pd) Pd Wd
    (∃ I : CutRecordInputs (PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀),
      SymPlGH.Paper.Section17.cutRecordReadsAll I.toCutRecordCore)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
