module

public import SymPlGH.Paper.Section17StepsActsHalvesTypedAt
public import SymPlGH.Paper.Section17StepsActsHalvesAt

/-!
# Lemma 17.21 (i), the two actions, and (iv), at every fermionic cut

At the quantifiers of `CutFermionSharedG`, the half for blocks of dimension `B²` with the type of the graded blocks
(`acts_half_matrix_typed_at`) and the half for blocks of dimension `2 B²` (`acts_half_queer_at`) give the shared data
of the records with a chart and scales at which matrix units of the algebra of grade zero act on the fibre over the
pairs, the two actions on the colour wire between any two face labels commuting and respecting adjoints, and the odd
wire and its reverse between any two face labels having a row slot, a multiplicity slot and a column slot
(`acts_all_at`).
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
  LineCodePasses)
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

variable {q : ℕ} {P : Presentation q}
  (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
  (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
  (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table))
  {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0) [NeZero Lf.period]

set_option hygiene false in
local notation "Pd" => physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀
set_option hygiene false in
local notation "Wd" => physWords Lf hdiag scale frt hr₀ hrh₀ hW₀
set_option hygiene false in
local notation "Jx" => extrasJ G T' hZ
set_option hygiene false in
local notation "τx" => extrasτ G T' hZ



set_option hygiene false in
local notation "OCx" => orbitCutDagger (completedProjectionNorm N) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
set_option hygiene false in
local notation "SRx" => stateCutReading Pd Wd Kf passageUnitary N S (statePaletteReading Pd Wd Kc hG char D₁)
  (statePaletteReading_unitDetects Pd Wd Kc hG char D₁)
set_option hygiene false in
local notation "ιx" => (paletteOrbitCut Kf passageUnitary N S).map
  (Palette.stateNeutralSector Pd Wd Kc hG char D₁ G (G.projection_adjoint 1))
set_option hygiene false in
local notation "sΓ" => ((Real.sqrt ((Fintype.card G.Γ : ℕ) : ℝ) : ℝ) : ℂ)

set_option hygiene false in
local notation "SOx" => stateCutPoints Pd Wd Kf passageUnitary N S (statePaletteReading Pd Wd Kc hG char D₁)
  (statePaletteReading_unitDetects Pd Wd Kc hG char D₁) (statePalettePoints Pd Wd Kc hG char D₁ hK)

open Lean Meta Elab Tactic in
/-- Closes `Nonempty (ActsAll …)` from `Nonempty (ActsHalfMatrixT …)` and `Nonempty (ActsHalfQueer …)`: applies
`actsAll_of_two` with the arguments of the type of the first, inside the two `Nonempty`. -/
local elab "finish_two " hm:ident hq:ident : tactic => withMainContext do
  let goal ← getMainGoal
  let gty := (← instantiateMVars (← goal.getType)).consumeMData
  let hmE := mkFVar (← getFVarId hm)
  let hqE := mkFVar (← getFVarId hq)
  let mty := (← instantiateMVars (← inferType hmE)).consumeMData
  let qty := (← instantiateMVars (← inferType hqE)).consumeMData
  unless mty.isAppOfArity ``Nonempty 1 && qty.isAppOfArity ``Nonempty 1 do throwError "finish_two: not Nonempty"
  let αm := mty.appArg!
  let αq := qty.appArg!
  let mut sty := αm.consumeMData
  for _ in [:12] do
    if sty.getAppFn.isConstOf ``ActsHalfMatrixT then break
    sty := (mkAppN sty.getAppFn.consumeMData sty.getAppArgs).headBeta.consumeMData
  unless sty.getAppFn.isConstOf ``ActsHalfMatrixT do
    throwError "finish_two: unexpected head {sty.getAppFn} {sty.getAppNumArgs}"
  let a := sty.getAppArgs
  let um ← getLevel αm
  let uq ← getLevel αq
  let f ← withLocalDeclD `aM αm fun aM => do
    let g ← withLocalDeclD `aQ αq fun aQ =>
      mkLambdaFVars #[aQ] (mkAppN (mkConst ``actsAll_of_two) (a ++ #[aM, aQ]))
    mkLambdaFVars #[aM] (mkAppN (mkConst ``Nonempty.elim [uq]) #[αq, gty, hqE, g])
  goal.assign (ShareCommon.shareCommon' (mkAppN (mkConst ``Nonempty.elim [um]) #[αm, gty, hmE, f]))
  replaceMainGoal []

/-- **Lemma 17.21 (i), the two actions, and (iv) at every fermionic cut.** At the quantifiers of `CutFermionSharedG`
the shared data of the records exist with a chart and scales at which matrix units of the algebra of grade zero act on
the fibre over the pairs at the cut, the left and the right actions on the colour wire between any two face labels
commuting and respecting adjoints, and the odd wire and its reverse between any two face labels having a row slot, a
multiplicity slot and a column slot (`ActsAll`), for both types of the graded blocks. -/
theorem acts_all_at :
    CutFermionSharedG (Φ := liftTypedFamily Lf (Pd).hdiag (Pd).scale (Pd).frt)
      (Kin := SymPlGH.Evaluation.Ordinary.Palette.liftFamilyInput Pd) Pd Wd
      (@ActsAll q P Lf hdiag scale frt r₀ hr₀ hrh₀ hW₀ _) := by
  have hum := acts_half_matrix_typed_at Lf hdiag scale frt hr₀ hrh₀ hW₀
  have huq := acts_half_queer_at Lf hdiag scale frt hr₀ hrh₀ hW₀
  intro Kc hG char D₁ hK hr hcr hLC G hlabel hZ iR iI fin T' monodromy Ssym hS sq hfib hInc fibreAdjoint
    fibreTensor fibreUnit Kf passageUnitary hpassage hτu hA hU hT hKf N iN S squares hL fl hf cf hco Bf m m' U V M e hP
    hpU hpV n eqv laws hn Zb Dk hk
  note_app hm := (hum) Kc hG char D₁ hK hr hcr hLC G hlabel hZ iR iI fin T' monodromy Ssym hS sq hfib hInc
      fibreAdjoint fibreTensor fibreUnit Kf passageUnitary hpassage hτu hA hU hT hKf N iN S squares hL fl hf cf hco Bf
      m m' U V M e hP hpU hpV n eqv laws hn Zb Dk hk
  note_app hq := (huq) Kc hG char D₁ hK hr hcr hLC G hlabel hZ iR iI fin T' monodromy Ssym hS sq hfib hInc
      fibreAdjoint fibreTensor fibreUnit Kf passageUnitary hpassage hτu hA hU hT hKf N iN S squares hL fl hf cf hco Bf
      m m' U V M e hP hpU hpV n eqv laws hn Zb Dk hk
  finish_two hm hq

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
