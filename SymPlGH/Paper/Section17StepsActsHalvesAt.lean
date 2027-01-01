module

public import SymPlGH.Paper.Section17StepsUnitsQueerAt
public import SymPlGH.Paper.Section17StepsActsSlotsAll
public import SymPlGH.Paper.Section17StepsUnitsAtCutAt

/-!
# Lemma 17.21 (i), the two actions, and (iv), at every fermionic cut, by the type of the graded blocks

At the quantifiers of `CutFermionSharedG`, for graded blocks of dimension `B²` (`acts_half_matrix_at`, from
`units_matrix_at`) and of dimension `2 B²` (`acts_half_queer_at`, from `units_queer_at`), the shared data of the records
exist with a chart and scales at which matrix units of the algebra of grade zero act on the fibre over the pairs, the
two actions on the colour wire between any two face labels commuting and respecting adjoints, and the odd wire and its
reverse between any two face labels having a row slot, a multiplicity slot and a column slot.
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
/-- Closes `Nonempty (ActsHalfMatrix …)` from `Nonempty (UnitsSharedM …)`: applies `actsHalfMatrix_of`, with the arguments of the
type of the given data, inside the given `Nonempty`. -/
local elab "finish_half_matrix " hsh:ident : tactic => withMainContext do
  let goal ← getMainGoal
  let gty := (← instantiateMVars (← goal.getType)).consumeMData
  unless gty.isAppOfArity ``Nonempty 1 do throwError "finish_half: goal is not Nonempty: {gty}"
  let hshE := mkFVar (← getFVarId hsh)
  let nty := (← instantiateMVars (← inferType hshE)).consumeMData
  unless nty.isAppOfArity ``Nonempty 1 do throwError "finish_half: not a Nonempty: {nty}"
  let α := nty.appArg!
  let mut sty := α.consumeMData
  for _ in [:12] do
    if sty.getAppFn.isConstOf ``UnitsSharedM then break
    sty := (mkAppN sty.getAppFn.consumeMData sty.getAppArgs).headBeta.consumeMData
  unless sty.getAppFn.isConstOf ``UnitsSharedM do
    throwError "finish_half: unexpected head {sty.getAppFn} {sty.getAppNumArgs}"
  let a := sty.getAppArgs
  let β := gty.appArg!
  let u ← getLevel α
  let v ← getLevel β
  let f ← withLocalDeclD `us α fun us =>
    mkLambdaFVars #[us] (mkApp2 (mkConst ``Nonempty.intro [v]) β
      (mkAppN (mkConst ``actsHalfMatrix_of) (a ++ #[us])))
  goal.assign (ShareCommon.shareCommon' (mkAppN (mkConst ``Nonempty.elim [u]) #[α, gty, hshE, f]))
  replaceMainGoal []

/-- **Lemma 17.21 (i), the two actions, and (iv) at every fermionic cut, for graded blocks of dimension `B²`.** -/
theorem acts_half_matrix_at :
    CutFermionSharedG (Φ := liftTypedFamily Lf (Pd).hdiag (Pd).scale (Pd).frt)
      (Kin := SymPlGH.Evaluation.Ordinary.Palette.liftFamilyInput Pd) Pd Wd
      (@ActsHalfMatrix q P Lf hdiag scale frt r₀ hr₀ hrh₀ hW₀ _) := by
  have hu := units_matrix_at Lf hdiag scale frt hr₀ hrh₀ hW₀
  intro Kc hG char D₁ hK hr hcr hLC G hlabel hZ iR iI fin T' monodromy Ssym hS sq hfib hInc fibreAdjoint
    fibreTensor fibreUnit Kf passageUnitary hpassage hτu hA hU hT hKf N iN S squares hL fl hf cf hco Bf m m' U V M e hP
    hpU hpV n eqv laws hn Zb Dk hk
  note_app h := (hu) Kc hG char D₁ hK hr hcr hLC G hlabel hZ iR iI fin T' monodromy Ssym hS sq hfib hInc
      fibreAdjoint fibreTensor fibreUnit Kf passageUnitary hpassage hτu hA hU hT hKf N iN S squares hL fl hf cf hco Bf
      m m' U V M e hP hpU hpV n eqv laws hn Zb Dk hk
  finish_half_matrix h

open Lean Meta Elab Tactic in
/-- Closes `Nonempty (ActsHalfQueer …)` from `Nonempty (UnitsSharedQ …)`: applies `actsHalfQueer_of`, with the arguments of the
type of the given data, inside the given `Nonempty`. -/
local elab "finish_half_queer " hsh:ident : tactic => withMainContext do
  let goal ← getMainGoal
  let gty := (← instantiateMVars (← goal.getType)).consumeMData
  unless gty.isAppOfArity ``Nonempty 1 do throwError "finish_half: goal is not Nonempty: {gty}"
  let hshE := mkFVar (← getFVarId hsh)
  let nty := (← instantiateMVars (← inferType hshE)).consumeMData
  unless nty.isAppOfArity ``Nonempty 1 do throwError "finish_half: not a Nonempty: {nty}"
  let α := nty.appArg!
  let mut sty := α.consumeMData
  for _ in [:12] do
    if sty.getAppFn.isConstOf ``UnitsSharedQ then break
    sty := (mkAppN sty.getAppFn.consumeMData sty.getAppArgs).headBeta.consumeMData
  unless sty.getAppFn.isConstOf ``UnitsSharedQ do
    throwError "finish_half: unexpected head {sty.getAppFn} {sty.getAppNumArgs}"
  let a := sty.getAppArgs
  let β := gty.appArg!
  let u ← getLevel α
  let v ← getLevel β
  let f ← withLocalDeclD `us α fun us =>
    mkLambdaFVars #[us] (mkApp2 (mkConst ``Nonempty.intro [v]) β
      (mkAppN (mkConst ``actsHalfQueer_of) (a ++ #[us])))
  goal.assign (ShareCommon.shareCommon' (mkAppN (mkConst ``Nonempty.elim [u]) #[α, gty, hshE, f]))
  replaceMainGoal []

/-- **Lemma 17.21 (i), the two actions, and (iv) at every fermionic cut, for graded blocks of dimension `2 B²`.** -/
theorem acts_half_queer_at :
    CutFermionSharedG (Φ := liftTypedFamily Lf (Pd).hdiag (Pd).scale (Pd).frt)
      (Kin := SymPlGH.Evaluation.Ordinary.Palette.liftFamilyInput Pd) Pd Wd
      (@ActsHalfQueer q P Lf hdiag scale frt r₀ hr₀ hrh₀ hW₀ _) := by
  have hu := units_queer_at Lf hdiag scale frt hr₀ hrh₀ hW₀
  intro Kc hG char D₁ hK hr hcr hLC G hlabel hZ iR iI fin T' monodromy Ssym hS sq hfib hInc fibreAdjoint
    fibreTensor fibreUnit Kf passageUnitary hpassage hτu hA hU hT hKf N iN S squares hL fl hf cf hco Bf m m' U V M e hP
    hpU hpV n eqv laws hn Zb Dk hk
  note_app h := (hu) Kc hG char D₁ hK hr hcr hLC G hlabel hZ iR iI fin T' monodromy Ssym hS sq hfib hInc
      fibreAdjoint fibreTensor fibreUnit Kf passageUnitary hpassage hτu hA hU hT hKf N iN S squares hL fl hf cf hco Bf
      m m' U V M e hP hpU hpV n eqv laws hn Zb Dk hk
  finish_half_queer h

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
