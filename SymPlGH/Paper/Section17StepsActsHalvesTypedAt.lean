module

public import SymPlGH.Paper.Section17StepsActsAssembly
public import SymPlGH.Paper.Section17StepsUnitsAtCutAt

/-!
# The half of Lemma 17.21 (i) and (iv) for blocks of dimension `B²`, with the type of the graded blocks

At the quantifiers of `CutFermionSharedG`, the graded blocks of the coordinate superalgebra of the super points have
dimension `B²` or `2 B²` (`SuperPoints.of_blockTypes`), and for blocks of dimension `B²` the matrix-unit vectors of
`units_matrix_at` give the two actions on the colour wire and the slots of the odd wire (`acts_half_matrix_typed_at`).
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
/-- Closes `Nonempty (ActsHalfMatrixT …)` from data `us` of `UnitsSharedM` and the type of the blocks `hty`: applies
`actsHalfMatrixT_of` with the arguments of the type of `us`. -/
local elab "finish_typed " xs:ident,* : tactic => withMainContext do
  let ys ← xs.getElems.mapM fun x => getFVarId x
  let vs := ys.map mkFVar
  let goal ← getMainGoal
  let gty := (← instantiateMVars (← goal.getType)).consumeMData
  unless gty.isAppOfArity ``Nonempty 1 do throwError "finish_typed: goal is not Nonempty: {gty}"
  let mut sty := (← instantiateMVars (← inferType vs[0]!)).consumeMData
  for _ in [:12] do
    if sty.getAppFn.isConstOf ``UnitsSharedM then break
    sty := (mkAppN sty.getAppFn.consumeMData sty.getAppArgs).headBeta.consumeMData
  unless sty.getAppFn.isConstOf ``UnitsSharedM do
    throwError "finish_typed: unexpected head {sty.getAppFn} {sty.getAppNumArgs}"
  let β := gty.appArg!
  let v ← getLevel β
  let pf := mkApp2 (mkConst ``Nonempty.intro [v]) β (mkAppN (mkConst ``actsHalfMatrixT_of) (sty.getAppArgs ++ vs))
  goal.assign (ShareCommon.shareCommon' pf)
  replaceMainGoal []

open Lean Meta Elab Tactic in
/-- `note_types h := us, …` adds `h`, the type of the graded blocks from `blockTypes_of_pins` with the arguments of the
type of the data `us` of `UnitsSharedM`. -/
local elab "note_types " h:ident " := " xs:ident,* : tactic => withMainContext do
  let ys ← xs.getElems.mapM fun x => getFVarId x
  let vs := ys.map mkFVar
  let mut sty := (← instantiateMVars (← inferType vs[0]!)).consumeMData
  for _ in [:12] do
    if sty.getAppFn.isConstOf ``UnitsSharedM then break
    sty := (mkAppN sty.getAppFn.consumeMData sty.getAppArgs).headBeta.consumeMData
  unless sty.getAppFn.isConstOf ``UnitsSharedM do
    throwError "note_types: unexpected head {sty.getAppFn} {sty.getAppNumArgs}"
  let pf := mkAppN (mkConst ``blockTypes_of_pins) (sty.getAppArgs ++ vs.extract 1 vs.size)
  let ty ← inferType pf
  let g ← getMainGoal
  let g' ← g.assert h.getId ty pf
  let (_, g'') ← g'.intro1P
  replaceMainGoal [g'']

/-- **The half of Lemma 17.21 (i) and (iv) for blocks of dimension `B²`, with the type of the graded blocks, at every
fermionic cut** (`ActsHalfMatrixT`). -/
theorem acts_half_matrix_typed_at :
    CutFermionSharedG (Φ := liftTypedFamily Lf (Pd).hdiag (Pd).scale (Pd).frt)
      (Kin := SymPlGH.Evaluation.Ordinary.Palette.liftFamilyInput Pd) Pd Wd
      (@ActsHalfMatrixT q P Lf hdiag scale frt r₀ hr₀ hrh₀ hW₀ _) := by
  have hpin := cutFermionSuperPinsAt_of Lf hdiag scale frt hr₀ hrh₀ hW₀
    (cutSectorVacPinAt Lf hdiag scale frt hr₀ hrh₀ hW₀)
  have hum := units_matrix_at Lf hdiag scale frt hr₀ hrh₀ hW₀
  intro Kc hG char D₁ hK hr hcr hLC G hlabel hZ iR iI fin T' monodromy Ssym hS sq hfib hInc fibreAdjoint
    fibreTensor fibreUnit Kf passageUnitary hpassage hτu hA hU hT hKf N iN S squares hL fl hf cf hco Bf m m' U V M e hP
    hpU hpV n eqv laws hn Zb Dk hk
  note_app hm := (hum) Kc hG char D₁ hK hr hcr hLC G hlabel hZ iR iI fin T' monodromy Ssym hS sq hfib hInc
      fibreAdjoint fibreTensor fibreUnit Kf passageUnitary hpassage hτu hA hU hT hKf N iN S squares hL fl hf cf hco Bf
      m m' U V M e hP hpU hpV n eqv laws hn Zb Dk hk
  haveI := orbitCut_finiteHomsAtFibre Kf passageUnitary N S squares
  note_app hp := (hpin) Kc hG char D₁ hK hr hcr hLC G hlabel hZ iR iI fin T' monodromy Ssym hS sq hfib hInc
      fibreAdjoint fibreTensor fibreUnit Kf passageUnitary hpassage hτu hA hU hT hKf N iN S squares hL fl hf cf hco Bf
      m m' U V M e hP hpU hpV n eqv laws hn
  have hs : (sΓ) ≠ 0 := by
    have hpos : 0 < Fintype.card G.Γ := Fintype.card_pos
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hpos)).ne'
  refine Nonempty.elim hm fun us => ?_
  refine hp.2.2.2.elim fun c₀ hq => ?_
  have h₁f := hp.1
  have hε := hp.2.1
  have h1 := hp.2.2.1
  have hvpin := hq.1
  have hc₀ := hq.2.1
  have hX := hq.2.2.1
  have hscale := hq.2.2.2
  note_types hty := us, hs, h₁f, hε, c₀, hvpin, hc₀, hX, hscale, h1
  finish_typed us, hty, hk

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
