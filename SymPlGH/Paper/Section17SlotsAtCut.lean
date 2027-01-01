module

public import SymPlGH.Paper.Section17SlotsAtCutShared
public import SymPlGH.Paper.Section17SlotsCutKarCoReading
public import SymPlGH.Paper.Section17GradingPalette
public import SymPlGH.Paper.Section17StepsUnitsAtCutAt
public import SymPlGH.Paper.Section17StepsUnitsQueerAt
public import SymPlGH.Paper.Section17StepsActsHalvesTypedAt

/-!
# Lemma 17.21 (slots, and closed values as traces) at every fermionic cut

At the quantifiers of `CutFermionSharedG`, one shared datum of the records carries all four clauses of Lemma 17.21 in
the fibre over the pairs at the cut (`SlotsAll`, `slots_at_cut`):

* (i) for every grade `γ` and every face label `a`, the part of grade `γ` of the colour wire between `a` and `γ a`:
  the two actions of the algebra of grade zero commute and respect adjoints, the bijection `ρ` of the blocks with
  `dim Q_{jj'} = [ρ j = j']`, the halves of the Clifford summands, and the inner product `c_j tr(x* y)`, `c_j > 0`
  (`SlotsPropM`, `SlotsPropQ`, from `cutF_colourWire_bij` and `cutF_colourWire_bij_halves`);
* (ii), (iii) the closures as partial traces and the moment lines (`ClosuresProp`);
* (iv) the slots of the odd wire and its reverse (`ProjSlots`).

The grade pins (`stateCut_fermionCutPins_full`) and the scaled coisometry of the grade factors
(`statePaletteCut_coisometry`, Lemma 17.15(a)) supply the inputs of the bijection; the type of the graded blocks
(dimension `B²` or `2 B²`) selects the matrix-unit vectors (`units_matrix_at`, `units_queer_at`).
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
/-- Closes `Nonempty (SlotsAll …)` from the grade pins `pins` and the local data of the quantifiers of
`CutFermionSharedG` (`Kc` … `hk`, in their order): the matrix-unit vectors of both types and the half for blocks of
dimension `B²` (`units_matrix_at`, `units_queer_at`, `acts_half_matrix_typed_at`), the scaled coisometry of the grade
factors of the palette (`statePalette_coisometryFamily`, Lemma 17.15(a)) carried to the cut (`karCo_from_reading`), all
applied to the arguments of the target, and `slotsAll_typed` to these. The kernel checks the application. -/
local elab "finish_slots " xs:ident,* : tactic => withMainContext do
  let ys ← xs.getElems.mapM fun x => getFVarId x
  let zs := ys.map mkFVar
  unless zs.size == 59 do throwError "finish_slots: expected 59 names"
  let pins := zs[0]!
  let b := zs.extract 1 59
  let goal ← getMainGoal
  let gt := (← instantiateMVars (← goal.getType)).consumeMData
  unless gt.isAppOfArity ``Nonempty 1 do throwError "finish_slots: expected Nonempty"
  let mut st := gt.appArg!.consumeMData
  for _ in [:12] do
    if st.getAppFn.isConstOf ``SlotsAll then break
    st := (mkAppN st.getAppFn.consumeMData st.getAppArgs).headBeta.consumeMData
  unless st.getAppFn.isConstOf ``SlotsAll do throwError "finish_slots: unexpected target head {st.getAppFn}"
  let a := st.getAppArgs
  unless a.size == 51 do throwError "finish_slots: unexpected SlotsAll arity {a.size}"
  let rd := a[19]!.consumeMData
  unless rd.getAppFn.isConstOf ``stateCutReading do throwError "finish_slots: unexpected cut reading {rd.getAppFn}"
  let r := rd.getAppArgs
  let n := r.size
  unless n ≥ 14 do throwError "finish_slots: short cut reading"
  let pr := r[n - 2]!.consumeMData
  unless pr.getAppFn.isConstOf ``statePaletteReading do
    throwError "finish_slots: unexpected palette reading {pr.getAppFn}"
  let p := pr.getAppArgs
  let full := a.extract 0 11 ++ b
  for nm in [``units_matrix_at, ``units_queer_at, ``acts_half_matrix_typed_at] do
    let t := (← getConstInfo nm).type
    unless t.getForallBinderNames.length ≥ 11 do throwError "finish_slots: short producer {nm}"
  let hm := mkAppN (mkConst ``units_matrix_at) full
  let hq := mkAppN (mkConst ``units_queer_at) full
  let ht := mkAppN (mkConst ``acts_half_matrix_typed_at) full
  unless p.size == 15 do throwError "finish_slots: unexpected palette reading arity {p.size}"
  let base := ``SymPlGH.Paper.Section17.statePalette_coisometryFamily
  let bi ← getConstInfo base
  let ba := p ++ #[b[8]!, b[4]!, b[11]!, b[12]!, b[5]!, b[9]!]
  unless ba.size == bi.type.getForallBinderNames.length do
    throwError "finish_slots: base coisometry binders {bi.type.getForallBinderNames}"
  let bc := mkAppN (mkConst base) ba
  let bt := bi.type.getForallBody.consumeMData
  let k := bt.getAppArgs[bt.getAppNumArgs - 2]!.instantiateRev ba
  let so := a[30]!.consumeMData
  unless so.getAppFn.isConstOf ``SymPlGH.Evaluation.Ordinary.Palette.stateCutPoints && so.getAppNumArgs == 40 do
    throwError "finish_slots: unexpected cut points {so.getAppFn} {so.getAppNumArgs}"
  let sa := so.getAppArgs
  let wr := ``SymPlGH.Paper.Section17.karCo_from_reading
  let wi ← getConstInfo wr
  unless wi.levelParams.isEmpty do throwError "finish_slots: universe parameters"
  let ca := sa ++ #[a[20]!, a[46]!, k, a[47]!, bc]
  unless ca.size == wi.type.getForallBinderNames.length do
    throwError "finish_slots: wrapper arity {wi.type.getForallBinderNames.length} vs {ca.size}"
  let co := mkAppN (mkConst wr) ca
  let hty := (← getConstInfo ``slotsAll_typed).type
  unless a.size + 6 = hty.getForallBinderNames.length do
    throwError "finish_slots: {a.size} target arguments, {hty.getForallBinderNames.length} binders"
  let pf := mkAppN (mkConst ``slotsAll_typed) (a ++ #[k, hm, hq, pins, co, ht])
  goal.assign (ShareCommon.shareCommon' pf)
  replaceMainGoal []

set_option maxHeartbeats 8000000 in
/-- **Lemma 17.21 (slots, and closed values as traces) at every fermionic cut.** At every presentation with a nonzero
moment at an odd degree and at the quantifiers of `CutFermionSharedG`, the shared data of the records exist with, in
the fibre over the pairs at the cut (`SlotsAll`):

* (i) matrix-unit vectors of the algebra of grade zero acting on the left and on the right; for every grade `γ` and
  every face label `a`, on the part of grade `γ` of the colour wire between `a` and `γ a` the two actions commute and
  respect adjoints, there is a bijection `ρ` of the blocks with `dim Q_{jj'} = [ρ j = j']`, for Clifford summands `ρ`
  carries the two halves of a summand to the two halves of one summand, and on the summand `j` the inner product is
  `c_j tr(x* y)` for a number `c_j > 0`;
* (ii), (iii) the closures of the rows of colour wires, odd wires, their reverses and moment lines are partial traces,
  and a moment line has, for each face label `a`, a coordinate space of dimension one between `a` and one face label
  and zero between `a` and the others;
* (iv) the odd wire and its reverse between any two face labels have a row slot, a multiplicity slot and a column
  slot. -/
theorem slots_at_cut_core :
    CutFermionSharedG (Φ := liftTypedFamily Lf (Pd).hdiag (Pd).scale (Pd).frt)
      (Kin := SymPlGH.Evaluation.Ordinary.Palette.liftFamilyInput Pd) Pd Wd
      (@SlotsAll q P Lf hdiag scale frt r₀ hr₀ hrh₀ hW₀ _) := by
  intro Kc hG char D₁ hK hr hcr hLC G hlabel hZ iR iI fin T' monodromy Ssym hS sq hfib hInc fibreAdjoint
    fibreTensor fibreUnit Kf passageUnitary hpassage hτu hA hU hT hKf N iN S squares hL fl hf cf hco Bf m m' U V M e hP
    hpU hpV n eqv laws hn Zb Dk hk
  haveI := orbitCut_finiteHomsAtFibre Kf passageUnitary N S squares
  have pins := stateCut_fermionCutPins_full (Lf := Lf) (hdiag := hdiag) (scale := scale) (frt := frt) (hr₀ := hr₀)
    (hrh₀ := hrh₀) (hW₀ := hW₀) (Kc := Kc) (hG := hG) (char := char) (D₁ := D₁) (G := G) (hK := hK) (Ssym := Ssym)
    (Kf := Kf) (passageUnitary := passageUnitary) (N := N) (S := S) (hr := hr) (hlabel := hlabel)
    (squares := squares)
  finish_slots pins, Kc, hG, char, D₁, hK, hr, hcr, hLC, G, hlabel, hZ, iR, iI, fin, T', monodromy, Ssym, hS, sq, hfib,
    hInc, fibreAdjoint, fibreTensor, fibreUnit, Kf, passageUnitary, hpassage, hτu, hA, hU, hT, hKf, N, iN, S, squares,
    hL, fl, hf, cf, hco, Bf, m, m', U, V, M, e, hP, hpU, hpV, n, eqv, laws, hn, Zb, Dk, hk

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
