module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionSuperPins
public import SymPlGH.Evaluation.Ordinary.Palette.StateNeutralFermionVac
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The range projection of the neutral sector at the cut is the read vacuum pin

Lemmas 17.15, 17.16 and 17.19. At every opening datum the
vacuum point of the lifted input is the vacuum point of the code (`liftFamilyInput_point`), the vacuum label is the
label of the neutral grade and the grades have the rank of the atoms (`stateGrades_label_one`, `stateGrades_d`), so the
image of the range projection of the neutral sector at the pointed cut category is the read vacuum pin
(`stateCutSector_range_vacPin`, `stateCutReading_G`): `cutSectorVacPinAt`.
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
  LineCodePasses liftFamilyInput)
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


without_info_trees
open scoped Notation.Pd

without_info_trees
open scoped Notation.Wd

without_info_trees
open scoped Notation.Jx

without_info_trees
open scoped Notation.τx

without_info_trees
open scoped Notation.OCx

without_info_trees
open scoped Notation.SRx

without_info_trees
open scoped Notation.ιx

without_info_trees
open scoped Notation.sΓ

without_info_trees
variable {q : ℕ} {P : Presentation q}
  (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
  (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
  (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table))
  {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0) [NeZero Lf.period]



section GenericLift


without_info_trees
open scoped Notation.SRg

without_info_trees
open scoped Notation.ιg

without_info_trees
open scoped Notation.SOg

without_info_trees
variable {q₁ : ℕ} {K₁ : Type} [Field K₁] {ι₁ : K₁ →+* ℂ} {M₁ : Matrix (Fin q₁) (Fin q₁) K₁}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι₁ (M₁ x y)} (Pg : SymPlGH.Evaluation.Ordinary.Palette.PaletteData L)
  {W : Type} (wg : W → List (SymPlGH.Evaluation.Ordinary.TypedRecord.LineLetter L.period))

without_info_trees
set_option maxHeartbeats 1700000 in
/-- `cutSectorVacPinAt` at any palette data. -/
theorem cut_sector_vac_pin_g :
    CutSectorVacPinG (Φ := liftTypedFamily L Pg.hdiag Pg.scale Pg.frt) (Kin := liftFamilyInput Pg) Pg wg := by
  intro Kc hG char D₁ hK hr hcr hLC G hlabel hZ _ _ fin T' monodromy Ssym hS sq hfib hInc fibreAdjoint fibreTensor
    fibreUnit Kf passageUnitary hpassage hτu hA hU hT hKf N _ S squares hL
  have hpre := Palette.stateNeutralSector_adjoint_comp_vacPin (P := Pg) (words := wg) (Kc := Kc) (hG := hG)
    (char := char) (D₁ := D₁) (G := G) (hK := hK) (hr := hr) (hlabel := hlabel) (hsa := G.projection_adjoint 1)
    (Palette.liftFamilyInput_point Pg) (Palette.stateGrades_label_one Pg wg Kc hG char G hlabel)
    (Palette.stateGrades_d Pg wg Kc hG char G hlabel)
  have e1 := (paletteOrbitCut_daggerTensor Kf passageUnitary N S).map_adjoint
    (Palette.stateNeutralSector Pg wg Kc hG char D₁ G (G.projection_adjoint 1))
  have e3 := congrArg (paletteOrbitCut Kf passageUnitary N S).map hpre
  have h2 := (Palette.stateCutReading_G Pg wg Kf passageUnitary N S (statePaletteReading Pg wg Kc hG char D₁)
    (statePaletteReading_unitDetects Pg wg Kc hG char D₁) (Palette.stateVacPin Pg wg)).symm
  -- the chain `map_adjoint`, `map_comp`, the palette equation, `stateCutReading_G`, assembled in the spelling of
  -- the goal (the source category of `Kf`), so that every middle term is syntactic
  run_tac Lean.Elab.Tactic.withMainContext do
    let lctx ← Lean.getLCtx
    let fv (n : Lean.Name) : Lean.MetaM Lean.Expr := do
      let some d := lctx.findFromUserName? n | throwError "no {n}"
      return d.toExpr
    let e1 ← fv `e1; let e3 ← fv `e3; let hpre ← fv `hpre; let h2 ← fv `h2
    let t1 ← Lean.instantiateMVars (← Lean.Meta.inferType e1)
    let tp ← Lean.instantiateMVars (← Lean.Meta.inferType hpre)
    let mv ← Lean.Elab.Tactic.getMainGoal
    let g ← Lean.instantiateMVars (← mv.getType)
    let g := g.consumeMData.cleanupAnnotations
    let g ← if g.isAppOfArity ``Eq 3 then pure g else Lean.Meta.whnfR g
    let some (_, l1, _) := t1.eq? | throwError "e1"
    let some (_, pl, _) := tp.eq? | throwError "hpre"
    let some (_, ga, gc) := g.eq? | throwError "g"
    let gx := ga.getAppArgs
    let mx := l1.getAppArgs
    let px := pl.getAppArgs
    let .const _ lv := l1.getAppFn | throwError "map const"
    let mc := Lean.mkAppN (Lean.mkConst ``CategoryTheory.Functor.map_comp lv)
      #[mx[0]!, mx[1]!, mx[2]!, mx[3]!, mx[4]!, px[2]!, px[3]!, px[4]!, px[5]!, px[6]!]
    let e2 ← Lean.Meta.mkEqSymm mc
    let xty ← Lean.Meta.inferType gx[5]!
    let fn := Lean.mkLambda `x .default xty
      (Lean.mkAppN ga.getAppFn #[gx[0]!, gx[1]!, gx[2]!, gx[3]!, gx[4]!, .bvar 0, gx[6]!])
    let s1 ← Lean.Meta.mkCongrArg fn (← Lean.Meta.mkEqSymm e1)
    let pf ← Lean.Meta.mkEqTrans (← Lean.Meta.mkEqTrans (← Lean.Meta.mkEqTrans s1 e2) e3) h2
    mv.assign pf

end GenericLift

without_info_trees
set_option maxHeartbeats 1700000 in
/-- **The range projection of the neutral sector at the cut is the read vacuum pin at every opening
datum** (Theorem 13.16). -/
theorem cutSectorVacPinAt : CutSectorVacPinAt Lf hdiag scale frt hr₀ hrh₀ hW₀ :=
  cut_sector_vac_pin_g Pd Wd

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
