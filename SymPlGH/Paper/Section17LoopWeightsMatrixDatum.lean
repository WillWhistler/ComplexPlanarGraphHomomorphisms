module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionMatrixDatum
public import SymPlGH.Paper.Section17LoopWeightsProps
public import SymPlGH.Paper.Section17LoopWeightsFermionMatrixShared

/-!
# Inputs at the fermionic cut of type M at the opening datum, with the weights of the loop at every label

The weights of the loop at every label carried through `cutFermionMatrixInputsAtW_of` (Lemma 17.24).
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

open scoped Notation.Pd Notation.Wd Notation.Jx Notation.τx Notation.OCx Notation.SRx Notation.ιx Notation.sΓ
  Notation.SOx

open Lean Meta Elab Tactic in
local elab "finish_matrixW " xs:ident,* : tactic => withMainContext do
  let ys ← xs.getElems.mapM fun x => getFVarId x
  let vs := ys.map mkFVar
  let sh := vs[0]!
  let mut sty := (← instantiateMVars (← inferType sh)).consumeMData
  for _ in [:12] do
    if sty.isAppOfArity ``FermionCutShared 51 then break
    sty := (mkAppN sty.getAppFn.consumeMData sty.getAppArgs).headBeta.consumeMData
  unless sty.isAppOfArity ``FermionCutShared 51 && vs.size == 20 do
    throwError "unexpected shared proof head or arity {sty.getAppFn} {sty.getAppNumArgs} {vs.size}"
  let a := sty.getAppArgs
  let args := a.extract 0 42 ++ #[vs[1]!, a[42]!, a[43]!] ++ vs.extract 2 9 ++
    #[a[44]!, vs[9]!, vs[10]!, a[45]!, vs[11]!, vs[12]!, a[46]!, vs[13]!, a[47]!, a[48]!, a[49]!] ++
    vs.extract 14 19 ++ #[a[50]!, sh, vs[19]!]
  let pf := mkAppN (mkConst ``inputs_matrix_shared_weightsAll) args
  (← getMainGoal).assign (ShareCommon.shareCommon' pf)
  replaceMainGoal []

set_option maxHeartbeats 8000000 in
/-- **The inputs at the fermionic cut of type M at the opening datum, with the weights of the loop at every label** (Lemma 17.27, type M; Lemmas 17.19 and 17.16). -/
theorem cutFermionMatrixInputsAtW_of (hpin : CutFermionSuperPinsAt Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (hsh : CutFermionSharedAtW Lf hdiag scale frt hr₀ hrh₀ hW₀) :
    CutFermionMatrixInputsAtW Lf hdiag scale frt hr₀ hrh₀ hW₀ := by
  intro Kc hG char D₁ hK hr hcr hLC G hlabel hZ iR iI fin T' monodromy Ssym hS sq hfib hInc fibreAdjoint
    fibreTensor fibreUnit Kf passageUnitary hpassage hτu hA hU hT hKf N iN S squares hL fl hf cf hco Bf m m' U V M e hP
    hpU hpV n eqv laws hn Zb B hB hk
  haveI := orbitCut_finiteHomsAtFibre Kf passageUnitary N S squares
  haveI nB : NeZero B := ⟨hB.ne'⟩
  note_app hp := (hpin) Kc hG char D₁ hK hr hcr hLC G hlabel hZ iR iI fin T' monodromy Ssym hS sq hfib hInc
      fibreAdjoint fibreTensor fibreUnit Kf passageUnitary hpassage hτu hA hU hT hKf N iN S squares hL fl hf cf hco Bf
      m m' U V M e hP hpU hpV n eqv laws hn
  note_app hsh' := (hsh) Kc hG char D₁ hK hr hcr hLC G hlabel hZ iR iI fin T' monodromy Ssym hS sq hfib hInc
      fibreAdjoint fibreTensor fibreUnit Kf passageUnitary hpassage hτu hA hU hT hKf N iN S squares hL fl hf cf hco Bf
      m m' U V M e hP hpU hpV n eqv laws hn Zb (B ^ 2) hk
  have pins := stateCut_fermionCutPins_full (Lf := Lf) (hdiag := hdiag) (scale := scale) (frt := frt) (hr₀ := hr₀)
    (hrh₀ := hrh₀) (hW₀ := hW₀) (Kc := Kc) (hG := hG) (char := char) (D₁ := D₁) (G := G) (hK := hK) (Ssym := Ssym)
    (Kf := Kf) (passageUnitary := passageUnitary) (N := N) (S := S) (hr := hr) (hlabel := hlabel)
    (squares := squares)
  have hs : (sΓ) ≠ 0 := by
    have hpos : 0 < Fintype.card G.Γ := Fintype.card_pos
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hpos)).ne'
  have hcg : (((Real.sqrt G.d : ℝ) : ℂ)) ≠ 0 := Palette.sqrt_grades_d_ne_zero Pd Wd Kc hG char G
  have hc : ((((Real.sqrt G.d : ℝ) : ℂ)) * (Fintype.card G.Γ : ℂ))⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero hcg (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
  haveI : NeZero (Fintype.card Kc.Point) := neZero_card_of_elem _ (G.label 1)
  refine Nonempty.elim hsh' fun shw => ?_
  obtain ⟨sh, hS⟩ := shw
  refine hp.2.2.2.elim fun c₀ hq => ?_
  have h₁f := hp.1
  have hε := hp.2.1
  have hvpin := hq.1
  have hc₀ := hq.2.1
  have hX := hq.2.2.1
  have hscale := hq.2.2.2
  have hDk : B ^ 2 = B ^ 2 := rfl
  have hcga := Palette.sqrtNat_mem_algNum G.d
  have hca := inv_mem (mul_mem hcga (natCast_mem_algNum (Fintype.card G.Γ)))
  have hsa := Palette.sqrtNat_mem_algNum (Fintype.card G.Γ)
  finish_matrixW sh, hs, h₁f, hε, c₀, hvpin, hc₀, hX, hscale, B, nB, hk, hDk, hcg, hc, pins, hcga, hca, hsa, hS

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
