module

public import SymPlGH.Paper.Section17StepsUnitsQueerShared
public import SymPlGH.Paper.Section17StepsUnitsAtCutShared
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionMatrixDatum
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionQueerDatum
public import SymPlGH.Paper.Section17CoordsAt

/-!
# Matrix-unit vectors of the two halves of the Clifford summands at every fermionic cut (type Q)

At the quantifiers of `CutFermionSharedG`, the shared data of the records exist and, when the graded blocks of the
coordinate superalgebra of the super points have dimension `2 B²`, the components of the matrix units of the two halves
of the Clifford summands are matrix-unit vectors of the algebra of grade zero in the fibre over the pairs at the cut,
the parity exchanges the halves, and their chart is injective with image the range of the pin of the neutral grade
(`units_queer_at`).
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
/-- Closes the type-Q part of `UnitsSharedQ` from the shared data and the data of type Q: applies
`exists_cutVecUnits_queer_shared` with the arguments of the type of the shared data. -/
local elab "finish_queer_units " xs:ident,* : tactic => withMainContext do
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
  let args := a.extract 0 42 ++ #[vs[1]!, a[42]!, a[43]!] ++ vs.extract 2 10 ++
    #[a[44]!, vs[10]!, vs[11]!, a[45]!, vs[12]!, vs[13]!, a[46]!, vs[14]!, a[47]!, a[48]!, a[49]!] ++
    vs.extract 15 20 ++ #[a[50]!, sh]
  let pf := mkAppN (mkConst ``exists_cutVecUnits_queer_shared) args
  (← getMainGoal).assign (ShareCommon.shareCommon' pf)
  replaceMainGoal []

set_option maxHeartbeats 8000000 in
/-- **Matrix-unit vectors of the two halves of the Clifford summands at every fermionic cut, type Q.** At the
quantifiers of `CutFermionSharedG` the shared data of the records exist with, for graded blocks of dimension `2 B²`, a
chart, the matrix units of the halves and scales at which their components in the fibre over the pairs are matrix-unit
vectors of the algebra of grade zero at every face label, exchanged by the parity, with chart injective onto the range
of the pin of the neutral grade (`UnitsSharedQ`). -/
theorem units_queer_at :
    CutFermionSharedG (Φ := liftTypedFamily Lf (Pd).hdiag (Pd).scale (Pd).frt)
      (Kin := SymPlGH.Evaluation.Ordinary.Palette.liftFamilyInput Pd) Pd Wd
      (@UnitsSharedQ q P Lf hdiag scale frt r₀ hr₀ hrh₀ hW₀ _) := by
  have hpin := cutFermionSuperPinsAt_of Lf hdiag scale frt hr₀ hrh₀ hW₀
    (cutSectorVacPinAt Lf hdiag scale frt hr₀ hrh₀ hW₀)
  have hsh := cutFermionSharedAt_of Lf hdiag scale frt hr₀ hrh₀ hW₀ hpin
  intro Kc hG char D₁ hK hr hcr hLC G hlabel hZ iR iI fin T' monodromy Ssym hS sq hfib hInc fibreAdjoint
    fibreTensor fibreUnit Kf passageUnitary hpassage hτu hA hU hT hKf N iN S squares hL fl hf cf hco Bf m m' U V M e hP
    hpU hpV n eqv laws hn Zb Dk hk
  haveI := orbitCut_finiteHomsAtFibre Kf passageUnitary N S squares
  note_app hp := (hpin) Kc hG char D₁ hK hr hcr hLC G hlabel hZ iR iI fin T' monodromy Ssym hS sq hfib hInc
      fibreAdjoint fibreTensor fibreUnit Kf passageUnitary hpassage hτu hA hU hT hKf N iN S squares hL fl hf cf hco Bf
      m m' U V M e hP hpU hpV n eqv laws hn
  note_app hsh' := (hsh) Kc hG char D₁ hK hr hcr hLC G hlabel hZ iR iI fin T' monodromy Ssym hS sq hfib hInc
      fibreAdjoint fibreTensor fibreUnit Kf passageUnitary hpassage hτu hA hU hT hKf N iN S squares hL fl hf cf hco Bf
      m m' U V M e hP hpU hpV n eqv laws hn Zb Dk hk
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
  refine Nonempty.elim hsh' fun sh => ⟨⟨sh, ⟨fun B nB hDk => ?_⟩⟩⟩
  refine hp.2.2.2.elim fun c₀ hq => ?_
  have h₁f := hp.1
  have hε := hp.2.1
  have h1 := hp.2.2.1
  have hvpin := hq.1
  have hc₀ := hq.2.1
  have hX := hq.2.2.1
  have hscale := hq.2.2.2
  have hcga := Palette.sqrtNat_mem_algNum G.d
  have hca := inv_mem (mul_mem hcga (natCast_mem_algNum (Fintype.card G.Γ)))
  have hsa := Palette.sqrtNat_mem_algNum (Fintype.card G.Γ)
  finish_queer_units sh, hs, h₁f, hε, h1, c₀, hvpin, hc₀, hX, hscale, B, nB, hk, hDk, hcg, hc, pins, hcga, hca, hsa

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
