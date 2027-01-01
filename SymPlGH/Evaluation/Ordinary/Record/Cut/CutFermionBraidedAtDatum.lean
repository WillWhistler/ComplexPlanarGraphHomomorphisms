module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionBranches
public import SymPlGH.Evaluation.Symmetric.ExtrasCutFermionBraiding
public import SymPlGH.Evaluation.Symmetric.OrbitCutTransparentScalar
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The braided fermion at the cut at the opening datum

Lemma 17.16. At the opening datum of the
palette with field lines on states at the central functor with the extras, the image at the cut of every neutral
fermion label is the object of a braided fermion of the pointed cut category (`cutFermionBraidedAt`): the half-braidings
by the extras of the neutral palette objects carry a fermion half-braiding to the image, for a unitary centre square,
since the transparent endomorphisms of the unit of the pointed cut category are scalars
(`orbitCut_transparent_scalar`, `exists_extrasBraidedCutFermion`).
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

open scoped Notation.Pd Notation.Wd Notation.τx

open Lean Meta Elab Tactic in
/-- `note_at_code y := f Kc G a₁ … aₙ` adds `y := f F₁ Φ Kin Kc χ G a₁ … aₙ`, where `F₁ Φ Kin` are read off the type
of `Kc` and `χ` off the type of `G` (no unification), the `aᵢ` fill the next binders of `f` in order whatever their
binder kind, and the kernel checks the application. -/
elab "note_at_code " y:ident " := " f:term:max kc:ident g:ident xs:(ppSpace colGt term:max)* : tactic =>
    withMainContext do
  let elabAlone (a : Syntax) : TacticM Expr := do
    if a.isIdent then
      if let some d := (← getLCtx).findFromUserName? a.getId then return d.toExpr
    let e ← instantiateMVars (← elabTerm a none)
    if e.hasExprMVar then throwErrorAt a "note_at_code: this argument has unassigned metavariables"
    return e
  let fe ← elabAlone f
  let kcE ← elabAlone kc
  let gE ← elabAlone g
  let tk ← instantiateMVars (← inferType kcE)
  let tg ← instantiateMVars (← inferType gE)
  let ka := tk.getAppArgs
  let ga := tg.getAppArgs
  let pre : Array Expr := ka ++ #[kcE, ga.back!, gE]
  let mut e := fe
  let mut t ← inferType fe
  for v in pre do
    t ← whnf t
    match t with
    | .forallE _ _ b _ => e := mkApp e v; t := b.instantiate1 v
    | _ => throwError "note_at_code: too many arguments"
  for x in xs do
    let v ← elabAlone x
    t ← whnf t
    match t with
    | .forallE _ _ b _ => e := mkApp e v; t := b.instantiate1 v
    | _ => throwErrorAt x "note_at_code: too many arguments"
  let (_, g') ← (← getMainGoal).note y.getId e t
  replaceMainGoal [g']

set_option maxHeartbeats 1700000 in
/-- **The braided fermion at the cut at the opening datum** Lemma 17.16: the image at the cut
of every neutral fermion label is the object of a braided fermion of the pointed cut category. -/
theorem cutFermionBraidedAt : CutFermionBraidedAt Lf hdiag scale frt hr₀ hrh₀ hW₀ := by
  intro Kc hG char D₁ hK hr hcr hLC G hlabel hZ iR iI fin T' monodromy Ssym hS sq hfib hInc fibreAdjoint fibreTensor
    fibreUnit Kf passageUnitary hpassage hτu hA hU hT hKf N iN S squares hL fl Tk hf
  have hTZ := orbitCut_transparent_scalar S
  note_at_code h := (@exists_extrasBraidedCutFermion) Kc G hZ iR iI T' monodromy Ssym (extrasJ G T' hZ)
    (extrasJBraided G T' hZ) (paletteDagger.fullSubcategory (G.paletteGrades.evenProperty T')) Kf passageUnitary
    τx (extrasτ_monoidal G T' hZ) hpassage N iN
    (InvertibleLabel (Karoubi (Opened (centralImage (G.paletteGrades.evenCenter T')) Ssym.fib)))
    (inferInstance : _root_.Group (InvertibleLabel (Karoubi (Opened (centralImage (G.paletteGrades.evenCenter T'))
      Ssym.fib)))) S squares hTZ Tk fl hf
  kernel_exact h.imp fun _ hc => And.intro hc.1 hc.2.2

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
