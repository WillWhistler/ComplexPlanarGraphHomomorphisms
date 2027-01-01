module

public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessRestRF
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryCoreFits

/-!
# The probe hypotheses and the fits of the visited island cores at an entry of the route

See Lemmas 14.36 and 14.37.

At an entry of the route the rest of the inputs of the support witness at the placement of the segments of the visited
cores (`routeWitnessRestRF`) takes the hypotheses of the probe evaluator of the cores and the fits of their oracles at
the tuples of the image of the domain from the walk of the entry: the probe hypotheses at the lifts in the form of the
island cores (`routeEntry_coreProbeHyps`), and the fits of the oracle of a core, which agrees with the typed oracle of
the walk below the word nodes (the field `hOr` of `routeCoreCtxAt`), at the kept table (`routeEntry_coreFit`), at
tuples of the domain of the entry (`routeDzImage_dom`); the visited cores of a context are those of the facts of the
context (`routeCoreKcAt`) (`routeWitnessRestCF`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option cleanup.letToHave false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open SymPlGH.NativeOwner SymPlGH.Decision.Spaces
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped NumberField BigOperators

attribute [local instance] SymPlGH.Statement.Presentation.numberField
  PlanarCounting.Statement.ExactFieldPresentation.numberField

section Route

open SymPlGH.Source SymPlGH.Record.Direct.CoreProg
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Decision.Even.Exist
open SymPlGH.Algorithm.Bands SymPlGH.Record.Direct.KeyRuns SymPlGH.Record.Direct.CutGraph

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false
set_option hygiene false

variable (d : ℕ) [NumberField (Fld D d)] [DecidableEq (routeLetters X).K.K] {n : ℕ}
  (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType)


local notation "Recipe" => SymPlGH.Record.Direct.Expr
local notation "𝐂" => routeTD X (routeTyping X)
local notation "𝐂₀" => routeDatumAt X (routeTyping X)
local notation "𝐟" => rangeSection (routeLetters X).K
local notation "𝐜" => starRingEnd (routeLetters X).K.K
local notation "𝐗" => (routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table
local notation "𝐞" => (routeDatumAt X (routeTyping X)).routeCC (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeTable X (routeTyping X)) (routeRail X) (routeTableSide X).table
  (routeTableSide X).NT (routeCutsOf X)
local notation "𝔞" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
local notation "𝔱𝔰" => copySigma (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
local notation "𝔥𝔄" => routeTwist_laws X (routeTyping X)
local notation "𝔥𝔗" => routeTD_twistsLetters X (routeTyping X) (routePerm X) (fun _ => rfl)
  (tablePerm_dual D DL DR C X.fixed X.finite) (routeTD_laws X (routeTyping X))
local notation "𝔪" => tablePerm_dual D DL DR C X.fixed X.finite
local notation "𝔥𝔄₁" => (routeTwist_laws X (routeTyping X)).one
local notation "𝔣₀" => routeDatum_rangeSection X (routeTyping X)
local notation "𝔣₁" => routeTD_rangeSection X (routeTyping X)
local notation "LO" => (routeTableSide X).NT.listOne
local notation "TS" => letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)

set_option hygiene false in
/-- The final states of the replay of the design. -/
local notation "𝐏𝐅" => fun x => ((routeDesignAt X d Cp finite).replay.run x).1
set_option hygiene false in
/-- The table pieces of the letters of the route. -/
local notation "𝐓𝐏" => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel)
  (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
  (routeTableSide X).NT.listOne
set_option hygiene false in
/-- The compressed programs of the walk. -/
local notation "𝐏𝐟" => routeFamPf X 𝐏𝐅 (routeReaders_pos X (routeML X)) (fun _ => 𝐓𝐏) (routeEnvSs X d Cp finite)
  (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite)
set_option hygiene false in
/-- The expressions of the walk. -/
local notation "𝐜𝐟" => routeFamCf X 𝐏𝐅 (routeReaders_pos X (routeML X)) (routeEnvS X d Cp finite)
set_option hygiene false in
/-- The island cores of the route at the replay. -/
local notation "𝐃ᵢ" => routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X)
  (routeML_lineOld X) 𝐏𝐅 (fun x => (routeFinal_terminal X d Cp finite x).wellFormed.recipes)
  (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)
set_option hygiene false in
/-- The untyped expansion over the kept table. -/
local notation "𝐗𝐑" => 𝐂₀.routeExpansion 𝐟 𝐜 (routeRail X) 𝐃ᵢ.keptTable
set_option hygiene false in
/-- The lifted letters over the untyped datum. -/
local notation "𝐓𝐋" => routeLiftedL 𝐂₀ 𝐂 𝐟 𝐜 (routePerm X)
set_option hygiene false in
/-- The strip labels of the route read by the program of the strip labels. -/
local notation "𝐡𝐬𝐋" => fun l => (routeStripLP_run (routeTable X (routeTyping X))
  (routeTable X (routeTyping X)).islandLabel l).trans (congrFun (coreStripL_routeCoreOf X) l)

open Lean Meta Elab Tactic in
elab "entry_core_tuple " h:term:max z:ident oz:ident alg:ident : tactic => withMainContext do
  let g ← getMainGoal
  let hf ← Term.elabTermAndSynthesize h none
  let d ← instantiateMVars (← inferType hf)
  let some d ← whnfUntil d ``RouteDzImage | throwError "expected the image of the tuple"
  let t ← instantiateMVars (← g.getType)
  let (os, vs) ← if alg.getId != `noAlg then do
      let some u ← whnfUntil t ``ProbeHypsL | throwError "expected ProbeHypsL"
      let a := u.getAppArgs
      pure (#[z, oz, alg], #[d.getAppArgs.back!,a[32]!,a[23]!])
    else do
      let some u ← whnfUntil t ``OracleFits | throwError "expected OracleFits"
      pure (#[z, oz], #[d.getAppArgs.back!,u.getAppArgs[6]!])
  let mut now := g
  for i in [:vs.size] do
    let v := ShareCommon.shareCommon' vs[i]!
    let n := os[i]!.getId
    let decl ← now.define n (← inferType v) v
    let (_,next) ← decl.intro n
    now := next
  replaceMainGoal [now]

attribute [local irreducible] Program.transport Program.fanout Program.comp Program.identity Program.certifyOutput
  Program.eraseSubtype

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
/-- **The rest of the inputs of the support witness at an entry with the probe facts of the visited cores**
(Lemmas 14.36 and 14.37): `routeWitnessRestRF` with the probe hypotheses of the cores
from those of the walk of the entry (`routeEntry_coreProbeHyps`) and the fits of their oracles at the kept table
(`routeEntry_coreFit`, the oracle of the context agreeing with the typed oracle of the walk by its field `hOr`, the
tuple in the domain of the entry by `routeDzImage_dom`), and the facts of the visited cores of the contexts
(`routeCoreKcAt`). -/
def routeWitnessRestCF {Γ : Type} [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] {k : ℕ}
    {val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ} (LT : RouteEntryLedgerTables X Γ k val) {d₀' : ℕ}
    (code₀' : ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).Perms ↪ Fin d₀')
    (O : RouteEntryLedgerOpen X d Cp finite LT.env code₀' Γ k val LT)
    (TSg : RouteWitnessTSgR X d Cp finite LT code₀' O)
    (hsortL : RouteFamCarriedSorts X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
      (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X
        (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
        (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite)
      (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite))
    (hgate : O.zstarProgram = routeEntryZstarP X d Cp finite LT.env) :=
  routeWitnessRestRF X d Cp finite LT code₀' O TSg hsortL hgate
    (HPz_K := fun x _ _ _ _ _ a ha => by
      have hz := (routeCoreCtxAt X d Cp finite LT code₀' O x).hDz a ha
      entry_core_tuple hz zc oz az
      kernel_exact routeEntry_coreProbeHyps X d Cp finite LT O x zc az oz)
    (hfitR_K := fun x _ _ _ _ _ a ha => by
      have hz := (routeCoreCtxAt X d Cp finite LT code₀' O x).hDz a ha
      entry_core_tuple hz zc oz noAlg
      have hd := routeDzImage_dom (n := period) X d Cp finite x zc hz
      kernel_exact routeEntry_coreFit X d Cp finite LT O x zc hd oz
        (fun k' hk => by kernel_exact (routeCoreCtxAt X d Cp finite LT code₀' O x).hOr zc k' hk))

end Route

end SymPlGH.Record.Direct
