module

public import SymPlGH.Assembly.RouteWitnessEveryKc
public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessRestCF

/-!
# The rest of the remaining inputs of the support witness at the route of every entrance

Section 14, Lemmas 14.36 and 14.37.

On every covering ledger the rest of the remaining inputs of the support witness at the route is that of the entry
with the probe facts of the visited cores (`routeWitnessRestCF`) at the tables of the entries on the ledger, the
enumeration `routeCodeFin`, the premises of the entry from its gate, the segment of the terms of the entry
(`routeWitnessTSgL`) and the carried entries of the walks of the environment at their sorts
(`routeFamCarriedSorts_env`). The segment it reads after the directions is the segment of the terms followed by the
segment of the labels of the top labels; with its congruence (that of the terms and `topSeg_congruent`) it is the
segment of the general remaining inputs `routeWitnessRemRoute` (`routeWitnessFullTerms`, `routeWitnessTopRemL`). So
the open data of the route holds at every entrance of every even datum (`routeOpenEvery_entrances`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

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

variable (d : ℕ) [NumberField (Fld D d)] [DecidableEq (routeLetters X).K.K] {n : ℕ}
  (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType)
  (Ct : FramedCyclicPresentation D period) (rawt : Ct.HasFiniteRawType)

attribute [local irreducible] Program.transport Program.fanout Program.comp Program.identity Program.certifyOutput
  Program.eraseSubtype Program.restrictInput

open Lean Meta Elab Tactic in
/-- `with_top_terms r by_append h`: the segment `ts` read after the directions in the type of the rest `r` (the
segment of the terms followed by a segment of top labels), its congruence from the congruence `h` of the terms and
`topSeg_congruent` (`LabelSegment.Congruent.append`), and the rest at `ts` from the eleven fields of `r` with the
coupon outputs of the goal, all checked by the kernel. -/
elab "with_top_terms " src:term:max " by_append " h:term : tactic => withMainContext do
  let m ← getMainGoal
  let r ← instantiateMVars (← Term.elabTermAndSynthesize src none)
  let hp ← instantiateMVars (← Term.elabTermAndSynthesize h none)
  let some u ← whnfUntil (← instantiateMVars (← inferType r)) ``RouteWitnessOpenRest
    | throwError "expected a rest witness"
  unless u.getAppNumArgs == 132 do throwError "unexpected rest signature"
  let some dg ← whnfUntil u.getAppArgs.back! ``routeFIDg | throwError "expected directions and terms"
  unless dg.getAppNumArgs == 23 do throwError "unexpected direction segment"
  let ts := ShareCommon.shareCommon' dg.getAppArgs[17]!
  let some ab ← whnfUntil ts ``LabelSegment.append | throwError "expected appended terms"
  let pair := ab.getAppArgs
  let some top ← whnfUntil pair[6]! ``topSeg | throwError "expected a top segment"
  let some sg ← whnfUntil (← instantiateMVars (← m.getType)) ``PSigma | throwError "expected a segment package"
  let b := sg.getAppArgs
  let some prod ← whnfUntil (b[1]!.beta #[ts]) ``PProd | throwError "expected a pair"
  let cs := prod.getAppArgs
  let some t ← whnfUntil cs[0]! ``LabelSegment.Congruent | throwError "expected congruence"
  let a := t.getAppArgs
  let td := mkAppN (mkConst ``topSeg_congruent) (top.getAppArgs ++ a.extract 6 8)
  let cg := mkAppN (mkConst ``LabelSegment.Congruent.append)
    (a.extract 0 5 ++ a.extract 6 8 ++ pair.extract 5 7 ++ #[hp,td])
  let some target ← whnfUntil cs[1]! ``RouteWitnessOpenRest | throwError "expected rest target"
  let ta := target.getAppArgs
  let params := (u.getAppArgs.set! 118 ta[118]!).set! 119 ta[119]!
  let ctor ← getConstInfoCtor ``RouteWitnessOpenRest.mk
  unless ctor.numFields == 11 do throwError "unexpected rest fields"
  let fields := (Array.range ctor.numFields).map fun i => mkProj ``RouteWitnessOpenRest i r
  let rest := mkAppN (mkConst ``RouteWitnessOpenRest.mk) (params ++ fields)
  let tmp := mkAppN (mkConst ``PProd.mk prod.getAppFn.constLevels!) (cs ++ #[cg,rest])
  let full := mkAppN (mkConst ``PSigma.mk sg.getAppFn.constLevels!) (b ++ #[ts,tmp])
  let p := ShareCommon.shareCommon' (← instantiateMVars full)
  unless !p.hasMVar do throwError "unresolved package variable"
  m.assign p
  replaceMainGoal []

set_option cleanup.letToHave false in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
/-- **The segment of the terms with the top labels at the route on a covering ledger** (Lemma 14.36): the segment
read after the directions in `routeWitnessRestCF`, its congruence, and the rest of the remaining inputs at it. -/
def routeWitnessFullTerms (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
    (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
    (hval : ∀ c ∈ (routeEntryTables X d Cp finite Ct rawt).F,
      ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c)
     :
    PSigma fun ts : RouteWitnessTSgR X d Cp finite
      ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval) (routeCodeFin X)
      (routeEntryGateRoute X d Cp finite Ct rawt ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).env
        (routeCodeFin X) (routeEntryGateLive_route X d Cp finite Ct rawt
          (routeFamCarriedSorts_env X d Cp finite))
        (routeEntryGateCarried_route X d Cp finite Ct rawt) Γ k val hval).ledgerOpen =>
    PProd (RouteWitnessTSgCongR X d Cp finite
      ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval) (routeCodeFin X)
      (routeEntryGateRoute X d Cp finite Ct rawt ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).env
        (routeCodeFin X) (routeEntryGateLive_route X d Cp finite Ct rawt
          (routeFamCarriedSorts_env X d Cp finite))
        (routeEntryGateCarried_route X d Cp finite Ct rawt) Γ k val hval).ledgerOpen ts)
      (RouteWitnessRestR X d Cp finite
      ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval) (routeCodeFin X)
      (routeEntryGateRoute X d Cp finite Ct rawt ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).env
        (routeCodeFin X) (routeEntryGateLive_route X d Cp finite Ct rawt
          (routeFamCarriedSorts_env X d Cp finite))
        (routeEntryGateCarried_route X d Cp finite Ct rawt) Γ k val hval).ledgerOpen ts) := by
  let raw := routeWitnessRestCF X d Cp finite
      ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval) (routeCodeFin X)
      (routeEntryGateRoute X d Cp finite Ct rawt ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).env
        (routeCodeFin X) (routeEntryGateLive_route X d Cp finite Ct rawt
          (routeFamCarriedSorts_env X d Cp finite))
        (routeEntryGateCarried_route X d Cp finite Ct rawt) Γ k val hval).ledgerOpen
      (routeWitnessTSgL X d Cp finite Ct rawt Γ k val hval) (routeFamCarriedSorts_env X d Cp finite) rfl
      (hTS := rfl)
  with_top_terms raw by_append routeWitnessTSgCongL X d Cp finite Ct rawt Γ k val hval

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
/-- **The remaining inputs of the support witness at the route** (Lemma 14.36, Section 14):
`routeWitnessRemRoute` at the segment of `routeWitnessFullTerms`, its congruence and rest, the facts of the contexts
at the route (`routeCoreCtxAt`) and those of their visited cores `Kc`. -/
def routeWitnessTopRemL (Kc : RouteCoreKcL X d Cp finite Ct rawt) :
    RouteWitnessRemRoute X d Cp finite Ct rawt :=
  routeWitnessRemRoute X d Cp finite Ct rawt
    (fun Γ _ _ k val hval => (routeWitnessFullTerms X d Cp finite Ct rawt Γ k val hval).1)
    (fun Γ _ _ k val hval => (routeWitnessFullTerms X d Cp finite Ct rawt Γ k val hval).2.1)
    (fun Γ _ _ k val hval => (routeWitnessFullTerms X d Cp finite Ct rawt Γ k val hval).2.2)
    (fun Γ _ _ k val hval x => routeCoreCtxAt X d Cp finite
      ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval) (routeCodeFin X)
      (routeEntryGateRoute X d Cp finite Ct rawt ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).env
        (routeCodeFin X) (routeEntryGateLive_route X d Cp finite Ct rawt (routeFamCarriedSorts_env X d Cp finite))
        (routeEntryGateCarried_route X d Cp finite Ct rawt) Γ k val hval).ledgerOpen x) Kc

end Route

section Entrance

attribute [local irreducible] Program.comp Program.restrictInput Program.transport Program.fanout

variable {q : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀} {D : FramedProductData P₀ R₀} {n : ℕ}
  {Cy : FramedCyclicPresentation D n}

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
/-- **The remaining inputs of the support witness at the route of an entrance** (`routeWitnessTopRemL` at the route
of the entrance with the facts of its visited cores `EvenRouteEntrance.witnessKc`). -/
def EvenRouteEntrance.witnessTopRem (E : EvenRouteEntrance D Cy) (raw : Cy.HasFiniteRawType)
    : E.WitnessRem raw (E.gate_live raw) (E.gate_carried raw) := by
  haveI : Nonempty (Fin q) := E.nonempty
  letI : DecidableEq (routeLetters E.X).K.K := Classical.decEq _
  kernel_exact routeWitnessTopRemL E.X 0 Cy.atTagPeriod (Cy.hasFiniteRawType_atTagPeriod raw) Cy.atTagPeriod
    (Cy.hasFiniteRawType_atTagPeriod raw) (E.witnessKc raw)

end Entrance

end SymPlGH.Record.Direct

namespace SymPlGH.Assembly.OuterJoin

open SymPlGH.GHStatement SymPlGH.TwoSorted SymPlGH.Record.Direct

/-- **The open data of the route at every entrance of every even datum** (Lemmas 14.36 and 14.37):
`routeOpenEvery_route`
at the remaining inputs of the support witness at the route of every entrance. -/
theorem routeOpenEvery_entrances : RouteOpenEvery :=
  routeOpenEvery_route (fun _ _ raw _ E => E.witnessTopRem raw)

end SymPlGH.Assembly.OuterJoin
