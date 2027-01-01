module

public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessOpenInSharedEnv
public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessRestRoute
public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessFICoreProgs
public import SymPlGH.Even.Direct.RouteCore.RouteCoreBlocksPlaceRoute
public import SymPlGH.Even.Direct.RouteCore.RouteCoreFieldCalls
public import SymPlGH.Even.Direct.RouteCore.RouteCoreIdxCalls
public import SymPlGH.Even.Direct.RouteCore.RouteCoreWordMono
public import SymPlGH.Even.Direct.Route.RouteFICoresSorted
public import SymPlGH.Evaluation.Odd.Record.Core.CoreTokOfBlockWalk
public import SymPlGH.Evaluation.Odd.Record.Row.RowVisitOffsets
public import SymPlGH.Even.Direct.RouteCore.RouteCoreKeyFacts
public import SymPlGH.Evaluation.Odd.Record.Core.CorePlaceWalk
public import SymPlGH.Evaluation.Odd.Record.Core.CoreIndexData
public import SymPlGH.Even.Direct.Route.RouteEnvLCongr
public import SymPlGH.Even.Direct.RouteCore.RouteCoreSegProgEq
public import SymPlGH.Evaluation.Odd.Record.UnionIdxP
public import SymPlGH.Even.Direct.RouteStrip.RouteStripRootsAt
public import SymPlGH.Evaluation.Odd.Record.Core.CoreTopDescsLtP
public import SymPlGH.Even.Direct.Route.RouteMLBlocksPos
public import SymPlGH.Even.Direct.Route.RouteKeyRootRoute
public import SymPlGH.Even.Direct.Route.RouteWordTabInputs
public import SymPlGH.Even.Direct.RouteStrip.RouteStripJbMapSig
public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessTrCPBlkOf
public import SymPlGH.Even.Direct.RouteCore.RouteCorePlaces

/-!
# The placement of the segments of the visited island cores at an entry of the route

See Lemmas 14.36 and 14.37.

At an entry of the route the rest of the inputs of the support witness (`routeWitnessRestR_route`) is read at the keyed
programs of the data of the blocks of the island cores on the environment of the entry (`routeCoreEnvProgs` at the
leaf keys `leafKeysNR`, the local keys `locKeysR` and the decoded windows `uWinLP`), at the word test `routeWordTP`,
and at the indices `routeCoreIdIdxIn` of the outer identities; there the environment of the walk is the environment of
the island cores, so the segment of every visited core lies at its index in the definitions of the fold and is its
segment at the data of the core (`hplace_K` by `routeCoreBlocks_placeAt` at `routeFI_corePlaceProg`), and ends inside
the definitions (`hlen_K` by `walkRels_place_le` at `routeFI_corePlaceProg_le`) (`routeWitnessRestRF`).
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

attribute [local instance] RouteEnvTables.instΛ
attribute [local instance] routeFoldGFintype
attribute [local irreducible] Program.transport Program.fanout Program.comp Program.identity Program.certifyOutput
  Program.eraseSubtype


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

theorem closed_of_table_at {n : ℕ} {S : CouponSignature n}
    {cl U : CExpr S} {closeL localL stripL leafL : ℕ → Bool} {l : ℕ} {s t : ℕ × Bool}
    (h : IslandCoreCK closeL localL stripL leafL (.comp cl U)) (hc : cl = .table l s t) :
    closeL l = true := by
  subst cl
  exact h.1

open Lean Meta Elab Term Tactic in
elab "finish_block " tm:term : tactic => withMainContext do
  let g ← getMainGoal
  let ty ← g.getType
  let t ← instantiateMVars ty
  let t ← zetaReduce t
  let some (_, _, rhs) := t.consumeMData.eq? | throwError "expected a block equality"
  let some w := rhs.find? (fun z => z.isAppOfArity ``walkRels 18 && !z.hasLooseBVars)
    | throwError "walkRels absent"
  let u := w.getAppArgs
  let f ← elabTermAndSynthesize tm none
  let f ← instantiateMVars f
  unless f.isAppOfArity ``routeWitnessTrCP_blkOf_eq 117 do
    throwError "expected 117 arguments, got {f.getAppNumArgs}"
  let p := ShareCommon.shareCommon' (mkAppN f.appFn!.appFn! (#[u[4]!, u[12]!] ++ u.extract 5 9 ++ u.extract 13 16
      ++ #[u[17]!]))
  g.assign p
  replaceMainGoal []

open Lean Meta Elab Term in
elab "trcp_at% " p:term:max wp:term:max p5:term:max : term => do
  let some a ← whnfUntil (← elabTermAndSynthesize p none) ``routeWitnessTrCP
    | throwError "routeWitnessTrCP expected"
  let u := a.getAppArgs
  unless u.size == 44 do throwError "routeWitnessTrCP arity"
  let w ← elabTermAndSynthesize wp none
  let some g ← whnfUntil (← elabTermAndSynthesize p5 none) ``routeFIp₅
    | throwError "routeFIp₅ expected"
  let v := g.getAppArgs
  return ShareCommon.shareCommon' (mkAppN (mkConst ``routeWitnessTrCP_blkOf_eq)
    (u.extract 0 22 ++ #[w] ++ u.extract 22 36 ++ #[v[29]!,v[117]!] ++ u.extract 36 44))

theorem at_visited_core {α : Type} {x y : α} (q : α → Prop) (h : x = y) (p : q y) : q x := h.symm ▸ p

open Lean Meta Elab Tactic in
elab "use_visited_core " eqv:term : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let h ← Term.elabTermAndSynthesize eqv none
  let some (a, x, y) := (← inferType h).consumeMData.eq? | throwError "expected indexed core equality"
  let some s := t.find? (fun z => z.isAppOfArity ``SiteCall 21)
    | throwError "expected SiteCall"
  let some v := s.getAppArgs[9]!.find? (fun z => z.isAppOf ``GetElem.getElem)
    | throwError "expected a visited core index"
  let q ← withLocalDeclD `core a fun u => do
    let t' := t.replace fun z => if z == v then some u else none
    mkLambdaFVars #[u] t'
  let goal ← mkFreshExprSyntheticOpaqueMVar (q.beta #[y])
  g.assign (mkAppN (mkConst ``at_visited_core) #[a,x,y,q,h,goal])
  replaceMainGoal [goal.mvarId!]

open Lean Meta Elab Tactic in
elab "token_at_call " prog:term:max w:term:max p0:term:max hc:term:max hni:term:max : tactic => withMainContext do
  let g ← getMainGoal
  let f ← Term.elabTermAndSynthesize prog none
  let hw ← Term.elabTermAndSynthesize w none
  let v ← Term.elabTermAndSynthesize p0 none
  let c ← Term.elabTermAndSynthesize hc none
  let n ← Term.elabTermAndSynthesize hni none
  let u := (← instantiateMVars (← inferType c)).consumeMData.getAppArgs
  unless u.size == 21 do throwError "SiteCall expected"
  let fg := u[15]!.consumeMData.getAppArgs
  let pv := mkAppN f (u.extract 5 7 ++ #[hw,v] ++ u.extract 11 14 ++ fg.extract (fg.size - 2) fg.size ++
    u.extract 16 21 ++ #[c,n])
  g.assign (ShareCommon.shareCommon' pv)
  replaceMainGoal []

theorem match_at_ident {α : Type} {a b : α} (f g : α → ℕ) (v : ℕ)
    (h : a = b) (hx : v = f a) (he : f b = g b) : v = g a :=
  hx.trans ((congrArg f h).trans (he.trans (congrArg g h.symm)))

open Lean Meta Elab Tactic in
elab "match_at_identity " h:term:max r:term:max : tactic => withMainContext do
  let goal ← getMainGoal
  let hx ← Term.elabTermAndSynthesize h none
  let p ← Term.elabTermAndSynthesize r none
  let some (α,a,b) := (← instantiateMVars (← inferType p)).consumeMData.eq? | throwError "identity expected"
  let some (_,v,x) := (← instantiateMVars (← inferType hx)).consumeMData.eq? | throwError "index expected"
  let some (_,_,y) := (← instantiateMVars (← goal.getType)).consumeMData.eq? | throwError "index goal expected"
  let f ← mkLambdaFVars #[a] x
  let g ← mkLambdaFVars #[a] y
  let he ← mkEqRefl (f.beta #[b])
  goal.assign (ShareCommon.shareCommon' (mkAppN (mkConst ``match_at_ident) #[α,a,b,f,g,v,p,hx,he]))
  replaceMainGoal []

open Lean Meta Elab Tactic in
elab "segment_data " key:term:max " produces_segment " api:ident wi:ident ev:ident
    tk:ident idx:ident wt:ident pr:ident dt:ident alt:ident rb:ident dcd:ident ol:ident
    ro:ident tag:ident off:ident isl:ident cor:ident lc:ident tp:ident rel2:ident callB:ident v0:ident
    idL:ident unionFn:ident up:ident wtL:ident jb:ident b5:term:max : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let mut t ← zetaReduce t
  for _ in [:60] do
    match t.consumeMData with
    | .letE _ _ v b _ => t := b.instantiate1 v
    | _ => break
  let some (_, lhs, rhs) := t.consumeMData.eq? | throwError "expected a core segment equality"
  let rhs := rhs.consumeMData
  unless rhs.isAppOfArity ``siteDefs 19 do throwError "expected siteDefs, got {rhs.getAppFn.constName?}"
  let cs := rhs.getAppArgs
  let ff := cs[10]!.consumeMData.getAppArgs
  let a := ff[10]!.consumeMData
  unless a.isAppOfArity ``coreLocSup 28 do throwError "coreLocSup: {a.getAppFn.constName?} {a.getAppNumArgs}"
  let f := a.getAppArgs
  let k ← Term.elabTermAndSynthesize key none
  let some k ← whnfUntil k ``routeCoreEnvProgs | throwError "expected routeCoreEnvProgs"
  let p := k.getAppArgs
  let h := mkAppN (mkConst ``routeCoreSeg_progEq) (p.extract 0 18 ++ f.extract 15 19 ++ p.extract 21 60)
  let seg := lhs.consumeMData
  let bl := cs[12]!.consumeMData.getAppArgs
  let direct := seg.getAppArgs
  let cr := direct[10]!.consumeMData.getAppArgs
  let rr := direct[11]!.consumeMData.getAppArgs
  let stp := cr[5]!
  let rel ← withLocalDeclD `label (← inferType stp) fun r => do
    let repl (v : Lean.Expr) := mkAppN v.getAppFn (v.getAppArgs.set! 5 r)
    let reform := mkAppN seg.getAppFn
      (((direct.set! 10 (repl direct[10]!)).set! 11 (repl direct[11]!)).set! 12 (repl direct[12]!))
    mkLambdaFVars #[r] reform
  let some five ← whnfUntil (← Term.elabTermAndSynthesize b5 none) ``routeFIp₅
    | throwError "routeFIp₅ expected"
  let b := five.getAppArgs
  let some e0 := f[25]!.find? (fun z => z.isAppOf ``Program.run && !z.hasLooseBVars &&
      z.getAppArgs.any (fun y => y.consumeMData.isAppOf ``EvenProg.envLP))
    | throwError "expected kept environment"
  let relR ← withLocalDeclD `e (← inferType e0) fun e =>
      withLocalDeclD `off (mkConst ``Nat) fun off => do
    let body := (mkAppN rhs.getAppFn (cs.set! 15 off)).replace fun z =>
      if z == e0 then some e else none
    mkLambdaFVars #[e,off] body
  let tb := f[26]!.consumeMData.getAppArgs
  let ar := tb[9]!.consumeMData
  unless ar.isAppOfArity ``CoreVisit.atCR 22 do throwError "expected atCR"
  let tokCall := mkAppN (mkConst ``coreTokOfBlock_call) ar.getAppArgs
  let some idp ← whnfUntil p[58]! ``routeIdIdxKP | throwError "expected routeIdIdxKP"
  let idp := idp.getAppArgs
  let did := mkAppN (mkConst ``routeCore_hident) (idp.extract 0 49)
  let some iid := bl[13]!.find? (fun z => z.isAppOfArity ``routeCoreIdIdxIn 53)
    | throwError "expected id index"
  let uin := iid.getAppArgs[46]!
  let jb0 := iid.getAppArgs[45]!
  unless !uin.hasLooseBVars && !jb0.hasLooseBVars do throwError "unbound id parameters"
  let some wtp ← whnfUntil p[59]! ``coreWtIdxKP | throwError "expected coreWtIdxKP"
  let wa := wtp.getAppArgs
  let dwt := mkAppN (mkConst ``coreWt_hwt) (#[wa[0]!,p[8]!,wa[1]!,wa[2]!] ++ wa.extract 4 20)
  let val := #[h, f[17]!, f[18]!, f[26]!, bl[13]!, ff[12]!, rel, rhs, cs[15]!, cr[13]!,
    cr[15]!, rr[12]!, rr[13]!, b[79]!, b[107]!, b[108]!, b[109]!, b[110]!,
    b[78]!,relR,tokCall,tb[13]!,did,uin,idp[49]!,dwt,jb0]
  let ids := #[api, wi, ev, tk, idx, wt, pr, dt, alt, rb, dcd, ol, ro, tag, off, isl,
    cor, lc, tp, rel2, callB, v0, idL, unionFn, up, wtL, jb]
  let mut goal := g
  for i in [:val.size] do
    let z := val[i]!
    let name := ids[i]!.getId
    let g' ← goal.define name (← inferType z) z
    let (_, next) ← g'.intro name
    goal := next
  replaceMainGoal [goal]

open Lean Meta Elab Tactic in
elab "finish_segment " e:term:max r:term:max : tactic => withMainContext do
  let g ← getMainGoal
  let p ← Term.elabTermAndSynthesize e none
  let q ← Term.elabTermAndSynthesize r none
  let some (a,x,y) := (← whnf (← instantiateMVars (← inferType p))).consumeMData.eq?
    | throwError "expected segment"
  let some (_,_,z) := (← whnf (← instantiateMVars (← inferType q))).consumeMData.eq?
    | throwError "expected segment reader"
  g.assign (ShareCommon.shareCommon' (mkAppN (mkConst ``Eq.trans [← getLevel a]) #[a,x,y,z,p,q]))
  replaceMainGoal []

open Lean Meta Elab Term in
elab "rest_binder% " fld:ident e:term:max : term => do
  let r ← elabTermAndSynthesize e none
  let mut t ← instantiateMVars (← inferType r)
  for _ in [:50] do
    let .forallE n d b _ := t.consumeMData | break
    if n.eraseMacroScopes == fld.getId then
      if d.hasLooseBVars then throwError "open input {n}"
      return ShareCommon.shareCommon' d
    t := b
  throwError "missing input {fld.getId}"

theorem walk_place_of_segment {n : ℕ} {S : CouponSignature n} {H : Type}
    (carries : Fin S.coupons → Bool) (islC : CExpr S → Bool)
    {V : Type} (armCL armCR armTL armTR : V → CExpr S → CExpr S → V) (nb nP nC : ℕ) {Z : Type}
    (nz : V → Fin nb → Z → Prop) (dr : V → Fin nb → Fin nP → Z → Prop) (oc : V → Fin nb → Fin nC → Z → Prop)
    (l : List (ℕ × CExpr S × ℕ × H)) {i : ℕ} (hi : i < l.length)
    {y : ℕ × CExpr S × ℕ × H} (hy : l[i] = y)
    {α : Type} {pre seg seg₁ ans : List α} {β β₁ : ℕ}
    (hp : (pre.drop β).take (coreSegLen carries (coreWidth nb nP nC) islC l[i]) = seg)
    (hs : seg₁ = ans) (v : V) (hb : β₁ = β) (hm : seg = seg₁) :
    (pre.drop β₁).take (walkRels carries islC armCL armCR armTL armTR nb nP nC nz dr oc y.2.1 v).length = ans := by
  rw [length_walkRels, ← hy, hb]
  exact hp.trans (hm.trans hs)

open Lean Meta Elab Term in
elab "core_walk_at% " e:term:max : term => do
  let r ← elabTermAndSynthesize e none
  let mut t ← instantiateMVars (← inferType r)
  for _ in [:40] do
    let .forallE n d b _ := t.consumeMData | break
    if n.eraseMacroScopes == `hplace_K then
      return ← forallBoundedTelescope d (some 1) fun xs u => do
        let mut p := u
        for _ in [:150] do
          match p.consumeMData with
          | .forallE _ _ b _ => p := b
          | .letE _ _ v b _ =>
            if v.consumeMData.isAppOfArity ``routeCoreWalkR 33 && !v.hasLooseBVars then
              return ShareCommon.shareCommon' (← mkLambdaFVars xs v)
            p := b.instantiate1 v
          | _ => break
        let some w := p.find? (fun a => a.isAppOfArity ``routeCoreWalkR 33 && !a.hasLooseBVars)
          | throwError "no closed walk in hplace_K"
        return ShareCommon.shareCommon' (← mkLambdaFVars xs w)
    t := b
  throwError "missing binder hplace_K"

open Lean Meta Elab Term in
elab "core_place_at% " which:ident p:term:max : term => do
  let key ← realizeGlobalConstNoOverloadWithInfo which
  let some v ← whnfUntil (← elabTermAndSynthesize p none) ``routeFI_p₅_coreSegsProg
    | throwError "expected a specialized routeFI_p₅_coreSegsProg"
  unless v.getAppNumArgs == 166 do throwError "expected 166 parameters of the placement"
  return ShareCommon.shareCommon' (mkAppN (mkConst key) v.getAppArgs)

open Lean Meta Elab Term in
elab "route_p5_at% " pr:term:max wp:term:max : term => do
  let p ← whnfUntil (← elabTermAndSynthesize pr none) ``routeFIp₅
  let w ← whnfUntil (← elabTermAndSynthesize wp none) ``routeWalkEnvP
  let some p := p | throwError "expected routeFIp₅"
  let some w := w | throwError "expected routeWalkEnvP"
  let u := p.getAppArgs
  let v := w.getAppArgs
  unless u.size == 123 && v.size == 28 do throwError "unexpected program arity"
  let as := u.extract 0 55 ++ #[v[21]!, v[23]!, v[24]!, v[26]!, v[27]!] ++ u.extract 55 75 ++ #[v[18]!]
      ++ u.extract 75 123
  return ShareCommon.shareCommon' (mkAppN (mkConst ``routeFI_p₅_coreSegsProg) as)

open Lean Meta Elab Term in
elab "rest_program% " fld:ident fn:ident e:term : term => do
  let key ← realizeGlobalConstNoOverloadWithInfo fn
  let r ← elabTermAndSynthesize e none
  let mut t ← instantiateMVars (← inferType r)
  let mut found := false
  for _ in [:600] do
    match t with
    | .forallE n d b _ =>
      if n.eraseMacroScopes == fld.getId then
        t := d
        found := true
        break
      t := b
    | .mdata _ b => t := b
    | .letE _ _ v b _ => t := b.instantiate1 v
    | _ => break
  unless found do throwError "missing binder {fld.getId}"
  if fld.getId == `hKpI then
    let rhs := t.getAppArgs.back!
    let rhs := rhs.replace fun z =>
      if !z.hasLooseBVars then some z
      else if z.isAppOfArity ``OfNat.ofNat 3 && z.getAppArgs[0]!.isConstOf ``Nat then some z.getAppArgs[1]!
      else none
    if rhs.hasLooseBVars then throwError "open RHS after Nat literal normalization"
    return ShareCommon.shareCommon' rhs
  for _ in [:260] do
    match t with
    | .forallE _ d b _ =>
      if let some k := d.find? (fun z => z.isAppOf key && !z.hasLooseBVars) then
        return ShareCommon.shareCommon' k
      t := b
    | .mdata _ b => t := b
    | .letE _ _ v b _ =>
      if let some k := v.find? (fun z => z.isAppOf key && !z.hasLooseBVars) then
        return ShareCommon.shareCommon' k
      t := b.instantiate1 v
    | _ =>
      if let some k := t.find? (fun z => z.isAppOf key && !z.hasLooseBVars) then
        return ShareCommon.shareCommon' k
      break
  throwError "no closed {key} in {fld.getId}"

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
/-- **The placement facts of the visited island cores at an entry of the route** (Lemma 14.36;
`routeCoreBlocks_placeAt`, `routeFI_corePlaceProg`, `routeFI_corePlaceProg_le`, `walkRels_place_le`): the rest of
the inputs of the support witness at an entry (`routeWitnessRestR_route`) at the keyed programs of the data of the
blocks of the cores read at the environment of the entry (`routeCoreEnvProgs`), the word test `routeWordTP`, the
indices of the outer identities of the island walk with mirrors at the word tables and at the unions
(`routeCoreIdIdxIn`), and the placement of the segments of the visited cores in the definitions of the fold
(`hplace_K`, `hlen_K`), the segments at the programs of the data as those at the data of the cores (`hsegEq_K`,
`routeCoreSeg_progEq`), the segments of the cores as the fifth part (`hseg5`, `routeFI_p₅_coreSegsProg`), the
program of the indices of the outer identities read at the unions (`hKpI`), the tokens of the kind `2` told apart by
their offsets (`hinjU`, `routeKind_two_inj`) and the tokens of the descriptors of the top labels in the expression
(`hltDU`, `coreTopDescsProgram_flatMap_tok_lt`). -/
def routeWitnessRestRF {Γ : Type} [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] {k : ℕ}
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
  let wkAt := core_walk_at% (routeWitnessRestR_route X d Cp finite LT code₀' O TSg hsortL hgate)
  let tpAt := fun (x : Input D) (s : CExpr (𝐂₀.datum 𝐟 𝐜).signature) (_ : ℕ)
      (ρ _ : Equiv.Perm (ClassVariant D DL DR C)) =>
    tensPairsOf LT.Pt ((wkAt x).act (coreTensTwist (𝐂₀.datum 𝐟 𝐜).readerCount
      (textLabelCount (routeTDatum X)) (wkAt x) s ρ))
  let tdAt := fun (x : Input D) (s : CExpr (𝐂₀.datum 𝐟 𝐜).signature) (_ : ℕ)
      (ρ _ : Equiv.Perm (ClassVariant D DL DR C)) =>
    tensDirOf LT.Pt ((wkAt x).act (coreTensTwist (𝐂₀.datum 𝐟 𝐜).readerCount
      (textLabelCount (routeTDatum X)) (wkAt x) s ρ))
  let vp := routeWordClasses X (routeML X) (routeML_isLine X) (routeML_col X) (routeML_row X)
  let kseg := routeSharedKd X d Cp finite LT code₀' O
  let wordSeg := rest_program% hlen_K routeWordTabSegment
    (routeWitnessRestR_route X d Cp finite LT code₀' O TSg hsortL hgate)
  let coresAt := rest_program% hlen_K routeFICoresProgram
    (routeWitnessRestR_route X d Cp finite LT code₀' O TSg hsortL hgate)
  let sitesAt := rest_program% hlen_K routeFISitesJP
    (routeWitnessRestR_route X d Cp finite LT code₀' O TSg hsortL hgate)
  let descsAt := rest_program% hlen_K routeFIDescsProgram
    (routeWitnessRestR_route X d Cp finite LT code₀' O TSg hsortL hgate)
  let baseAt := rest_program% hlen_K routeFIb₄
    (routeWitnessRestR_route X d Cp finite LT code₀' O TSg hsortL hgate)
  let idAt := rest_program% hKpI routeIdIdxKP
    (routeWitnessRestR_route X d Cp finite LT code₀' O TSg hsortL hgate)
  let wtAt := coreWtIdxKP vp coresAt sitesAt descsAt baseAt (0, 1, (0, false), 0) ((routeML X).blocks * vp.classes)
  let shpAt := EvenProg.routeShapeProgram (LT.env).Tb (LT.env).LB (LT.env).Gl (𝐂₀.datum 𝐟 𝐜)
      (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X))
    (𝐃ᵢ.leafNVR (routeRail X) + 𝐃ᵢ.turnKR (routeRail X) * 𝐃ᵢ.leafNWR (routeRail X) +
      𝐃ᵢ.turnKR (routeRail X) + 1) (𝐃ᵢ.leafKOR (routeRail X)) code₀'
    (routeLocLP (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
    (routeStripLP (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) LT.leafFlagP
    (routeSharedTurnLP X d Cp finite LT) (routeWordLenProgram (LT.env).Tb (LT.env).LB (LT.env).Gl (𝐂₀.datum 𝐟 𝐜)
      (textLabelCount (routeTDatum X)))
  let keyedAt := routeCoreEnvProgs (T := 𝐓𝐋) (readers := (𝐂₀.datum 𝐟 𝐜).readerCount)
      (hreaders := routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (P := LT.Pt)
      (code := textLabelCode (routeTDatum X)) (hrL := routeReaders_le_textLabelCount X) (X := 𝐗𝐑)
      (wt := (routeCoreSharedE X d Cp finite LT code₀' O).wt)
      (Cons := (routeCoreSharedE X d Cp finite LT code₀' O).Cons)
      (prowL := (routeCoreSharedE X d Cp finite LT code₀' O).prowL)
      (lift := (routeCoreSharedE X d Cp finite LT code₀' O).lift)
      (ty := (routeCoreSharedE X d Cp finite LT code₀' O).ty)
      (lmatL := (routeCoreSharedE X d Cp finite LT code₀' O).lmatL)
      (expK := expOfKeyU 𝐗𝐑 (fun ξ => eraseDecorated (𝐏𝐟 ξ)))
      (coordsK := coordsOfKeyU 𝐗𝐑 (fun ξ => eraseDecorated (𝐏𝐟 ξ)) (fun ξ => 𝐃ᵢ.routeWP (routeRail X) (𝐏𝐟 ξ)))
      (twistOf := coreTwistOf (textLabelCode (routeTDatum X))) (X' := 𝐗𝐑)
      (ok := fun l c => (routeTL X).Reached (routeML X) l c) (keys := 𝐃ᵢ.leafKeysNR (routeRail X))
      (KLE := 𝐃ᵢ.locKeysR (routeRail X)) (KW := 𝐃ᵢ.keyK (routeRail X))
      (Tb := (LT.env).Tb) (LB := (LT.env).LB) (Gl := (LT.env).Gl) (eC := InputBits D)
      (uW := uWinLP LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))
        (textLabelCount (routeTDatum X)) routeDecProgram (𝐃ᵢ.keyK (routeRail X)))
      (VC := vp) (cw := textLabelCode (routeTDatum X)) (act := 𝔞) (shP := shpAt)
      (BaseP := secondFibreBaseProgram wordSeg) (rdsProgram := kseg.segment.rdsProgram) (readP := kseg.readP)
      (lenP := wordSeg.lenP) (dirP := kseg.dirP)
      (startP := pairProgProgram (InputBits D) _ (EvenProg.startELP (LT.env).Tb (LT.env).LB (LT.env).Gl (𝐂₀.datum 𝐟 𝐜)
      (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X))))
      (inPtP := pairProgProgram (InputBits D) _ (EvenProg.liftInPP (EvenProg.elLRecs (LT.env).Tb (LT.env).LB (LT.env).Gl
      (𝐂₀.datum 𝐟 𝐜)
      (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X)))))
      (outPtP := pairProgProgram (InputBits D) _ (EvenProg.liftOutPP (EvenProg.elLRecs (LT.env).Tb (LT.env).LB (LT.env).Gl
      (𝐂₀.datum 𝐟 𝐜)
      (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X)))))
      (idIdxK := idAt) (wtIdxK := wtAt)
  let wordAt := routeWordTP (LT.env).Tb (LT.env).LB (LT.env).Gl (𝐂₀.datum 𝐟 𝐜)
      (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X)) (InputBits D)
  let p5At := rest_program% hseg5 routeFIp₅
    (routeWitnessRestR_route X d Cp finite LT code₀' O TSg hsortL hgate (Kp := keyedAt) (wordK := wordAt))
  let walkAt := routeWalkEnvP LT.env.Tb LT.env.LB LT.env.Gl (𝐂₀.datum 𝐟 𝐜)
    (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X))
    (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝔞 (InputBits D) (routeEnvIn X d Cp finite LT.env) 𝐗
    (routeNTPrograms X).readLetter (readLetter_run_route X (routeNTPrograms X))
    (textLabelCode (routeTDatum X)) code₀'
  let fifthAt := fun (x : Input D) => (route_p5_at% p5At walkAt) (Kp := keyedAt) (wordTP := wordAt)
        (tensPairs := tpAt x) (tensDir := tdAt x) (carriesC := routeCarry X)
        (x := x) (c := 𝐜𝐟 x)
        (henv := Prod.ext (routeEnvIn_fst X d Cp finite (LT.env) x []) rfl)
        (islandTokProgram := routeIslandTokP X code₀') (hisl := routeIslandTokP_tokens X code₀')
        (hleaf := EvenProg.leafTestTokProgram_tokens code₀'
            (routeLocLP (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
            (routeStripLP (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) LT.leafFlagP
            (routeCoreSharedE X d Cp finite LT code₀' O).hlocL (routeStripLP_run (routeTable X (routeTyping X))
                (routeTable X (routeTyping X)).islandLabel)
          (routeCoreSharedE X d Cp finite LT code₀' O).hleafL)
        (htoks := fun y => by kernel_refl) (htag := rfl) (hstart := rfl)
        (hoff := rfl) (hislK := rfl) (hcoreK := rfl) (hislCK := rfl) (hinPt := rfl) (houtPt := rfl)
        (hlocL := (routeCoreSharedE X d Cp finite LT code₀' O).hlocL) (stripL := 𝐃ᵢ.stripL)
            (hstripL := routeStripLP_run (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
        (hleafL := (routeCoreSharedE X d Cp finite LT code₀' O).hleafL) (hCp := rfl)
        (htP := fun s q v hs hk ρ σ => by
          have h0 := routeWalkEnvProgram_run LT.env.Tb LT.env.LB LT.env.Gl (𝐂₀.datum 𝐟 𝐜)
            (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X))
            (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝔞 (InputBits D) (routeEnvIn X d Cp finite LT.env) 𝐗
            (routeNTPrograms X).readLetter (readLetter_run_route X (routeNTPrograms X))
            (textLabelCode (routeTDatum X)) code₀' x (𝐜𝐟 x) (𝐏𝐟 x) _
            (Prod.ext (routeEnvIn_fst X d Cp finite LT.env x []) rfl)
          have ht := routeSegTokens h0.symm (routeIslandTokP X code₀') _
            (routeIslandTokP_tokens X code₀') (routeCarry X) EvenProg.SubAt.refl
          simp only [pairEnvProgram_run]
          exact tensPairsFP_run _ _ _ _ LT.Pt _ _ _ (wkAt x) _ _ _ _ _ _ _
            (SegTokens.env_at (bits := InputBits D) (x := x) (h := ht) ..) hs hk _ ρ σ)
        (htD := fun s q v hs hk ρ σ r => by
          have h0 := routeWalkEnvProgram_run LT.env.Tb LT.env.LB LT.env.Gl (𝐂₀.datum 𝐟 𝐜)
            (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X))
            (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝔞 (InputBits D) (routeEnvIn X d Cp finite LT.env) 𝐗
            (routeNTPrograms X).readLetter (readLetter_run_route X (routeNTPrograms X))
            (textLabelCode (routeTDatum X)) code₀' x (𝐜𝐟 x) (𝐏𝐟 x) _
            (Prod.ext (routeEnvIn_fst X d Cp finite LT.env x []) rfl)
          have ht := routeSegTokens h0.symm (routeIslandTokP X code₀') _
            (routeIslandTokP_tokens X code₀') (routeCarry X) EvenProg.SubAt.refl
          simp only [pairEnvProgram_run]
          exact tensDirFP_run _ _ _ _ LT.Pt _ _ _ (wkAt x) _ _ _ _ _ _ _
            (SegTokens.env_at (bits := InputBits D) (x := x) (h := ht) ..) hs hk _ ρ σ r) ..
  let base5At := rest_program% hlen_K routeFIb₅
    (routeWitnessRestR_route X d Cp finite LT code₀' O TSg hsortL hgate)
  have baseAtCtx : ∀ x, ((routeEnvIn X d Cp finite LT.env).run (x, [])).2 =
      (routeCoreCtxAt X d Cp finite LT code₀' O x).b₀ := by
    intro x
    apply Eq.trans (congrArg (fun P => (Program.run P (x, [])).2) (routeEnvIn_eq_kept X d Cp finite LT code₀' O))
    kernel_exact congrArg Prod.snd (routeCoreCtxAt X d Cp finite LT code₀' O x).henv₀
  let trAt := routeWitnessTrCP LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (𝐂₀.datum 𝐟 𝐜)
      (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X)) (InputBits D)
      (textLabelCode (routeTDatum X)) (routeReaders_le_textLabelCount X) LT.Pt 𝐗𝐑
      (routeCoreSharedE X d Cp finite LT code₀' O).wt (routeCoreSharedE X d Cp finite LT code₀' O).Cons
      (routeCoreSharedE X d Cp finite LT code₀' O).lift (routeCoreSharedE X d Cp finite LT code₀' O).ty
      (routeCoreSharedE X d Cp finite LT code₀' O).lmatL (𝐃ᵢ.locKeysR (routeRail X)) LT.Rd
      (𝐃ᵢ.leafNVR (routeRail X) + 𝐃ᵢ.turnKR (routeRail X) * 𝐃ᵢ.leafNWR (routeRail X) + 𝐃ᵢ.turnKR (routeRail X) + 1)
      (𝐃ᵢ.leafKOR (routeRail X)) (routeTL X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X))
      (𝐃ᵢ.keyK (routeRail X)) code₀' (routeCoreSharedE X d Cp finite LT code₀' O).locLP
      (routeCoreSharedE X d Cp finite LT code₀' O).stripLP (routeCoreSharedE X d Cp finite LT code₀' O).leafLP
      (routeTurnLU LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))
        (textLabelCount (routeTDatum X)) (𝐃ᵢ.keyK (routeRail X))
        (uWinLP LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))
          (textLabelCount (routeTDatum X)) routeDecProgram (𝐃ᵢ.keyK (routeRail X)))
        (𝐃ᵢ.leafKeysR (routeRail X)) (𝐃ᵢ.locKeysR (routeRail X))
        (coordsOfKeyU 𝐗𝐑 (fun ξ => eraseDecorated (𝐏𝐟 ξ)) (fun ξ => 𝐃ᵢ.routeWP (routeRail X) (𝐏𝐟 ξ))))
      (routeWordLenProgram LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (𝐂₀.datum 𝐟 𝐜) (textLabelCount (routeTDatum X)))
  have keysAt := fun x : Input D =>
    routeCore_keyFacts 𝐃ᵢ (routeRail X) LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl _
          (textLabelCode (routeTDatum X)) 𝔞 code₀' (tablePerm_dual D DL DR C X.fixed X.finite) 𝐏𝐟 x (𝐜𝐟 x)
              (routeCoreCtxAt X d Cp finite LT code₀' O x).b₀
          (routeStripL X) (routeCoreCtxAt X d Cp finite LT code₀' O x).hc
          (fun s' _ _ hs' _ => CExpr.portWords_named_of_addrsIn s'
            (CExpr.addrsIn_of_subAt (routeCoreCtxAt X d Cp finite LT code₀' O x).hcN hs'))
          (routeCoreCtxAt X d Cp finite LT code₀' O x).hties
          (fun s' _ _ hs' _ => CExpr.tokNamed_of_addrsIn s'
            (CExpr.addrsIn_of_subAt (routeCoreCtxAt X d Cp finite LT code₀' O x).hcN hs'))
          (routeEnvIn_facts (h := (routeCoreCtxAt X d Cp finite LT code₀' O x).henv₀) ..).2.2.1
  have envAtKept := fun x : Input D =>
    envLP_run_congr LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl 𝐓𝐋 (textLabelCode (routeTDatum X)) 𝔞 code₀'
      (X := 𝐗) (X' := 𝐗𝐑) rfl (routeNTPrograms X).readLetter (readLetter_run_route X (routeNTPrograms X))
      (CompileProg.nameLetterProgram _) (routeLetter_val 𝐂₀) (𝐜𝐟 x) (𝐏𝐟 x) []
      (routeCoreCtxAt X d Cp finite LT code₀' O x).b₀
  have segEqAt : rest_binder% hsegEq_K (routeWitnessRestR_route X d Cp finite LT code₀' O TSg hsortL hgate
      (Kp := keyedAt) (wordK := wordAt) (tPK := tpAt) (tDK := tdAt)) :=
    fun x Ko l s t hcl i hi hKi hiL' => by
      have hE0 := routeWalkEnvProgram_run LT.env.Tb LT.env.LB LT.env.Gl (𝐂₀.datum 𝐟 𝐜)
        (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X))
        (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀)
        (copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X)))
        (InputBits D) (routeEnvIn X d Cp finite LT.env) 𝐗 (routeNTPrograms X).readLetter
        (readLetter_run_route X (routeNTPrograms X)) (textLabelCode (routeTDatum X)) code₀' x (𝐜𝐟 x) (𝐏𝐟 x) _
        (Prod.ext (routeEnvIn_fst X d Cp finite LT.env x []) rfl)
      have hE := (pairEnvProgram_run (InputBits D) _ (routeWalkEnvP LT.env.Tb LT.env.LB LT.env.Gl (𝐂₀.datum 𝐟 𝐜)
        (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X))
        (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀)
        (copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X)))
        (InputBits D) (routeEnvIn X d Cp finite LT.env) 𝐗 (routeNTPrograms X).readLetter
        (readLetter_run_route X (routeNTPrograms X)) (textLabelCode (routeTDatum X)) code₀') x)
        |>.trans (congrArg (Prod.mk x) hE0)
      let envX := (routeWalkEnvP LT.env.Tb LT.env.LB LT.env.Gl (𝐂₀.datum 𝐟 𝐜)
        (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X))
        (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝔞 (InputBits D) (routeEnvIn X d Cp finite LT.env) 𝐗
        (routeNTPrograms X).readLetter (readLetter_run_route X (routeNTPrograms X))
        (textLabelCode (routeTDatum X)) code₀').run x
      have hlen := routeTok_len hE0.symm
      have Ht := routeSegTokens hE0.symm (routeIslandTokP X code₀') _
        (routeIslandTokP_tokens X code₀') (routeCarry X) EvenProg.SubAt.refl
      have hcoreIsl : ∀ f g q' v', EvenProg.SubAt (𝐜𝐟 x) 0 0 (.comp f g) q' v' →
          (EvenProg.islELP LT.env.Tb LT.env.LB LT.env.Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))
            (textLabelCount (routeTDatum X)) (routeIslandTokP X code₀')).run
            (envX, EvenProg.rootAt q' (.comp f g)) =
            isIslandC (coreCloseL (routeCoreOf (routeTable X (routeTyping X))
              (routeTable X (routeTyping X)).islandLabel)) (.comp f g) := by
        intro f g q' v' hs
        unfold envX
        rw [hE0, EvenProg.islELP_run]
        erw [EvenProg.envLP_run]
        dsimp only
        erw [EvenProg.sliceAt_root code₀' (eraseDecorated (𝐏𝐟 x)) [] (𝐜𝐟 x) hs, routeIslandTokP_tokens]
      have hmem := EvenProg.rowVisit_mem_visitedCores Ko.hv Ko.hn Ko.hI 1
      have hcE : coresAt.run (x, envX) = (fiCoresProgram LT.env.Tb LT.env.LB LT.env.Gl (𝐂₀.datum 𝐟 𝐜)
          (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X)) (routeIslandTokP X code₀')
          (routeCarry X) 1 1).run envX := by
        simp only [coresAt, routeFICoresProgram, Program.comp_run, projectSecond_run]
      have hi0 : i < (coresAt.run (x, envX)).length := by kernel_exact hi
      have hi' := Nat.lt_of_lt_of_eq hi0 (congrArg List.length hcE)
      have he' := (List.getElem_of_eq hcE hi0).symm
      have he'' : (coresAt.run (x, envX))[i] = (EvenProg.rootAt Ko.tq (.comp Ko.cl Ko.U),
          Ko.tq + Ko.cl.tokens.length, Ko.U.tokens.length, Ko.vR.ρ) := by
        kernel_exact hKi.trans (congrArg (fun cl : CExpr (𝐂₀.datum 𝐟 𝐜).signature =>
          (EvenProg.rootAt Ko.tq (.comp cl Ko.U), Ko.tq + cl.tokens.length, Ko.U.tokens.length, Ko.vR.ρ)) hcl.symm)
      have hvCore := visitedCores_getElem_of_coreDataP _ _ _ _ _
        (EvenProg.envOffProgram LT.env.Tb LT.env.LB LT.env.Gl (𝐂₀.datum 𝐟 𝐜)
          (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X)))
        _ _ _ _ 1 1 _ _ (routeCarry X) _ _ (𝐜𝐟 x) hlen Ht hcoreIsl hi' hmem (he'.trans he'')
      have hiL := hvCore.choose
      have hKy := hvCore.choose_spec
      segment_data keyedAt produces_segment api wkV evV blockAt idx2 wt2 segByStrip targetAt offR
        repB0 dcode0 outL0 repO0
        tg0 off0 isl0 cor0 leaf0 toks0 segR callBlock p0 idL ui up wtL jb0 p5At
      have h0 := routeWalkEnvProgram_run LT.env.Tb LT.env.LB LT.env.Gl (𝐂₀.datum 𝐟 𝐜)
        (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X))
        (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝔞 (InputBits D) (routeEnvIn X d Cp finite LT.env) 𝐗
        (routeNTPrograms X).readLetter (readLetter_run_route X (routeNTPrograms X))
        (textLabelCode (routeTDatum X)) code₀' x (𝐜𝐟 x) (𝐏𝐟 x) _
        (Prod.ext (routeEnvIn_fst X d Cp finite LT.env x []) (baseAtCtx x))
      have heK := (h0.trans (envAtKept x)).symm
      have htks : envX.1.1.1 = (𝐜𝐟 x).tokens := by unfold envX; erw [hE0, EvenProg.envLP_run]
      have hrecs : envX.1.1.2 = EvenProg.recsOf code₀' (eraseDecorated (𝐏𝐟 x)) [] (𝐜𝐟 x) 0 0 := by
        unfold envX
        erw [hE0, EvenProg.envLP_run]
      have hW : 1 ≤ coreWidth (routeML X).blocks (coreDirN LT.Pt) vp.classes :=
        Nat.le_trans (routeML_blocks_pos X) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      have hn := Ko.hn.trans (congrArg (fun f => CExpr.comp f Ko.U) hcl)
      have hoff0 := RowVisitsAt.envOffProgram_run_compR LT.env.Tb LT.env.LB LT.env.Gl
        (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X)) Ko.hv hn envX htks rfl
      have hoff := (pairProgProgram_run (InputBits D) _
        (EvenProg.envOffProgram LT.env.Tb LT.env.LB LT.env.Gl (𝐂₀.datum 𝐟 𝐜)
          (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X))) x envX
        (Ko.tq + (CExpr.table (S := (𝐂₀.datum 𝐟 𝐜).signature) l s t).tokens.length)).trans hoff0
      have hyt := hKy.trans (congrArg (fun cl : CExpr (𝐂₀.datum 𝐟 𝐜).signature =>
        (EvenProg.rootAt Ko.tq (.comp cl Ko.U), Ko.U, Ko.tq + cl.tokens.length, Ko.vR.ρ)) hcl)
      have hv := Ko.hv.subAt.choose_spec
      have hs := (congrArg (fun u => EvenProg.SubAt (𝐜𝐟 x) 0 0 u Ko.tq Ko.hv.subAt.choose) hn).mp hv
      have hU := EvenProg.SubAt.compR hs
      have hword : ∀ q, (EvenProg.tokAt (𝐜𝐟 x).tokens q).1 = 2 ∨
          (EvenProg.tokAt (𝐜𝐟 x).tokens q).1 = 3 → wordAt.run ((x,envX), q) = true := by
        intro q h
        apply (routeWordTP_iff LT.env.Tb LT.env.LB LT.env.Gl (𝐂₀.datum 𝐟 𝐜)
          (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X)) (InputBits D) x envX q).2
        rw [htks]
        rcases h with h | h <;> simp only [EvenProg.wordInd, h] <;> decide
      have hpw := routeFICoresProgram_pairwise LT.env.Tb LT.env.LB LT.env.Gl (𝐂₀.datum 𝐟 𝐜)
        (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X)) (InputBits D)
        (routeIslandTokP X code₀') (routeCarry X) 1 1 (x,envX)
      have hpc0 : ((coresAt.run (x,envX))[i]'hi0).1 =
          EvenProg.rootAt Ko.tq (.comp (.table l s t) Ko.U) := by
        kernel_exact congrArg Prod.fst hKi
      have segBody := api (x := x) (e := envX) (code₀ := code₀') (c := 𝐜𝐟 x) (P₀ := 𝐏𝐟 x)
        (htoks := htks) (hrecs := hrecs) (wp := 𝐃ᵢ.routeWP (routeRail X) (𝐏𝐟 x))
        (tagP := tg0) (offP := off0) (islP := isl0) (carries := routeCarry X)
        (Ht := by kernel_exact (SegTokens.env_at (bits := InputBits D) (x := x) (h := Ht) ..))
        (localL := fun l' => 𝐃ᵢ.closeL l' || 𝐃ᵢ.localL l') (stripL := routeStripL X) (leafL := 𝐃ᵢ.leafL)
        (island := isIslandC (coreCloseL (routeCoreOf (routeTable X (routeTyping X))
          (routeTable X (routeTyping X)).islandLabel)))
        (toksP := toks0) (coreP := cor0) (islCP := leaf0) (wordTP := wordAt)
        (ρ₀ := 1) (σ₀ := 1) (β₀P := base5At) (repB := repB0) (dcode := dcode0) (outLeftB := outL0) (repO := repO0)
        (tensPairs := tpAt x) (tensDir := tdAt x) (hW := hW) (hlen := by kernel_exact hlen)
        (hcore := by kernel_exact hcoreIsl)
        (htok := fun cl U q v h _ => by
          kernel_exact (SegTokens.env_at (bits := InputBits D) (x := x) (h := (routeSegTokens hE0.symm _ _
            (EvenProg.leafTestTokProgram_tokens code₀'
              (routeLocLP (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
              (routeStripLP (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) LT.leafFlagP
              (routeCoreSharedE X d Cp finite LT code₀' O).hlocL 𝐡𝐬𝐋
              (routeCoreSharedE X d Cp finite LT code₀' O).hleafL) (routeCarry X) (EvenProg.SubAt.compR h))) ..))
        (i := i) (hi := by kernel_exact hiL) (idIdx₂ := idx2) (wtIdx₂ := wt2) (tokOfBlock := blockAt)
        (hmono := by
          kernel_exact routeWordTP_hmono LT.env.Tb LT.env.LB LT.env.Gl (𝐂₀.datum 𝐟 𝐜)
            (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X)) (InputBits D) x envX)
        (hident := by
          use_visited_core hyt
          intro c' q' off' ρ' s' st' hc hk
          have hid := idL (wordTP := wordAt) (W := coreWidth (routeML X).blocks (coreDirN LT.Pt) vp.classes)
            (inProgram := wkV.inProgram) (outP := wkV.outP) (carries := routeCarry X) (island := isLeafC 𝐃ᵢ.leafL)
            (localL := fun l' => 𝐃ᵢ.closeL l' || 𝐃ᵢ.localL l') (stripL := routeStripL X) (leafL := 𝐃ᵢ.leafL)
            (e := (x,envX)) (x := x) (hctx := by kernel_refl)
            (jbOf := jb0) (hjb := by
              intro o
              simp only [pairAtProgram_run, EvenProg.routeOuterJbProgram_run]
              kernel_refl)
            (uI := ui) (uIP := up) (huI := by
              intro t' off' ρ σ cor col K'
              unfold up
              simp only [unionIdxProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run,
                projectSecond_run, EvenProg.addP_run, CoreProg.natMulProgram_run, CoreProg.lengthProgram_run, constant_run,
                ofFiniteDomain_run]
              kernel_refl)
            (c := 𝐜𝐟 x) (htokE := by
              intro q
              simp only [EvenProg.getDP_run, projectSecond_run, Program.comp_run, projectFirst_run, pairOnProgram_run,
                EvenProg.elToks_run, htks]
              kernel_refl)
            (hword := hword) (hU := hU) (off₀ := _) (ρ₀ := Ko.vR.ρ) (s₀ := 1) (st₀ := _)
            (pc := EvenProg.rootAt Ko.tq (.comp (.table l s t) Ko.U)) (ρc := Ko.vR.ρ)
            c' q' off' ρ' s' st' hc hk
          have hj := (coreKind_eq_ident _ _ _ hk).choose_spec
          refine ⟨hid.1, fun col K => ?_⟩
          have hl := hid.2 col K
          match_at_identity hl hj)
        (hwt := by
          use_visited_core hyt
          intro f g q' off' ρ' s' st' hc hni hk
          kernel_exact wtL (wordTP := wordAt) (W := coreWidth (routeML X).blocks (coreDirN LT.Pt) vp.classes)
            (inProgram := wkV.inProgram) (outP := wkV.outP) (carries := routeCarry X) (island := isLeafC 𝐃ᵢ.leafL)
            (localL := fun l' => 𝐃ᵢ.closeL l' || 𝐃ᵢ.localL l') (stripL := routeStripL X) (leafL := 𝐃ᵢ.leafL)
            (e := (x,envX)) (hpw := hpw) (hi := hi0) (hpc := hpc0) (ρc := Ko.vR.ρ)
            (hword := hword) (hU := hU) (off₀ := _) (ρ₀ := Ko.vR.ρ) (s₀ := 1) (st₀ := _)
            f g q' off' ρ' s' st' hc hni hk)
        (htob := by
          use_visited_core hyt
          intro f g q' off' ρ' s' st' hc hni
          token_at_call callBlock hW p0 hc hni)
        (hKL := by
          unfold envX
          erw [← heK]
          kernel_exact (keysAt x).1)
        (hin := by kernel_exact inPC_congr (T := 𝐓𝐋) (X := 𝐗) (X' := 𝐗𝐑) (ws := eraseDecorated (𝐏𝐟 x)) rfl)
        (hout := by kernel_exact outPC_congr (T := 𝐓𝐋) (X := 𝐗) (X' := 𝐗𝐑) (ws := eraseDecorated (𝐏𝐟 x)) rfl)
        (hKF := by
          unfold envX
          erw [← heK]
          kernel_exact (keysAt x).2.1)
        (hKLEK := (keysAt x).2.2.1) (hwp := (keysAt x).2.2.2)
        (tq := Ko.tq) (node := .comp (.table l s t) Ko.U) (cl := .table l s t) (U := Ko.U) (ρc' := Ko.vR.ρ)

        (hKy := hyt)
        (hy := rfl)
        (hnode := rfl) (l := l) (s := s) (t := t) (hclT := rfl)
        (off' := offR) (hoff := by kernel_exact hoff) (hβ := rfl) ..
      have hstrip : 𝐃ᵢ.stripL = routeStripL X := by kernel_exact coreStripL_routeCoreOf X
      apply Eq.trans (congrArg segByStrip hstrip)
      have hR := (congrArg (segR envX) hoff).trans (congrArg (fun e => segR e offR) heK.symm)
      finish_segment segBody hR
  routeWitnessRestR_route X d Cp finite LT code₀' O TSg hsortL hgate
    (Kp := keyedAt) (wordK := wordAt)
    (hplace_K := fun x Ko l s t hcl i hi hKi => by
      have hE0 := routeWalkEnvProgram_run LT.env.Tb LT.env.LB LT.env.Gl (𝐂₀.datum 𝐟 𝐜)
        (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X))
        (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀)
        (copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X)))
        (InputBits D) (routeEnvIn X d Cp finite LT.env) 𝐗 (routeNTPrograms X).readLetter
        (readLetter_run_route X (routeNTPrograms X)) (textLabelCode (routeTDatum X)) code₀' x (𝐜𝐟 x) (𝐏𝐟 x) _
        (Prod.ext (routeEnvIn_fst X d Cp finite LT.env x []) rfl)
      have hE := (pairEnvProgram_run (InputBits D) _ (routeWalkEnvP LT.env.Tb LT.env.LB LT.env.Gl (𝐂₀.datum 𝐟 𝐜)
        (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X))
        (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀)
        (copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X)))
        (InputBits D) (routeEnvIn X d Cp finite LT.env) 𝐗 (routeNTPrograms X).readLetter
        (readLetter_run_route X (routeNTPrograms X)) (textLabelCode (routeTDatum X)) code₀') x)
        |>.trans (congrArg (Prod.mk x) hE0)
      let envX := (routeWalkEnvP LT.env.Tb LT.env.LB LT.env.Gl (𝐂₀.datum 𝐟 𝐜)
        (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X))
        (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝔞 (InputBits D) (routeEnvIn X d Cp finite LT.env) 𝐗
        (routeNTPrograms X).readLetter (readLetter_run_route X (routeNTPrograms X))
        (textLabelCode (routeTDatum X)) code₀').run x
      have hlen := routeTok_len hE0.symm
      have Ht := routeSegTokens hE0.symm (routeIslandTokP X code₀') _
        (routeIslandTokP_tokens X code₀') (routeCarry X) EvenProg.SubAt.refl
      have hcoreIsl : ∀ f g q' v', EvenProg.SubAt (𝐜𝐟 x) 0 0 (.comp f g) q' v' →
          (EvenProg.islELP LT.env.Tb LT.env.LB LT.env.Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))
            (textLabelCount (routeTDatum X)) (routeIslandTokP X code₀')).run
            (envX, EvenProg.rootAt q' (.comp f g)) =
            isIslandC (coreCloseL (routeCoreOf (routeTable X (routeTyping X))
              (routeTable X (routeTyping X)).islandLabel)) (.comp f g) := by
        intro f g q' v' hs
        unfold envX
        rw [hE0, EvenProg.islELP_run]
        erw [EvenProg.envLP_run]
        dsimp only
        erw [EvenProg.sliceAt_root code₀' (eraseDecorated (𝐏𝐟 x)) [] (𝐜𝐟 x) hs, routeIslandTokP_tokens]
      have hmem := EvenProg.rowVisit_mem_visitedCores Ko.hv Ko.hn Ko.hI 1
      have hcE : coresAt.run (x, envX) = (fiCoresProgram LT.env.Tb LT.env.LB LT.env.Gl (𝐂₀.datum 𝐟 𝐜)
          (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X)) (routeIslandTokP X code₀')
          (routeCarry X) 1 1).run envX := by
        simp only [coresAt, routeFICoresProgram, Program.comp_run, projectSecond_run]
      have hi0 : i < (coresAt.run (x, envX)).length := by kernel_exact hi
      have hi' := Nat.lt_of_lt_of_eq hi0 (congrArg List.length hcE)
      have he' := (List.getElem_of_eq hcE hi0).symm
      have he'' : (coresAt.run (x, envX))[i] = (EvenProg.rootAt Ko.tq (.comp Ko.cl Ko.U),
          Ko.tq + Ko.cl.tokens.length, Ko.U.tokens.length, Ko.vR.ρ) := by
        kernel_exact hKi.trans (congrArg (fun cl : CExpr (𝐂₀.datum 𝐟 𝐜).signature =>
          (EvenProg.rootAt Ko.tq (.comp cl Ko.U), Ko.tq + cl.tokens.length, Ko.U.tokens.length, Ko.vR.ρ)) hcl.symm)
      have hvCore := visitedCores_getElem_of_coreDataP _ _ _ _ _
        (EvenProg.envOffProgram LT.env.Tb LT.env.LB LT.env.Gl (𝐂₀.datum 𝐟 𝐜)
          (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X)))
        _ _ _ _ 1 1 _ _ (routeCarry X) _ _ (𝐜𝐟 x) hlen Ht hcoreIsl hi' hmem (he'.trans he'')
      have hiL := hvCore.choose
      have hKy := hvCore.choose_spec
      have hprog := (core_place_at% routeFI_corePlaceProg (fifthAt x))
        (e := walkAt.run x) (hee := rfl) (hpre := rfl) (i := i) (hi := hiL) ..
      have hseg := segEqAt x Ko l s t hcl i hi hKi hiL
      exact walk_place_of_segment _ _ _ _ _ _ _ _ _ _ _ _ _ hiL hKy hprog hseg _ (by kernel_refl) (by kernel_refl))
    (hsegEq_K := segEqAt)
    (hseg5 := fifthAt)
    (tPK := tpAt) (tDK := tdAt) (hσ₁ := rfl)
    (hKpI := rfl)
    (hinjU := fun x t ht hk t' ht' hk' ho => by
      have hE0 := routeWalkEnvProgram_run LT.env.Tb LT.env.LB LT.env.Gl (𝐂₀.datum 𝐟 𝐜)
        (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X))
        (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀)
        (copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X)))
        (InputBits D) (routeEnvIn X d Cp finite LT.env) 𝐗 (routeNTPrograms X).readLetter
        (readLetter_run_route X (routeNTPrograms X)) (textLabelCode (routeTDatum X)) code₀' x (𝐜𝐟 x) (𝐏𝐟 x) _
        (Prod.ext (routeEnvIn_fst X d Cp finite LT.env x []) rfl)
      simp only [pairEnvProgram_run, pairAtProgram_run, pairOnProgram_run] at ht hk ht' hk' ho
      exact EvenProg.routeKind_two_inj (Tb := LT.env.Tb) (LB := LT.env.LB) (Gl := LT.env.Gl)
        (code₀ := code₀') (routeCoreSharedE X d Cp finite LT code₀' O).hlocL 𝐡𝐬𝐋
        (routeCoreSharedE X d Cp finite LT code₀' O).hleafL (walkAt.run x) (c := 𝐜𝐟 x) (P₀ := 𝐏𝐟 x)
        (htoks := by unfold walkAt; erw [hE0, EvenProg.envLP_run])
        (hrecs := by unfold walkAt; erw [hE0, EvenProg.envLP_run])
        (fun t => (fiOffAtProgram LT.env.Tb LT.env.LB LT.env.Gl (𝐂₀.datum 𝐟 𝐜)
          (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X))).run (walkAt.run x, t))
        (fun t => by rw [fiOffAtProgram_run, EvenProg.envOffP_run, EvenProg.startELP_run])
        (t := t) (by simpa only [EvenProg.elToks_run] using ht) hk t'
        (by simpa only [EvenProg.elToks_run] using ht') hk' ho)
    (hltDU := fun x dd hdd => by
      have hE0 := routeWalkEnvProgram_run LT.env.Tb LT.env.LB LT.env.Gl (𝐂₀.datum 𝐟 𝐜)
        (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X))
        (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀)
        (copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X)))
        (InputBits D) (routeEnvIn X d Cp finite LT.env) 𝐗 (routeNTPrograms X).readLetter
        (readLetter_run_route X (routeNTPrograms X)) (textLabelCode (routeTDatum X)) code₀' x (𝐜𝐟 x) (𝐏𝐟 x) _
        (Prod.ext (routeEnvIn_fst X d Cp finite LT.env x []) rfl)
      let envX := (routeWalkEnvP LT.env.Tb LT.env.LB LT.env.Gl (𝐂₀.datum 𝐟 𝐜)
        (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X))
        (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝔞 (InputBits D) (routeEnvIn X d Cp finite LT.env) 𝐗
        (routeNTPrograms X).readLetter (readLetter_run_route X (routeNTPrograms X))
        (textLabelCode (routeTDatum X)) code₀').run x
      have hlen := routeTok_len hE0.symm
      have Ht := routeSegTokens hE0.symm (routeIslandTokP X code₀') _
        (routeIslandTokP_tokens X code₀') (routeCarry X) EvenProg.SubAt.refl
      have hcoreIsl : ∀ f g q' v', EvenProg.SubAt (𝐜𝐟 x) 0 0 (.comp f g) q' v' →
          (EvenProg.islELP LT.env.Tb LT.env.LB LT.env.Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))
            (textLabelCount (routeTDatum X)) (routeIslandTokP X code₀')).run
            (envX, EvenProg.rootAt q' (.comp f g)) =
            isIslandC (coreCloseL (routeCoreOf (routeTable X (routeTyping X))
              (routeTable X (routeTyping X)).islandLabel)) (.comp f g) := by
        intro f g q' v' hs
        unfold envX
        rw [hE0, EvenProg.islELP_run]
        erw [EvenProg.envLP_run]
        dsimp only
        erw [EvenProg.sliceAt_root code₀' (eraseDecorated (𝐏𝐟 x)) [] (𝐜𝐟 x) hs, routeIslandTokP_tokens]
      have hcE : coresAt.run (x, envX) = (fiCoresProgram LT.env.Tb LT.env.LB LT.env.Gl (𝐂₀.datum 𝐟 𝐜)
          (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X)) (routeIslandTokP X code₀')
          (routeCarry X) 1 1).run envX := by
        simp only [coresAt, routeFICoresProgram, Program.comp_run, projectSecond_run]
      have hr := coreDataProgram_run _ _ _ _ _
        (EvenProg.envOffProgram LT.env.Tb LT.env.LB LT.env.Gl (𝐂₀.datum 𝐟 𝐜)
          (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X)))
        _ _ _ _ 1 1 _ _ (routeCarry X) _ _ (𝐜𝐟 x) hlen Ht hcoreIsl
      have hcores := hcE.trans hr
      simp only [Program.comp_run, SymPlGH.Record.Direct.CoreProg.flatMapWithProgram_run, pairEnvProgram_run] at hdd ⊢
      exact coreTopDescsProgram_flatMap_tok_lt _ ctokenBits
        (pairOnProgram (InputBits D) _ (EvenProg.elToks LT.env.Tb LT.env.LB LT.env.Gl (𝐂₀.datum 𝐟 𝐜)
          (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X)))) _ _
        (pairAtProgram (InputBits D) _ (EvenProg.envOffProgram LT.env.Tb LT.env.LB LT.env.Gl (𝐂₀.datum 𝐟 𝐜)
          (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X))))
        _ _ _ (pairAtProgram (InputBits D) _ (EvenProg.routeKindP LT.env.Tb LT.env.LB LT.env.Gl
          (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X)) code₀'
          (routeLocLP (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
          (routeStripLP (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) LT.leafFlagP))
        _ _ (routeCarry X) _ _ (x, envX) (𝐜𝐟 x) 1 1 _ hcores
        (by rw [pairOnProgram_run]; exact hlen)
        (fun cl U q v h _ => SegTokens.env_at (bits := InputBits D) (x := x)
          (h := (routeSegTokens hE0.symm _ _ (EvenProg.leafTestTokProgram_tokens code₀'
            (routeLocLP (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
            (routeStripLP (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) LT.leafFlagP
            (routeCoreSharedE X d Cp finite LT code₀' O).hlocL 𝐡𝐬𝐋
            (routeCoreSharedE X d Cp finite LT code₀' O).hleafL)
            (routeCarry X) (EvenProg.SubAt.compR h))) ..) dd (by kernel_exact hdd))
    (hkeyRootK := fun x => ⟨
      (routeFamMerged X 𝐏𝐅 (routeReaders_pos X (routeML X)) (fun _ => 𝐓𝐏) (routeEnvSs X d Cp finite)
        (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) x).1,
      𝐏𝐟 x, entryVals (textLabelCode (routeTDatum X)) 𝐓𝐋 𝐗𝐑 𝔞 (routeRailP X) (InputBits D)
        (routeEnvExprP X d Cp finite) (routeEnvPcP X d Cp finite) (routeEnvPhiP X d Cp finite)
        (routeEnvSharedP X d Cp finite) (routeEnvOrigTP X d Cp finite) (x, []),
      slotLiftsC 𝐓𝐋 𝐗𝐑 (eraseDecorated (𝐏𝐟 x))
        (turnCoords 𝐗𝐑 (letterCupOf (R := 𝐂₀.datum 𝐟 𝐜) 𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)))
          (eraseDecorated (𝐏𝐟 x))) (EvenProg.outPC 𝐓𝐋 𝐗𝐑 (eraseDecorated (𝐏𝐟 x))) 1 (𝐜𝐟 x),
      𝐗𝐑.letterOf, routeTD_readerCount_lifted X (routeTyping X) 𝐟 𝐜 (routePerm X),
      fun ρ => WordNodesFit.mono (fun _ J off h l a b hJ hs ht => by
        erw [Program.comp_run, lengthFramedList_run, routeTextPP_run X d Cp finite LT.env x]
        exact h l a b hJ hs ht) ρ _ 0 (routeKeyRoot_fitR X d Cp finite x ρ),
      fun off hoff => by
        have hE0 := routeWalkEnvProgram_run LT.env.Tb LT.env.LB LT.env.Gl (𝐂₀.datum 𝐟 𝐜)
          (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X))
          (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀)
          (copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X)))
          (InputBits D) (routeEnvIn X d Cp finite LT.env) 𝐗 (routeNTPrograms X).readLetter
          (readLetter_run_route X (routeNTPrograms X)) (textLabelCode (routeTDatum X)) code₀' x (𝐜𝐟 x) (𝐏𝐟 x) _
          (Prod.ext (routeEnvIn_fst X d Cp finite LT.env x []) rfl)
        have hE := (pairEnvProgram_run (InputBits D) _ (routeWalkEnvP LT.env.Tb LT.env.LB LT.env.Gl (𝐂₀.datum 𝐟 𝐜)
          (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X))
          (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀)
          (copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X)))
          (InputBits D) (routeEnvIn X d Cp finite LT.env) 𝐗 (routeNTPrograms X).readLetter
          (readLetter_run_route X (routeNTPrograms X)) (textLabelCode (routeTDatum X)) code₀') x)
          |>.trans (congrArg (Prod.mk x) hE0)
        erw [hE, EvenProg.envLP_run]
        kernel_exact routeKeyRoot_hotR X d Cp finite LT code₀' O x off hoff,
      fun off hoff => by
        apply Eq.trans (congrArg (fun b => EvenProg.otAt b.2.2.1 off) (baseAtCtx x).symm)
        kernel_exact routeKeyRoot_hotR X d Cp finite LT code₀' O x off hoff, rfl⟩)
    (hjbₘ_K := fun x t' h => by
      have hE0 := routeWalkEnvProgram_run LT.env.Tb LT.env.LB LT.env.Gl (𝐂₀.datum 𝐟 𝐜)
        (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X))
        (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀)
        (copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X)))
        (InputBits D) (routeEnvIn X d Cp finite LT.env) 𝐗 (routeNTPrograms X).readLetter
        (readLetter_run_route X (routeNTPrograms X)) (textLabelCode (routeTDatum X)) code₀' x (𝐜𝐟 x) (𝐏𝐟 x) _
        (Prod.ext (routeEnvIn_fst X d Cp finite LT.env x []) (baseAtCtx x))
      have hE := (pairEnvProgram_run (InputBits D) _ (routeWalkEnvP LT.env.Tb LT.env.LB LT.env.Gl (𝐂₀.datum 𝐟 𝐜)
        (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X))
        (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀)
        (copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X)))
        (InputBits D) (routeEnvIn X d Cp finite LT.env) 𝐗 (routeNTPrograms X).readLetter
        (readLetter_run_route X (routeNTPrograms X)) (textLabelCode (routeTDatum X)) code₀') x)
        |>.trans (congrArg (Prod.mk x) hE0)
      apply Eq.trans (congrArg (fun e =>
        (routeFIStripJbProgram LT.env.Tb LT.env.LB LT.env.Gl (𝐂₀.datum 𝐟 𝐜)
          (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X)) (InputBits D)
          ((lengthFramedList decoNodeBits).comp (routeTextPP X d Cp finite LT.env))).run (e,t')) hE)
      kernel_exact routeFIStripJbP_envLP_mapSig
        (Tb := LT.env.Tb) (LB := LT.env.LB) (LB' := EvenProg.scalarLedgerOps Γ k)
        (Gl := LT.env.Gl) (R₀ := 𝐂₀.datum 𝐟 𝐜) (H := Equiv.Perm (ClassVariant D DL DR C))
        (T := routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (T' := routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀)
        (X := 𝐗) (X' := CompressedExpansion.mapSig (𝐂₀.datum 𝐟 𝐜).embedIdx
          (𝐂₀.datum 𝐟 𝐜).input_embedIdx (𝐂₀.datum 𝐟 𝐜).output_embedIdx 𝐗)
        (letterP := (routeNTPrograms X).readLetter) (letterP' := (routeNTPrograms X).readLetter)
        (letter_run := readLetter_run_route X (routeNTPrograms X))
        (letter_run' := readLetter_run_route X (routeNTPrograms X))
        (code := textLabelCode (routeTDatum X)) (code' := textLabelCode (routeTDatum X))
        (act := 𝔞) (act' := 𝔞) (code₀ := code₀') (code₀' := code₀')
        (eI := InputBits D) (lenP := (lengthFramedList decoNodeBits).comp (routeTextPP X d Cp finite LT.env))
        (𝐂₀.datum 𝐟 𝐜).embedIdx x (𝐜𝐟 x) (𝐏𝐟 x) (𝐏𝐟 x) [] []
        (routeCoreCtxAt X d Cp finite LT code₀' O x).b₀ t'
        (Nat.lt_of_lt_of_eq h ((Program.comp_run (lengthFramedList decoNodeBits)
          (routeTextPP X d Cp finite LT.env) x).trans
            (lengthFramedList_run decoNodeBits ((routeTextPP X d Cp finite LT.env).run x))).symm))
    (hlen_K := fun x Ko l s t hcl i hi hKi => by
      have hE0 := routeWalkEnvProgram_run LT.env.Tb LT.env.LB LT.env.Gl (𝐂₀.datum 𝐟 𝐜)
        (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X))
        (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀)
        (copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X)))
        (InputBits D) (routeEnvIn X d Cp finite LT.env) 𝐗 (routeNTPrograms X).readLetter
        (readLetter_run_route X (routeNTPrograms X)) (textLabelCode (routeTDatum X)) code₀' x (𝐜𝐟 x) (𝐏𝐟 x) _
        (Prod.ext (routeEnvIn_fst X d Cp finite LT.env x []) rfl)
      have hE := (pairEnvProgram_run (InputBits D) _ (routeWalkEnvP LT.env.Tb LT.env.LB LT.env.Gl (𝐂₀.datum 𝐟 𝐜)
        (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X))
        (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀)
        (copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X)))
        (InputBits D) (routeEnvIn X d Cp finite LT.env) 𝐗 (routeNTPrograms X).readLetter
        (readLetter_run_route X (routeNTPrograms X)) (textLabelCode (routeTDatum X)) code₀') x)
        |>.trans (congrArg (Prod.mk x) hE0)
      let envX := (routeWalkEnvP LT.env.Tb LT.env.LB LT.env.Gl (𝐂₀.datum 𝐟 𝐜)
        (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X))
        (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝔞 (InputBits D) (routeEnvIn X d Cp finite LT.env) 𝐗
        (routeNTPrograms X).readLetter (readLetter_run_route X (routeNTPrograms X))
        (textLabelCode (routeTDatum X)) code₀').run x
      have hlen := routeTok_len hE0.symm
      have Ht := routeSegTokens hE0.symm (routeIslandTokP X code₀') _
        (routeIslandTokP_tokens X code₀') (routeCarry X) EvenProg.SubAt.refl
      have hcoreIsl : ∀ f g q' v', EvenProg.SubAt (𝐜𝐟 x) 0 0 (.comp f g) q' v' →
          (EvenProg.islELP LT.env.Tb LT.env.LB LT.env.Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))
            (textLabelCount (routeTDatum X)) (routeIslandTokP X code₀')).run
            (envX, EvenProg.rootAt q' (.comp f g)) =
            isIslandC (coreCloseL (routeCoreOf (routeTable X (routeTyping X))
              (routeTable X (routeTyping X)).islandLabel)) (.comp f g) := by
        intro f g q' v' hs
        unfold envX
        rw [hE0, EvenProg.islELP_run]
        erw [EvenProg.envLP_run]
        dsimp only
        erw [EvenProg.sliceAt_root code₀' (eraseDecorated (𝐏𝐟 x)) [] (𝐜𝐟 x) hs, routeIslandTokP_tokens]
      have hmem := EvenProg.rowVisit_mem_visitedCores Ko.hv Ko.hn Ko.hI 1
      have hcE : coresAt.run (x, envX) = (fiCoresProgram LT.env.Tb LT.env.LB LT.env.Gl (𝐂₀.datum 𝐟 𝐜)
          (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X)) (routeIslandTokP X code₀')
          (routeCarry X) 1 1).run envX := by
        simp only [coresAt, routeFICoresProgram, Program.comp_run, projectSecond_run]
      have hi0 : i < (coresAt.run (x, envX)).length := by kernel_exact hi
      have hi' := Nat.lt_of_lt_of_eq hi0 (congrArg List.length hcE)
      have he' := (List.getElem_of_eq hcE hi0).symm
      have he'' : (coresAt.run (x, envX))[i] = (EvenProg.rootAt Ko.tq (.comp Ko.cl Ko.U),
          Ko.tq + Ko.cl.tokens.length, Ko.U.tokens.length, Ko.vR.ρ) := by
        kernel_exact hKi.trans (congrArg (fun cl : CExpr (𝐂₀.datum 𝐟 𝐜).signature =>
          (EvenProg.rootAt Ko.tq (.comp cl Ko.U), Ko.tq + cl.tokens.length, Ko.U.tokens.length, Ko.vR.ρ)) hcl.symm)
      have hvCore := visitedCores_getElem_of_coreDataP _ _ _ _ _
        (EvenProg.envOffProgram LT.env.Tb LT.env.LB LT.env.Gl (𝐂₀.datum 𝐟 𝐜)
          (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X)))
        _ _ _ _ 1 1 _ _ (routeCarry X) _ _ (𝐜𝐟 x) hlen Ht hcoreIsl hi' hmem (he'.trans he'')
      have hiL := hvCore.choose
      have hKy := hvCore.choose_spec
      have hlim := (core_place_at% routeFI_corePlaceProg_le (fifthAt x))
        (e := walkAt.run x) (hee := rfl) (hpre := rfl) (i := i) (hi := hiL) ..
      exact walkRels_place_le _ _ _ _ _ _ _ _ _ _ _ _ _ hiL hKy
        (congrArg base5At.run (pairEnvProgram_run (InputBits D) _ walkAt x)) hlim _)
    (trCP := trAt)
    (hblk_K := fun x Ko l s t hcl i hi hKi σ => by
      have hE0 := routeWalkEnvProgram_run LT.env.Tb LT.env.LB LT.env.Gl (𝐂₀.datum 𝐟 𝐜)
        (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X))
        (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀)
        (copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X)))
        (InputBits D) (routeEnvIn X d Cp finite LT.env) 𝐗 (routeNTPrograms X).readLetter
        (readLetter_run_route X (routeNTPrograms X)) (textLabelCode (routeTDatum X)) code₀' x (𝐜𝐟 x) (𝐏𝐟 x) _
        (Prod.ext (routeEnvIn_fst X d Cp finite LT.env x []) rfl)
      have hE := (pairEnvProgram_run (InputBits D) _ (routeWalkEnvP LT.env.Tb LT.env.LB LT.env.Gl (𝐂₀.datum 𝐟 𝐜)
        (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X))
        (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀)
        (copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X)))
        (InputBits D) (routeEnvIn X d Cp finite LT.env) 𝐗 (routeNTPrograms X).readLetter
        (readLetter_run_route X (routeNTPrograms X)) (textLabelCode (routeTDatum X)) code₀') x)
        |>.trans (congrArg (Prod.mk x) hE0)
      let envX := (routeWalkEnvP LT.env.Tb LT.env.LB LT.env.Gl (𝐂₀.datum 𝐟 𝐜)
        (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X))
        (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝔞 (InputBits D) (routeEnvIn X d Cp finite LT.env) 𝐗
        (routeNTPrograms X).readLetter (readLetter_run_route X (routeNTPrograms X))
        (textLabelCode (routeTDatum X)) code₀').run x
      have hlen := routeTok_len hE0.symm
      have Ht := routeSegTokens hE0.symm (routeIslandTokP X code₀') _
        (routeIslandTokP_tokens X code₀') (routeCarry X) EvenProg.SubAt.refl
      have hcoreIsl : ∀ f g q' v', EvenProg.SubAt (𝐜𝐟 x) 0 0 (.comp f g) q' v' →
          (EvenProg.islELP LT.env.Tb LT.env.LB LT.env.Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))
            (textLabelCount (routeTDatum X)) (routeIslandTokP X code₀')).run
            (envX, EvenProg.rootAt q' (.comp f g)) =
            isIslandC (coreCloseL (routeCoreOf (routeTable X (routeTyping X))
              (routeTable X (routeTyping X)).islandLabel)) (.comp f g) := by
        intro f g q' v' hs
        unfold envX
        rw [hE0, EvenProg.islELP_run]
        erw [EvenProg.envLP_run]
        dsimp only
        erw [EvenProg.sliceAt_root code₀' (eraseDecorated (𝐏𝐟 x)) [] (𝐜𝐟 x) hs, routeIslandTokP_tokens]
      have hmem := EvenProg.rowVisit_mem_visitedCores Ko.hv Ko.hn Ko.hI 1
      have hcE : coresAt.run (x, envX) = (fiCoresProgram LT.env.Tb LT.env.LB LT.env.Gl (𝐂₀.datum 𝐟 𝐜)
          (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X)) (routeIslandTokP X code₀')
          (routeCarry X) 1 1).run envX := by
        simp only [coresAt, routeFICoresProgram, Program.comp_run, projectSecond_run]
      have hi0 : i < (coresAt.run (x, envX)).length := by kernel_exact hi
      have hi' := Nat.lt_of_lt_of_eq hi0 (congrArg List.length hcE)
      have he' := (List.getElem_of_eq hcE hi0).symm
      have he'' : (coresAt.run (x, envX))[i] = (EvenProg.rootAt Ko.tq (.comp Ko.cl Ko.U),
          Ko.tq + Ko.cl.tokens.length, Ko.U.tokens.length, Ko.vR.ρ) := by
        kernel_exact hKi.trans (congrArg (fun cl : CExpr (𝐂₀.datum 𝐟 𝐜).signature =>
          (EvenProg.rootAt Ko.tq (.comp cl Ko.U), Ko.tq + cl.tokens.length, Ko.U.tokens.length, Ko.vR.ρ)) hcl.symm)
      have hvCore := visitedCores_getElem_of_coreDataP _ _ _ _ _
        (EvenProg.envOffProgram LT.env.Tb LT.env.LB LT.env.Gl (𝐂₀.datum 𝐟 𝐜)
          (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X)))
        _ _ _ _ 1 1 _ _ (routeCarry X) _ _ (𝐜𝐟 x) hlen Ht hcoreIsl hi' hmem (he'.trans he'')
      have hiL := hvCore.choose
      have hKy := hvCore.choose_spec
      let vb := Ko.hv.subAt.choose
      have hn := Ko.hn.trans (congrArg (fun f => CExpr.comp f Ko.U) hcl)
      have hs := (congrArg (fun u => EvenProg.SubAt (𝐜𝐟 x) 0 0 u Ko.tq vb) hn).mp Ko.hv.subAt.choose_spec
      have hcK := closed_of_table_at Ko.hcoreK hcl
      have KF := (keysAt x).2.1 l s t Ko.U _ _ hs
        (by simp only [coreKind, hcK, Bool.true_or, ite_true])
      have h0 := routeWalkEnvProgram_run LT.env.Tb LT.env.LB LT.env.Gl (𝐂₀.datum 𝐟 𝐜)
        (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X))
        (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝔞 (InputBits D) (routeEnvIn X d Cp finite LT.env) 𝐗
        (routeNTPrograms X).readLetter (readLetter_run_route X (routeNTPrograms X))
        (textLabelCode (routeTDatum X)) code₀' x (𝐜𝐟 x) (𝐏𝐟 x) _
        (Prod.ext (routeEnvIn_fst X d Cp finite LT.env x []) (baseAtCtx x))
      have heK := (h0.trans (envAtKept x)).symm
      finish_block (trcp_at% trAt (𝐃ᵢ.routeWP (routeRail X) (𝐏𝐟 x)) p5At) (he := heK.trans heK.symm)
        (eP := pairEnvProgram (InputBits D) _ walkAt)
        (ρ₀ := 1) (σ₀ := 1) (β₀P := base5At) (σ := σ) (off := Ko.vR.off) (off' := Ko.vR.off)
        (ρ' := Ko.vR.ρ)
        (BaseP := secondFibreBaseProgram wordSeg) (rdsProgram := kseg.segment.rdsProgram) (readP := kseg.readP)
        (x₀ := x) (hisl := routeIslandTokP_tokens X code₀')
        (hleaf := EvenProg.leafTestTokProgram_tokens code₀'
            (routeLocLP (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
            (routeStripLP (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) LT.leafFlagP
            (routeCoreSharedE X d Cp finite LT code₀' O).hlocL 𝐡𝐬𝐋
          (routeCoreSharedE X d Cp finite LT code₀' O).hleafL)
        (hs := hs) (hag := KF.1)
        (hKLE := KF.2) (hKLEK := (keysAt x).2.2.1) (hwp := (keysAt x).2.2.2)
        (hin := inPC_congr (T := 𝐓𝐋) (X := 𝐗) (X' := 𝐗𝐑) (ws := eraseDecorated (𝐏𝐟 x)) rfl)
        (hout := outPC_congr (T := 𝐓𝐋) (X := 𝐗) (X' := 𝐗𝐑) (ws := eraseDecorated (𝐏𝐟 x)) rfl) (i := i) (hi := hiL)
            (hvi := hKy)
        (node := Ko.vR.node) (tq := Ko.tq) (cl := Ko.cl) (ρ := Ko.vR.ρ)
        (hy := congrArg (fun u => (EvenProg.rootAt Ko.tq u, Ko.U, Ko.tq + Ko.cl.tokens.length, Ko.vR.ρ)) Ko.hn.symm)
        (hnode := Ko.hn) (hcl := hcl) (hq := rfl) (x := x) (hE := (pairEnvProgram_run (InputBits D) _ walkAt x).trans
            (congrArg (Prod.mk x) heK.symm))
        (hρ := rfl) (hc₁ := rfl))
    (s₀_K := fun _ _ _ _ _ _ => ⟨(routeDatumAt X (routeTyping X)).lo ((routeTable X (routeTyping X)).L.host, false),
      ⟨0, routeReaders_pos X (routeML X) _⟩⟩)

end Route

end SymPlGH.Record.Direct
