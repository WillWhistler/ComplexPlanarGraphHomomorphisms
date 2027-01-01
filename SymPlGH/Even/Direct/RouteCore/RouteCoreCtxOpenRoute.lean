module

public import SymPlGH.Even.Direct.Route.RouteKeptExpands
public import SymPlGH.Even.Direct.Route.RouteLeafLabels
public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessOpenInRoute
public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessOpenInShared
public import SymPlGH.Even.Direct.RouteCore.RouteCoreBaseTurns
public import SymPlGH.Even.Direct.RouteCore.RouteCoreCtxOpenStrip
public import SymPlGH.Even.Direct.RouteCore.RouteCoreCtxOpenOr
public import SymPlGH.Even.Direct.RouteCore.RouteCoreCtxOpenTab
public import SymPlGH.Even.Direct.RouteCore.RouteCoreCtxOpenCap
public import SymPlGH.Even.Direct.RouteCore.RouteCoreCtxOpenDom
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryNamed
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryLeafNodes
public import SymPlGH.Even.Direct.RouteCore.RouteCoreKcX
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryCoreCK
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryCoreInput
public import SymPlGH.Even.Direct.RouteCore.RouteCoreOutLength
public import SymPlGH.Util.ConstApp
public import SymPlGH.Util.RouteTactics

/-!
# The open facts and the facts of a context at an entry of the route

Lemmas 14.36 and 14.37.

At an entry ledger `LT` of the route and an input `x`, on the image of the domain of the text of the walk under its
codes (`RouteDzImage`), the open facts of the context (`routeCoreOpenAt`): the stored values of the strip program
are the decorated strip handles (`routeStripVP_routeC`) at the base of the environment of the entry at the tuple,
which holds the typed program (`routeEntry_envBase`), its windows (`routeCoreBase_winsR`) and the oracle of the entry
at the kept table (`routeCoreBase_turnsR`); the cap of the environment bounds the cut of the typed program
(`cutCap_le_envL_of_eq`); the runs of the entries of the table (`routeTable_htabT`); the oracle of the base is the
typed oracle of the walk below the word nodes (`routeEnvParts_hOr`); the codes of the domain lie in the image
(`routeDzImage_mem`). With the other facts of the context (`routeCoreRestRoute`) these give the facts of the context
at the labels of the readings at the word offsets (`routeCoreCtxAt`, `routeCoreCtxRoute`), and the facts of its
visited cores (`routeCoreKcAt`, `RouteCoreAtXCtx.coreOf`).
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

section Walk

variable {L : ExactFieldPresentation} {RT R₀ : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (un : Fin RT.letters → Fin R₀.letters) (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  (PT : DecoProgram) (DT : DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a)
  (hS : T.ActsOnSorts readers hreaders act)
  (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den PT DT (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den PT DT (.ref a m b))).map un) (refLift T un PT DT a b))
  (lo : Letter → Fin R₀.letters) (P : DecoProgram)
  (hrtD : ∀ (l : H) (σ : DecoSel RT RT.Perms), EvenProg.NoDupRef σ →
    untypeSel readers un hun (DecoSel.den PT DT (retypeRef T readers hreaders un hun act PT DT lo P l σ)) =
      untypeSel readers un hun (DecoSel.den PT DT σ))

local notation "AR" => (liftSelRelift T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD)

variable {S : CouponSignature R₀.letters} {d : ℕ} (X : CompressedExpansion S) (ws : WordProgram)
  (code : RT.Perms ↪ Fin d)
  (inProgram outP : CExpr S → H) (carries : Fin S.coupons → Bool) (isIslandC : CExpr S → Bool)

theorem walk_leaf_out (HoutL : CExpr S → List (Fin d) → ℕ → H → (AR).Sel → (AR).Sel)
    (Qt Qo : CExpr S → List (Fin d) → ℕ → H → Prop)
    (W : TDWalkLaws T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws inProgram outP HoutL Qt Qo)
    (s : CExpr S) (hs : IsLeafC s) (y : List (Fin d)) (off : ℕ) (ρ : H) (τ : (AR).Sel)
    (hJ : TDWalkC' T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP Qo s y off ρ τ)
    (E : Σ u v, OExpr S u v) (ps : List ℕ) (hE : CExpr.expandVars X ws s = some (E, ps)) :
    ((AR).den (HoutL s y off ρ τ)).map Sigma.fst = E.2.1 :=
  W.leafLet s hs hE y off ρ τ (NodesFit.here _ s y off ρ hJ.1) (hJ.2 hE)

end Walk

open Lean Meta Elab Tactic in
local elab "walk_leaf_at " laws:term:max xs:(ppSpace colGt ident)* : tactic => withMainContext do
  let g ← getMainGoal
  let u ← instantiateMVars (← Term.elabTermAndSynthesize laws none)
  let ut := (← inferType u).consumeMData
  unless ut.isAppOf ``TDEntryTupleData do throwError "bad type {ut.getAppFn.constName?}"
  let w := mkApp (mkAppN (Lean.mkConst ``TDEntryTupleData.TL ut.getAppFn.constLevels!) ut.getAppArgs) u
  let t := (← inferType w).consumeMData
  unless t.isAppOf ``TDWalkLaws do throwError "expected TDWalkLaws"
  let vs ← xs.mapM fun x => Term.elabTerm x none
  let f := Lean.mkConst ``walk_leaf_out t.getAppFn.constLevels!
  let v := mkAppN (mkApp (mkAppN f t.getAppArgs) w) vs
  g.assign v
  replaceMainGoal []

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


local notation "Recipe" => SymPlGH.Record.Direct.Expr
local notation "𝐂" => (routeTD X (routeTyping X))
local notation "𝐂₀" => (routeDatumAt X (routeTyping X))
local notation "𝐟" => (rangeSection (routeLetters X).K)
local notation "𝐜" => (starRingEnd (routeLetters X).K.K)
local notation "𝐗" => (routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table
local notation "𝐞" => (routeDatumAt X (routeTyping X)).routeCC (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeTable X (routeTyping X)) (routeRail X) (routeTableSide X).table
  (routeTableSide X).NT (routeCutsOf X)
local notation "𝔞" => (copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X)))
local notation "𝔱𝔰" => (copySigma (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X)))
local notation "𝔥𝔄" => (routeTwist_laws X (routeTyping X))
local notation "𝔥𝔗" => (routeTD_twistsLetters X (routeTyping X) (routePerm X) (fun _ => rfl)
  (tablePerm_dual D DL DR C X.fixed X.finite) (routeTD_laws X (routeTyping X)))
local notation "𝔪" => (tablePerm_dual D DL DR C X.fixed X.finite)
local notation "𝔥𝔄₁" => (routeTwist_laws X (routeTyping X)).one
local notation "𝔣₀" => (routeDatum_rangeSection X (routeTyping X))
local notation "𝔣₁" => (routeTD_rangeSection X (routeTyping X))
local notation "LO" => (routeTableSide X).NT.listOne
local notation "TS" => (letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
local notation "CR" ξ:max => (cutReadsOf (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
  (routeDeco X (p ξ)) hpos (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
  (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
  (respellState (p ξ)) (TP ξ) (ss ξ) (rd ξ))
local notation "𝐏𝐟" => (routeFamPf X p hpos TP ss rd S)
local notation "𝐜𝐟" => (routeFamCf X p hpos S)
local notation "𝐦𝐤𝐟" => (routeFamMk X p)
local notation "𝐓𝐦𝐟" => (routeFamTm X p hpos TP ss rd S)
local notation "𝐖𝐬𝐟" => (routeFamWs X p hpos TP ss rd)
local notation "𝐖𝐨𝐟" => (routeFamWo X p hpos TP ss rd S)
local notation "𝐰𝐩𝐟" => (routeFamWp X p hpos TP ss rd S)
local notation "𝐃₀𝐟" => (routeFamD₀ X p hpos)
local notation "𝐫𝐎𝐟𝐟" => fun ξ => routeFamRefOff X (p ξ) (CR ξ) (S ξ)
local notation "PCW[" p ", " S "]" =>
  compactDecoW (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts
local notation "PHI[" p ", " S "]" =>
  phiTableW (fun _ => routeRecipeDatum X p) (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts
local notation "𝐭𝐥" => (routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X))
local notation "𝐥𝐨𝐓" => (routeTD X (routeTyping X)).lo
local notation "𝐮𝐧" => (routeUntyped X (routeTyping X))
local notation "𝐡𝐮𝐧" => fun b => (routeUntyped_readerCount X (routeTyping X) 𝐟 𝐜 b).symm
local notation "𝐡𝐮𝐧𝐥𝐨" => (routeUntyped_lo X (routeTyping X) 𝐟 𝐜 (routePerm X))
local notation "𝐡𝐜𝐔" => (routeUntyped_readerCount X (routeTyping X) 𝐟 𝐜)
local notation "𝐡𝐫₀" => (routeTD_readerCount_lifted X (routeTyping X) 𝐟 𝐜 (routePerm X))
local notation "𝐡𝐥𝐨" => (routeWord_hlo X)
local notation "𝐡𝐝𝐮" => (routeWord_hdual X)
local notation "𝐡𝐦𝐚" => (routeWord_hmate X)
local notation "𝐬𝐭𝐚" ξ:max => (routeStart (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (𝐏𝐟 ξ)) (𝐜𝐟 ξ)
  (𝐦𝐤𝐟 ξ) (labelDefault 𝐗 (𝐏𝐟 ξ)))
local notation "𝐲₀" => ([] : List (Fin (textLabelCount (routeTDatum X))))
local notation "𝐐𝐰" => fun ξ => StripPairW (eraseDecorated (𝐏𝐟 ξ)) (routeStripL X)
local notation "𝐡𝐫𝐮𝐧" => fun ξ => buildTurns_letterNodes _ _ _ _ _ _ hpos _ _ _ _ _ _ _ (baseFacts_route X (hst ξ).hT
  (hst ξ).hprobes (hst ξ).typed (hst ξ).hlabels (hst ξ).hLC) (cutGraphCorrect_route X (hst ξ).hT (hst ξ).hprobes (hst
    ξ).typed (hst ξ).hlabels (hst ξ).hLC hpos) (partnersClosed_route X (hst ξ).hT (hst ξ).hprobes (hst ξ).typed (hst
      ξ).hlabels (hst ξ).hLC) (startsFacts_route X (hst ξ).hT (hst ξ).hprobes (hst ξ).typed (hst ξ).hlabels (hst
        ξ).hLC).ports (startsFacts_route X (hst ξ).hT (hst ξ).hprobes (hst ξ).typed (hst ξ).hlabels (hst ξ).hLC).rails
          (startsFacts_route X (hst ξ).hT (hst ξ).hprobes (hst ξ).typed (hst ξ).hlabels (hst ξ).hLC).off (fun _ _ _ hr
            _ ha => (recipeWords_route X (hst ξ).hT (hst ξ).hprobes (hst ξ).typed (hst ξ).hlabels (hst ξ).hLC hr ha).1)
              (TP ξ) (hst ξ).hss (hst ξ).hrd
local notation "𝐡𝐨𝐫𝐢𝐠" => fun ξ off w b s e y h => (routeOrigins_live X (p ξ) hpos _ off w b s e y h).elim (fun ⟨_, _,
  e', _, hw⟩ => Or.inl ⟨e'.1, hw⟩) (fun ⟨_, _, _, t, _, hw⟩ => Or.inr ⟨t, hw⟩)
local notation "𝐡𝐥𝐢𝐯𝐞" => fun ξ => routeLiveData_split X (hT := (hst ξ).hT) (hprobes := (hst ξ).hprobes) (typed := (hst
  ξ).typed) (hlabels := (hst ξ).hlabels) (hLC := (hst ξ).hLC) (hpos := hpos) (Tl := routeTL X) (tl := 𝐭𝐥) (hreaders₀ :=
    𝐡𝐫₀) (hdual := 𝐡𝐝𝐮) (wp := turnCoords (routeEx X) (routeLetterCup X) (routeDecoWords X (p ξ))) (S := (CR ξ).build)
      (Pc := PCW[p ξ, S ξ]) (tab := PHI[p ξ, S ξ]) (origs := routeOriginTable X (p ξ) hpos) (sm := fun _ => false) (hS
        := routeBuild_shared X (hT := (hst ξ).hT) (hprobes := (hst ξ).hprobes) (typed := (hst ξ).typed) (hlabels :=
          (hst ξ).hlabels) (hLC := (hst ξ).hLC) (hs := (hst ξ).hshp) (hpos := hpos) (TP := TP ξ) (hss := (hst ξ).hss)
            (hrd := (hst ξ).hrd) (sm := fun _ => false)) (hkey := routeKeyLabels X (hT := (hst ξ).hT) (hprobes := (hst
              ξ).hprobes) (typed := (hst ξ).typed) (hlabels := (hst ξ).hlabels) (hLC := (hst ξ).hLC) (hpos := hpos) (TP
                := TP ξ) (hss := (hst ξ).hss) (hrd := (hst ξ).hrd) (hbuild := rfl) (hS := routeBuild_shared X (hT :=
                  (hst ξ).hT) (hprobes := (hst ξ).hprobes) (typed := (hst ξ).typed) (hlabels := (hst ξ).hlabels) (hLC
                    := (hst ξ).hLC) (hs := (hst ξ).hshp) (hpos := hpos) (TP := TP ξ) (hss := (hst ξ).hss) (hrd := (hst
                      ξ).hrd) (sm := fun _ => false))) (hmoved := routeOrigins_movedW X (hT := (hst ξ).hT) (hprobes :=
                        (hst ξ).hprobes) (typed := (hst ξ).typed) (hlabels := (hst ξ).hlabels) (hLC := (hst ξ).hLC)
                          (hSk := (hst ξ).hS) (hpos := hpos) (ks := _)) (hlivep := routeOrigins_live X (p ξ) hpos _)
                            (kinds := _)
local notation "𝐡𝐫𝐞𝐜𝐢𝐩𝐞" => fun ξ => routeRecipeLetters_started X (hT := (hst ξ).hT) (hprobes := (hst ξ).hprobes)
  (typed := (hst ξ).typed) (hlabels := (hst ξ).hlabels) (hLC := (hst ξ).hLC) (hshapes := hshapes ξ) (hstarts :=
    routeOwnerStarts_route X (hT := (hst ξ).hT) (hprobes := (hst ξ).hprobes) (typed := (hst ξ).typed) (hlabels := (hst
      ξ).hlabels) (hLC := (hst ξ).hLC) (hshapes := hshapes ξ) (letterCup := routeLetterCup X) (hcapR := hcapR ξ) (hTin
        := hTin ξ)) (hanc := hanc) (hfree := hfree)
local notation "𝐡𝐞𝐱𝐭" => fun ξ => routeFam_hext X (p := p ξ) (cr := CR ξ) (S := S ξ) (origs := routeOriginTable X (p ξ)
  hpos)
local notation "𝐡𝐝𝐞𝐜" => fun ξ => routeFam_hdec X (p := p ξ) (cr := CR ξ) (S := S ξ)
local notation "𝐡𝐛𝐚𝐬𝐞" => fun ξ => routeFam_hbase X (p := p ξ) (cr := CR ξ) (S := S ξ) (origs := routeOriginTable X (p
  ξ) hpos)
local notation "𝐡𝐳𝐞𝐫𝐨" => fun ξ => routeFam_hzero X (p := p ξ) (hpos := hpos)
local notation "𝐡𝐟𝐢𝐭" => fun ξ => routeFam_hkind X (hT := (hst ξ).hT) (hprobes := (hst ξ).hprobes) (typed := (hst
  ξ).typed) (hlabels := (hst ξ).hlabels) (hLC := (hst ξ).hLC) (hcaps := (hst ξ).hcaps) (hcups := (hst ξ).hcups) (hpos
    := hpos) (hS := (hst ξ).hS) (TP := TP ξ) (hss := (hst ξ).hss) (hrd := (hst ξ).hrd) (tl := 𝐭𝐥) (loT := 𝐥𝐨𝐓)
      (hreaders₀ := 𝐡𝐫₀) (hdual := 𝐡𝐝𝐮) (hlo := 𝐡𝐥𝐨) (hE := hEf ξ)
local notation "𝐡𝐮𝐧𝐦" => fun ξ => routeFam_hunm X (p := p ξ) (cr := CR ξ) (S := S ξ) (hpos := hpos) (origs :=
  routeOriginTable X (p ξ) hpos) (hT := (hst ξ).hT) (hprobes := (hst ξ).hprobes) (typed := (hst ξ).typed) (hlabels :=
    (hst ξ).hlabels) (hLC := (hst ξ).hLC) (hshp := (hst ξ).hshp) (hPcT := routeFam_hPcT X (p := p ξ) (cr := CR ξ) (S :=
      S ξ) (hpos := hpos) (origs := routeOriginTable X (p ξ) hpos) (hT := (hst ξ).hT) (hprobes := (hst ξ).hprobes)
        (typed := (hst ξ).typed) (hlabels := (hst ξ).hlabels) (hLC := (hst ξ).hLC) (hS := (hst ξ).hS) (hrun := 𝐡𝐫𝐮𝐧 ξ)
          (horig := 𝐡𝐨𝐫𝐢𝐠 ξ)) (Tl := routeTL X) (tl := 𝐭𝐥) (hreaders₀ := 𝐡𝐫₀) (hdual := 𝐡𝐝𝐮) (wp := 𝐰𝐩𝐟 ξ)
local notation "𝐡𝐬𝐭𝐚𝐫𝐭" => fun ξ Y hY => routeFam_hstart X (p := p ξ) (cr := CR ξ) (S := S ξ) (hpos := hpos) (origs :=
  routeOriginTable X (p ξ) hpos) (hT := (hst ξ).hT) (hprobes := (hst ξ).hprobes) (typed := (hst ξ).typed) (hlabels :=
    (hst ξ).hlabels) (hLC := (hst ξ).hLC) (hshp := (hst ξ).hshp) (letterCup := routeLetterCup X) (Tl := routeTL X) (tl
      := 𝐭𝐥) (hreaders₀ := 𝐡𝐫₀) (hdual := 𝐡𝐝𝐮) (hreaders := routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm
        X)) (hlo := 𝐡𝐥𝐨) (untyped := 𝐮𝐧) (hcount := 𝐡𝐜𝐔) (hPcT := routeFam_hPcT X (p := p ξ) (cr := CR ξ) (S := S ξ)
          (hpos := hpos) (origs := routeOriginTable X (p ξ) hpos) (hT := (hst ξ).hT) (hprobes := (hst ξ).hprobes)
            (typed := (hst ξ).typed) (hlabels := (hst ξ).hlabels) (hLC := (hst ξ).hLC) (hS := (hst ξ).hS) (hrun := 𝐡𝐫𝐮𝐧
              ξ) (horig := 𝐡𝐨𝐫𝐢𝐠 ξ)) (hc := hc ξ) (hEf := hEf ξ) (hlive := 𝐡𝐥𝐢𝐯𝐞 ξ) (hrecipe := 𝐡𝐫𝐞𝐜𝐢𝐩𝐞 ξ) (code :=
                textLabelCode (routeTDatum X)) (natural := _) (outP := _) (y := Y) (hy := hY)
local notation "𝐡𝐭𝐲𝐩𝐞𝐝" => fun ξ => routeFam_htyped X (p := p ξ) (cr := CR ξ) (S := S ξ) (hpos := hpos) (origs :=
  routeOriginTable X (p ξ) hpos) (Tl := routeTL X) (hτ := routeSlotTwistR X) (hmate := 𝐡𝐦𝐚) (letterCup :=
    routeLetterCup X) (st := 𝐬𝐭𝐚 ξ) (code := textLabelCode (routeTDatum X)) (y := 𝐲₀) (htm := htm ξ) (hsplit := hsplit
      ξ) (hlifts := hlifts ξ)
local notation "𝐡𝐬𝐝" => (routeWord_hsd X)
local notation "𝐡𝐐𝐰" => fun ξ Y _ => routeStrips_stripPairW_route X (hT := (hst ξ).hT) (hprobes := (hst ξ).hprobes)
  (typed := (hst ξ).typed) (hlabels := (hst ξ).hlabels) (hLC := (hst ξ).hLC) (hs := (hst ξ).hshp) (hcups := (hst
    ξ).hcups) (hpos := hpos) (hS := (hst ξ).hS) (TP := TP ξ) (hss := (hst ξ).hss) (hrd := (hst ξ).hrd) (tl := 𝐭𝐥)
      (hdual := 𝐡𝐝𝐮) (hD := routeFamD₀_dualStarts X p hpos ξ Y _ _ _ _) (val := _)
local notation "XE" => (datumExpansionAt (R := 𝐂₀.datum 𝐟 𝐜) 𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X)
  (routeTableSide X).table)
local notation "TT" => (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀)
local notation "PTX" => (typedDecoProgram (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀)
  (datumExpansionAt (R := 𝐂₀.datum 𝐟 𝐜) 𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) (routeTableSide
    X).table).letterOf 𝐭𝐥 (𝐏𝐟 ξ))
local notation "DTX" Y => (rwDT 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
  (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) (datumExpansionAt (R
    := 𝐂₀.datum 𝐟 𝐜)
  𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) (routeTableSide X).table) 𝐥𝐨𝐓 𝐮𝐧
  𝐡𝐜𝐔 (routeSlotTwistR X) (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐦𝐤𝐟 ξ) (𝐖𝐬𝐟 ξ) (𝐃₀𝐟 ξ) Y)
local notation "RDX" Y => (RouteDom (routeReaders X) (textLabelCode (routeTDatum X)) (fun k ρ => (𝐂.datum 𝐟
  𝐜).LiftNatural (routeTD_laws X (routeTyping X))
  (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).dim (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).σ ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X)
    𝐂₀).passage (routeTD_laws X (routeTyping X)))
  (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) ρ k) (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀)
    (datumExpansionAt (R := 𝐂₀.datum 𝐟 𝐜)
    𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) (routeTableSide X).table)
  (eraseDecorated (𝐏𝐟 ξ))) (𝐜𝐟 ξ) Y)
local notation "ORX" Y => (rwOr 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
  (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) (datumExpansionAt (R
    := 𝐂₀.datum 𝐟 𝐜)
  𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) (routeTableSide X).table)
  𝐡𝐫₀ (routeSlotTwistR X) (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐓𝐦𝐟 ξ) (𝐖𝐨𝐟 ξ) (𝐰𝐩𝐟 ξ) Y)
local notation "HCX" Y => (rw_hc 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
  (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) (datumExpansionAt (R
    := 𝐂₀.datum 𝐟 𝐜)
  𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) (routeTableSide X).table) 𝐭𝐥 𝐥𝐨𝐓
  𝐮𝐧 𝐡𝐮𝐧𝐥𝐨 𝐡𝐜𝐔 (routeSlotTwistR X) (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐦𝐤𝐟 ξ) (𝐖𝐬𝐟 ξ) (𝐃₀𝐟 ξ) 𝐡𝐥𝐨 𝐡𝐝𝐮 𝐡𝐦𝐚 Y)
local notation "HRX" Y => (rw_hr 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
  (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) (datumExpansionAt (R
    := 𝐂₀.datum 𝐟 𝐜)
  𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) (routeTableSide X).table) 𝐭𝐥 𝐥𝐨𝐓
  𝐮𝐧 𝐡𝐮𝐧 𝐡𝐮𝐧𝐥𝐨 𝐡𝐜𝐔 (routeSlotTwistR X) (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐦𝐤𝐟 ξ) (𝐖𝐬𝐟 ξ) (𝐃₀𝐟 ξ) 𝐡𝐥𝐨 𝐡𝐝𝐮 Y)
local notation "𝐈𝐁" ξ:max Y:max => (routeBaseIr X (𝐏𝐟 ξ) (𝐜𝐟 ξ) (routeFamInputMerged X (p ξ) hpos (CR ξ) (S ξ)) Y)
local notation "HOX" Y => (tdHoutLR (R₀ := 𝐂₀.datum 𝐟 𝐜) (routeTD_laws X (routeTyping X)) (routeLiftedU 𝐂 𝐟 𝐜 (routePerm
  X) 𝐂₀) (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) 𝐮𝐧 𝐡𝐮𝐧
  𝔞 _ _ 𝐡𝐮𝐧𝐥𝐨 (routeActsOnSortsR X) (HCX Y) I 𝐂₀.lo (routeTableSide X).table (eraseDecorated (𝐏𝐟 ξ)) couponOut cl tr
    trLabel hrd couponOutL (textLabelCode (routeTDatum X))
  (datumExpansionAt (R := 𝐂₀.datum 𝐟 𝐜) 𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) (routeTableSide
    X).table).letterOf (𝐏𝐟 ξ) Dᵢ.stripL
  (routeBaseOr X (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐓𝐦𝐟 ξ) (𝐖𝐨𝐟 ξ) leafFlag Y) (𝐈𝐁 ξ Y))
local notation "ALX" Y => (rwAL 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
  (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) (datumExpansionAt (R
    := 𝐂₀.datum 𝐟 𝐜)
  𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) (routeTableSide X).table) 𝐭𝐥 𝐥𝐨𝐓
  𝐮𝐧 𝐡𝐮𝐧 𝐡𝐮𝐧𝐥𝐨 (routeActsOnSortsR X) 𝐡𝐜𝐔 (routeSlotTwistR X) (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐦𝐤𝐟 ξ) (𝐖𝐬𝐟 ξ) (𝐃₀𝐟 ξ) 𝐡𝐥𝐨 𝐡𝐝𝐮 𝐡𝐦𝐚 Y)
local notation "HRLX" Y => (letters_den_retypeRef (datumExpansionAt (R := 𝐂₀.datum 𝐟 𝐜) 𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟)
  (conj := 𝐜)) (routeRail X)
  (routeTableSide X).table).letterOf 𝐭𝐥 𝐥𝐨𝐓 (𝐏𝐟 ξ) ((𝐃₀𝐟 ξ) Y) 𝐮𝐧
  𝐡𝐜𝐔 (fun h => (pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul (𝐖𝐬𝐟 ξ) (liftLeaf (routeLiftedU 𝐂 𝐟 𝐜
    (routePerm X) 𝐂₀) (textLabelCode (routeTDatum X))
    (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (datumExpansionAt (R := 𝐂₀.datum 𝐟 𝐜) 𝐂₀.lo (𝐂₀.lo_dual_datum
      (f := 𝐟) (conj := 𝐜)) (routeRail X) (routeTableSide X).table)
      (eraseDecorated (𝐏𝐟 ξ))) (𝐜𝐟 ξ) Y)
      h).left)
  (routeKappaL (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (datumExpansionAt (R := 𝐂₀.datum 𝐟 𝐜) 𝐂₀.lo (𝐂₀.lo_dual_datum (f
    := 𝐟) (conj := 𝐜)) (routeRail X) (routeTableSide X).table)
    (eraseDecorated (𝐏𝐟 ξ)) (𝐜𝐟 ξ) (𝐦𝐤𝐟 ξ) (𝐖𝐬𝐟 ξ) (𝐏𝐟 ξ)) 𝐡𝐮𝐧
  𝐡𝐮𝐧𝐥𝐨 𝐡𝐥𝐨 𝐡𝐝𝐮 𝐡𝐦𝐚)
local notation "𝐈𝐫" ξ:max => (routeFamIr X (p ξ) hpos (CR ξ) (S ξ) 𝐡𝐫₀)
local notation "𝐇𝐨𝐮𝐭" => fun ξ Y => fun t y off ρ σ => (HOX Y) t y off ρ σ
local notation "𝐨𝐜𝐜" => fun ξ k hk => routeFam_hocc X (p ξ) hpos _ _ k hk
local notation "𝐭𝐯𝐘" => (routeFam_htvY X (hrd := hrd) (M := M) (tl := 𝐭𝐥) (loT := 𝐥𝐨𝐓) (un := 𝐮𝐧) (hcount := 𝐡𝐜𝐔)
  (hreaders₀ := 𝐡𝐫₀) (Pf := 𝐏𝐟) (cf := 𝐜𝐟) (mkf := 𝐦𝐤𝐟) (Tmf := 𝐓𝐦𝐟) (Wsf := 𝐖𝐬𝐟) (Wof := 𝐖𝐨𝐟) (wpf := 𝐰𝐩𝐟) (D₀f
    := 𝐃₀𝐟) (refOff := 𝐫𝐎𝐟𝐟) (hext := 𝐡𝐞𝐱𝐭) (hdec := 𝐡𝐝𝐞𝐜) (hbase := 𝐡𝐛𝐚𝐬𝐞) (hsd := 𝐡𝐬𝐝) (htyped := 𝐡𝐭𝐲𝐩𝐞𝐝) (hfit :=
      𝐡𝐟𝐢𝐭) (hstart := 𝐡𝐬𝐭𝐚𝐫𝐭))
local notation "𝐫𝐚𝐢𝐥𝐘" => (routeFam_hrailY X (hrd := hrd) (M := M) (tl := 𝐭𝐥) (loT := 𝐥𝐨𝐓) (un := 𝐮𝐧) (hcount :=
  𝐡𝐜𝐔) (hreaders₀ := 𝐡𝐫₀) (Pf := 𝐏𝐟) (cf := 𝐜𝐟) (mkf := 𝐦𝐤𝐟) (Tmf := 𝐓𝐦𝐟) (Wsf := 𝐖𝐬𝐟) (Wof := 𝐖𝐨𝐟) (wpf :=
    𝐰𝐩𝐟) (D₀f := 𝐃₀𝐟) (refOff := 𝐫𝐎𝐟𝐟) (hext := 𝐡𝐞𝐱𝐭) (hdec := 𝐡𝐝𝐞𝐜) (hbase := 𝐡𝐛𝐚𝐬𝐞) (hsd := 𝐡𝐬𝐝) (htyped := 𝐡𝐭𝐲𝐩𝐞𝐝)
      (hfit := 𝐡𝐟𝐢𝐭) (hunm := 𝐡𝐮𝐧𝐦) (hzero := 𝐡𝐳𝐞𝐫𝐨))
local notation "𝐟𝐢𝐭𝐘" => fun ξ => rwOracleFits_strip (C := 𝐂) (f := 𝐟) (conj := 𝐜) (s := routePerm X) (C₀ := 𝐂₀) (A :=
  routeTwist X (routeTyping X)) (act := 𝔞) (readers := routeReaders X) (hreaders := routeTD_readerCount_lifted X
    (routeTyping X) _ _ (routePerm X)) (code := textLabelCode (routeTDatum X)) (X := 𝐗) (tl := 𝐭𝐥) (loT := 𝐥𝐨𝐓) (un :=
      𝐮𝐧) (hcount := 𝐡𝐜𝐔) (hreaders₀ := 𝐡𝐫₀) (hτ := routeSlotTwistR X) (P := 𝐏𝐟 ξ) (c := 𝐜𝐟 ξ) (mk := 𝐦𝐤𝐟 ξ)
        (Tm := 𝐓𝐦𝐟 ξ) (Ws := 𝐖𝐬𝐟 ξ) (Wo := 𝐖𝐨𝐟 ξ) (wp := 𝐰𝐩𝐟 ξ) (D₀ := 𝐃₀𝐟 ξ) (stripL := routeStripL X) (hE := hEf ξ)
          (hfit := 𝐡𝐟𝐢𝐭 ξ) (hQw := 𝐡𝐐𝐰 ξ)
local notation "𝔡𝔣" => (routeFamDflt X
    (Pf := 𝐏𝐟) (cf := 𝐜𝐟) (hEf := hEf) (hpos := hcount))
local notation "𝔥𝔠𝔩" => (routeFam_hclosed X (hrd := hrd) (M := M) (hop := hop)
    (Pf := 𝐏𝐟) (cf := 𝐜𝐟) (hEf := hEf) (laws₀ := laws₀) (hML := hML) (hcol := hcol)
    (hmal := hmal) (hfam := hfam))
local notation "𝔥𝔡" => (routeFam_hD X (hrd := hrd) (M := M)
    (Pf := 𝐏𝐟) (cf := 𝐜𝐟) (hEf := hEf) (laws₀ := laws₀) (hML := hML) (hcol := hcol)
    (hmal := hmal) (hfam := hfam))
local notation "𝔥𝔯𝔡" => (routeFam_hRD X (hrd := hrd) (M := M)
    (Pf := 𝐏𝐟) (cf := 𝐜𝐟) (hEf := hEf))
local notation "𝔥𝔴𝔟" => (routeFam_hwb X (Pf := 𝐏𝐟) (wpf := 𝐰𝐩𝐟) (hwp := (fun _ => rfl)))
local notation "𝔥𝔴𝔫" => (routeFam_hwn X (Pf := 𝐏𝐟) (wpf := 𝐰𝐩𝐟) (hwp := (fun _ => rfl)))
local notation "𝔥𝔠₀" => (routeFam_hcover₀ X (M := M)
    (Pf := 𝐏𝐟) (cf := 𝐜𝐟) (hEf := hEf) (wpf := 𝐰𝐩𝐟) (hwp := (fun _ => rfl)) (hML := hML))
local notation "𝔥𝔠𝔳" => (routeFam_hcover X (M := M) (Pf := 𝐏𝐟) (wpf := 𝐰𝐩𝐟) (hwp := (fun _ => rfl)) (hML :=
  hML))
local notation "𝔥𝔠𝔭" => (routeFam_hcoup X (M := M) (un := 𝐮𝐧) (hun := 𝐡𝐮𝐧) (hunlo := 𝐡𝐮𝐧𝐥𝐨)
    (Pf := 𝐏𝐟) (cf := 𝐜𝐟) (hEf := hEf)
    (dflt := 𝔡𝔣) (hpos := hcount) (hco := hcoK) (hocc := 𝐨𝐜𝐜))
local notation "𝐁" => fun ξ => routeWalkLeafFacts (C := 𝐂) (f := 𝐟) (conj := 𝐜) (s := routePerm X) (laws :=
  routeTD_laws X (routeTyping X)) (C₀ := 𝐂₀) (A := routeTwist X (routeTyping X)) (act := 𝔞) (readers := routeReaders X)
    (hreaders := routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (code := textLabelCode (routeTDatum
      X)) (hrd := hrd) (hrL := hrL) (M := M) (hd₀ := 𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (rail := routeRail X)
        (table₀ := (routeTableSide X).table) (couponOutL := couponOutL) (carries := carries) (closeL := closeL) (tl :=
          𝐭𝐥) (loT := 𝐥𝐨𝐓) (un := 𝐮𝐧) (hun := 𝐡𝐮𝐧) (hunlo := 𝐡𝐮𝐧𝐥𝐨) (hS := routeActsOnSortsR X) (hcount := 𝐡𝐜𝐔)
            (hreaders₀ := 𝐡𝐫₀) (hτ := routeSlotTwistR X) (P := 𝐏𝐟 ξ) (c := 𝐜𝐟 ξ) (mk := 𝐦𝐤𝐟 ξ) (Tm := 𝐓𝐦𝐟 ξ) (Ws := 𝐖𝐬𝐟
              ξ) (Wo := 𝐖𝐨𝐟 ξ) (wp := 𝐰𝐩𝐟 ξ) (D₀ := 𝐃₀𝐟 ξ) (I := I) (couponOut := couponOut) (cl := cl) (tr := tr)
                (trLabel := trLabel) (Ir := 𝐈𝐫 ξ) (D := Dᵢ) (Qw := 𝐐𝐰 ξ) (hd' := hd') (hlo := 𝐡𝐥𝐨) (hmate := 𝐡𝐦𝐚)
                  (hdual := 𝐡𝐝𝐮) (hcup := hcup) (couponLetters := couponLettersT) (hco := hcoT) (hcoL := hcoL) (hA1 :=
                    hA1) (hact := hact) (htabU := htabU) (forcedT := forcedT) (natural := natural) (keeps := keeps)
                      (htrans := htrans ξ) (hwp := fun _ _ => rfl) (hwb := 𝔥𝔴𝔟 ξ) (hroot := hroot ξ) (hfit := 𝐟𝐢𝐭𝐘 ξ)
                        (hO := hO ξ) (hQs := hQs ξ) (hcore := hcore ξ) (hsc := hsc) (hnat := hnat ξ) (hunt := hunt ξ)
                          (hleaf := hleaf ξ) (Or := fun Y => routeBaseOr X (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐓𝐦𝐟 ξ) (𝐖𝐨𝐟 ξ) leafFlag Y)
                          (IrB := fun Y => 𝐈𝐁 ξ Y)
                          (hOr := fun Y k hk => routeOracleExt_of_lt 𝐂₀ 𝐟 𝐜 (routeRail X) (routeTableSide X).table
                            (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐡𝐫₀ (eraseDecorated (𝐏𝐟 ξ)) (𝐏𝐟 ξ) (𝐓𝐦𝐟 ξ)
                            (fun m => (pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul (𝐖𝐨𝐟 ξ)
                              (liftLeaf (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (textLabelCode (routeTDatum X))
                                (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) XE (eraseDecorated (𝐏𝐟 ξ)))
                                (𝐜𝐟 ξ) Y) m).left) leafFlag (𝐜𝐟 ξ) hk)
                          (hIr := fun Y k hk _ _ _ h => mixSel_map_ref (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀)
                            (routeEx X).letterOf 𝐡𝐫₀ (𝐏𝐟 ξ) (routeEx X) (eraseDecorated (𝐏𝐟 ξ)) (𝐜𝐟 ξ)
                            (routeFamInputMerged X (p ξ) hpos (CR ξ) (S ξ)).1
                            (fun m => (pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul
                              (routeFamInputMerged X (p ξ) hpos (CR ξ) (S ξ)).2
                              (liftLeaf (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (textLabelCode (routeTDatum X))
                                (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (routeEx X)
                                  (eraseDecorated (𝐏𝐟 ξ))) (𝐜𝐟 ξ) Y) m).left) k hk h)
local notation "𝕎" => (routeWalkFam 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping
  X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _) (textLabelCode
    (routeTDatum X)) hrd hrL M 𝐗 op hop couponOutL carries (isIslandC closeL) 𝐭𝐥 𝐥𝐨𝐓 𝐮𝐧 𝐡𝐮𝐧 𝐡𝐮𝐧𝐥𝐨 (routeActsOnSortsR X)
      𝐡𝐜𝐔
      𝐡𝐫₀ (routeSlotTwistR X) 𝐏𝐟 𝐜𝐟 𝐦𝐤𝐟 𝐓𝐦𝐟 𝐖𝐬𝐟 𝐖𝐨𝐟 𝐰𝐩𝐟 𝐃₀𝐟 hEf 𝐡𝐥𝐨 𝐡𝐝𝐮 𝐡𝐦𝐚 𝐇𝐨𝐮𝐭 𝐐𝐰 𝐁 𝔡𝔣 𝐫𝐎𝐟𝐟 𝔥𝔠𝔩 𝔥𝔡
        𝔥𝔯𝔡 𝔥𝔴𝔟 𝔥𝔴𝔫 (routeReaders_pos X M) 𝐭𝐯𝐘 𝐫𝐚𝐢𝐥𝐘 𝐟𝐢𝐭𝐘 𝔥𝔠₀ 𝔥𝔠𝔳 𝔥𝔠𝔭)
local notation "𝔞𝔯" => fun x => textBlockArity 𝐂 (routePerm X) 𝐂₀ (routeTD_laws X (routeTyping X))
  (RecordCodeLegs.ofSlots (𝐂.datum 𝐟 𝐜) (le_refl _) (routeTD_laws X (routeTyping X))) 𝐗 (EvenDatumCore.routeWordsC
    (routeCutsOf X)) 𝐞
  (st x)
local notation "𝕔" x => (routeCast 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping
  X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _) (textLabelCode
    (𝐂.datum 𝐟 𝐜)) hrd hrL
  M 𝔱𝔰 𝐗 (SelAlg.explicit (routeTDatum X)) Finset.univ [] op hop couponOutL carries (isIslandC closeL) 𝔞𝔯 𝕎 harity x)
local notation "𝔸" x => (routeAL 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping X))
  𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _) (textLabelCode
    (𝐂.datum 𝐟 𝐜)) hrd hrL
  M 𝔱𝔰 𝐗 (SelAlg.explicit (routeTDatum X)) Finset.univ [] op hop couponOutL carries (isIslandC closeL) 𝔞𝔯 𝕎 harity x)
local notation "ℍ" x => (routeHoutL 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping
  X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _) (textLabelCode
    (𝐂.datum 𝐟 𝐜)) hrd hrL
  M 𝔱𝔰 𝐗 (SelAlg.explicit (routeTDatum X)) Finset.univ [] op hop couponOutL carries (isIslandC closeL) 𝔞𝔯 𝕎 harity x)
local notation "𝕆" x => (routeO 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞
  (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _) (textLabelCode (𝐂.datum
    𝐟 𝐜)) hrd hrL
  M 𝔱𝔰 𝐗 (SelAlg.explicit (routeTDatum X)) Finset.univ [] op hop couponOutL carries (isIslandC closeL) 𝔞𝔯 𝕎 harity x)
local notation "𝔻" x => (RouteD 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞
  (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _) (textLabelCode (𝐂.datum
    𝐟 𝐜)) hrd hrL
  M 𝔱𝔰 𝐗 (SelAlg.explicit (routeTDatum X)) Finset.univ [] op hop couponOutL carries (isIslandC closeL) 𝔞𝔯 𝕎 harity x)
local notation "ℝ" x => (routeWalkRoot 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X
  (routeTyping X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _)
    (textLabelCode (𝐂.datum 𝐟 𝐜)) hrd
  hrL M 𝔱𝔰 𝐗 (SelAlg.explicit (routeTDatum X)) Finset.univ [] op hop couponOutL carries (isIslandC closeL) 𝔞𝔯 𝕎 harity
      x)
local notation "𝒱" => (routeLoopCaps 𝐂 𝐂₀ 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) (routeTwist X (routeTyping
  X)) 𝔪 𝔥𝔄₁ 𝔣₀ 𝔣₁).visibleReached (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) M
    𝔥𝔄 𝔥𝔗 (routeWordTotalLines X M hML hcol hrow)
local notation "𝕥" => fun x a => topCL (textLabelCode (𝐂.datum 𝐟 𝐜)) 𝔞 (𝕎 x).inProgram (𝕎 x).outP (𝕎 x).c
  (List.ofFn ((𝕎 x).cz ((𝕔 x) a))) 1
local notation "𝔽" => (Lg.append (Ls.append Dg))
local notation "𝕃𝔸𝔹" => fun x => labelsLab W K ((𝔽).append (rootSegment (le_refl _) hqr topP 𝕥 htop dfl)) x
local notation "𝔽𝕀𝔹" => fun x => fibreDefs id (labelsRds W K ((𝔽).append (rootSegment (le_refl _) hqr topP 𝕥 htop dfl))
  x)
local notation "𝔼" => (routeWalkEnvP Tb LB Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C)) dE (routeLiftedU 𝐂 𝐟
  𝐜 (routePerm X) 𝐂₀) act_e
  (InputBits D) envInP 𝐗 letterP letter_run codeE code₀)
local notation "𝔈" => (WEnvL Tb Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C)) dE)
local notation "𝔈𝔅" => (wenvLBits Tb LB Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C)) dE)
local notation "𝕆𝔽" => (EvenProg.envOffProgram Tb LB Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C)) dE)
local notation "𝔼𝔓" => (pairEnvProgram (InputBits D) 𝔈𝔅 𝔼)
local notation "𝔈𝔓" => (Input D) × 𝔈
local notation "𝔈𝔓𝔅" => (prodBitEncoding (InputBits D) 𝔈𝔅)
local notation "𝕆𝔓" => (pairProgProgram (InputBits D) 𝔈𝔅 𝕆𝔽)

variable (d : ℕ) [NumberField (Fld D d)] [DecidableEq (routeLetters X).K.K] {n : ℕ}
  (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType)

attribute [local instance] Classical.propDecidable
attribute [local instance] RouteEnvTables.instΛ

/-- The final states of the replay of the design of the route. -/
local notation "𝐩𝐑" => fun x => ((routeDesignAt X d Cp finite).replay.run x).1
/-- The table pieces of the letters of the route. -/
local notation "𝐓𝐏𝐑" => (letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel)
  (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
  (routeTableSide X).NT.listOne)
/-- The compressed programs of the walks of the route. -/
local notation "𝐏𝐑" => (routeFamPf X 𝐩𝐑 (routeReaders_pos X (routeML X)) (fun _ => 𝐓𝐏𝐑) (routeEnvSs X d Cp finite)
  (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite))
/-- The expressions of the walks of the route. -/
local notation "𝐂𝐑" => (routeFamCf X 𝐩𝐑 (routeReaders_pos X (routeML X)) (routeEnvS X d Cp finite))
/-- The data of the island cores of the route at the final states of the replay. -/
local notation "𝐃𝐑" => (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X)
  (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
  x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite))
/-- The lifted letters of the route at the left lifts. -/
local notation "𝐓𝐋𝐑" => (routeLiftedL 𝐂₀ 𝐂 𝐟 𝐜 (routePerm X))
/-- The expansion of the route at the kept table of its island cores. -/
local notation "𝐗𝐊𝐑" => (𝐂₀.routeExpansion 𝐟 𝐜 (routeRail X) (𝐃𝐑).keptTable)
/-- The program of the strip labels of the island cores of the route. -/
local notation "𝐒𝐋𝐑" => (routeStripLP (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
/-- The base of the environment of an entry at an input and a tuple of codes. -/
local notation "𝐛𝐑" x:max z:max => ((routeEnvIn X d Cp finite LT.env).run (x, List.ofFn z)).2

/-- **The environment of an entry at a tuple of codes returns the expression, the compressed program and the tuple of
the walk** (Lemma 14.37; `routeEnvIn_fst`), with its base. -/
theorem routeEnvIn_runZ {Γ : Type} [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] {k : ℕ}
    {val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ} (LT : RouteEntryLedgerTables X Γ k val) (x : Input D)
    {m : ℕ} (z : Fin m → Fin (textLabelCount (routeTDatum X))) :
    (routeEnvIn X d Cp finite LT.env).run (x, List.ofFn z) = (((𝐂𝐑 x, 𝐏𝐑 x), List.ofFn z), 𝐛𝐑 x z) :=
  Prod.ext (routeEnvIn_fst X d Cp finite LT.env x _) rfl

set_option maxHeartbeats 1800000 in
/-- **The base of the environment of an entry at a tuple of codes holds the windows of the typed program**
(Lemma 14.37; `routeCoreBase_wins` at the route). -/
theorem routeCoreBase_winsR {Γ : Type} [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] {k : ℕ}
    {val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ} (LT : RouteEntryLedgerTables X Γ k val) (x : Input D)
    (hKK : LT.K = (𝐃𝐑).keyK (routeRail X))
    (z : Fin ((fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) x).length →
      Fin (textLabelCount (routeTDatum X))) :
    (𝐛𝐑 x z).2.1 = CompileProg.windowsOf ((𝐃𝐑).keyK (routeRail X))
      (eraseDecorated (typedDecoProgram 𝐓𝐋𝐑 (𝐗𝐊𝐑).letterOf 𝐭𝐥 (𝐏𝐑 x))) := by
  rw [← hKK]
  kernel_exact_at_goal (routeEntry_wins X d Cp finite LT.env x (List.ofFn z))

/-- **The oracle table of the base of an entry at a tuple of codes holds the oracle of the entry at the kept table**
(Lemma 14.37; `routeCoreBase_turns` at the route): the pieces of the moves are pure
(`routeEnvParts_hpure`), the entries of the table read their runs at the lifts (`routeTable_htabT`), the word nodes
of the expression fit the letters, split their values and have values of one letter at the leaves
(`routeEnvParts_hletM`, `routeEnvParts_hsplit`, `routeEnvParts_honeM`), the leaf flags of the ledger are the leaf
labels of the cores (`leafOfCore_eq_coreLeafL`), and the expression expands at the kept table
(`RouteIslandC.expandVars_keptTable_some`). -/
theorem routeCoreBase_turnsR {Γ : Type} [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] {k : ℕ}
    {val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ} (LT : RouteEntryLedgerTables X Γ k val) {d₀' : ℕ}
    (code₀' : ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).Perms ↪ Fin d₀')
    (O : RouteEntryLedgerOpen X d Cp finite LT.env code₀' Γ k val LT) (x : Input D)
    (z : Fin ((fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) x).length →
      Fin (textLabelCount (routeTDatum X))) :
    ∀ off, EvenProg.otAt (𝐛𝐑 x z).2.2.1 off = DecoSel.tokens (routeOracleExt 𝐂₀ 𝐟 𝐜 (routeRail X) (𝐃𝐑).keptTable 𝐓𝐋𝐑
      (routeTD_readerCount_lifted X (routeTyping X) 𝐟 𝐜 (routePerm X)) (eraseDecorated (𝐏𝐑 x)) (𝐏𝐑 x)
      (entryTurns (routeRailP X) (InputBits D) (routeEnvExprP X d Cp finite) (routeEnvPcP X d Cp finite)
        (routeEnvPhiP X d Cp finite) (routeEnvSharedP X d Cp finite) (routeEnvOrigTP X d Cp finite)
        (routeTable X (routeTyping X)).transportLabel 𝐒𝐋𝐑 (x, List.ofFn z))
      (entryVals (textLabelCode (routeTDatum X)) 𝐓𝐋𝐑 𝐗𝐊𝐑 𝔞 (routeRailP X) (InputBits D) (routeEnvExprP X d Cp finite)
        (routeEnvPcP X d Cp finite) (routeEnvPhiP X d Cp finite) (routeEnvSharedP X d Cp finite)
        (routeEnvOrigTP X d Cp finite) (x, List.ofFn z))
      (𝐃𝐑).leafL (𝐂𝐑 x) off) := by
  intro off
  let base := 𝐛𝐑 x z
  have henv : (routeEnvIn X d Cp finite LT.env).run (x, List.ofFn z) =
      (((𝐂𝐑 x, 𝐏𝐑 x), List.ofFn z), base) := routeEnvIn_runZ X d Cp finite LT x z
  have hKK : LT.env.K = (𝐃𝐑).keyK (routeRail X) := O.hKK
  rw [routeEnvIn_eq X d Cp finite LT.env, hKK] at henv
  kernel_exact_at_goal (rappN% routeCoreBase_turns [mate := tablePerm_dual D DL DR C X.fixed X.finite,
      TDd := 𝐂, Cd := 𝐂₀, fd := 𝐟, cj := 𝐜, sV := routePerm X, railT := routeRail X,
      laws := routeTD_laws X (routeTyping X), table := (routeTableSide X).table, M := routeML X, RI := 𝐃𝐑,
      Pf := 𝐏𝐑, cf := 𝐂𝐑, psf := fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose,
      act := 𝔞, hreaders := routeTD_readerCount_lifted X (routeTyping X) 𝐟 𝐜 (routePerm X),
      d := textLabelCount (routeTDatum X), code := textLabelCode (routeTDatum X), Ctx := Input D,
      hsize := routeML_size_pos X, Λ := ScalarLedger Γ k, val := val, Tb := LT.Tb, LB := EvenProg.scalarLedgerOps Γ k,
      Gl := LT.Gl, eI := InputBits D, trProgram := LT.trProgram, leafP := LT.leafP, LK := LT.LK, cupFbP := LT.cupFbP,
      capFbP := LT.capFbP, clP := LT.clP, trFbP := LT.trFbP, FbW := LT.FbW, Ks := LT.Ks, tlP := LT.tlP,
      htl := LT.htl, slot0 := LT.env.slot0, loProgram := LT.loProgram, railP := routeRailP X, hrail := routeRailProgram_dual X,
      leafFlagP := LT.leafFlagP, exprP := routeEnvExprP X d Cp finite, PcP := routeEnvPcP X d Cp finite,
      phiP := routeEnvPhiP X d Cp finite, sharedP := routeEnvSharedP X d Cp finite,
      origTP := routeEnvOrigTP X d Cp finite, origIP := routeEnvOrigIP X d Cp finite,
      marksProgram := routeEnvMarksP X d Cp finite, trLabel := (routeTable X (routeTyping X)).transportLabel,
      c₀ := LT.env.c₀, x := x, stripLP := 𝐒𝐋𝐑, b := base]
    (routeStripLP_run (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) z
    henv
    (fun l => (O.hleafFL l).trans (congrFun (leafOfCore_eq_coreLeafL _) l))
    (routeEnvParts_hpure X d Cp finite x (List.ofFn z))
    (routeTable_htabT X ((𝐃𝐑).leafL) (routeIslandCReplayOld_leafL X))
    (rapp% routeEnvParts_hletM X d Cp finite x (List.ofFn z))
    (rapp% routeEnvParts_hsplit X d Cp finite ((𝐃𝐑).stripL) (coreStripL_routeCoreOf X) x (List.ofFn z))
    (rapp% routeEnvParts_honeM X d Cp finite ((𝐃𝐑).leafL) (routeIslandCReplayOld_leafL X) x (List.ofFn z))
    (rapp% RouteIslandC.expandVars_keptTable_some (𝐃𝐑) (routeRail X) (eraseDecorated (𝐏𝐑 x)) (𝐂𝐑 x) (ledgerleaf% O x)
      (by
        have e := routeEnv_closed X d Cp finite x
        exact ⟨⟨[], [], e.choose⟩, e.choose_spec.choose, by kernel_exact_at_goal e.choose_spec.choose_spec⟩)) off)

open Lean Meta Elab Tactic in
local elab "apply_fields " p:term:max fields:("(" ident " := " term ")")* : tactic => withMainContext do
  let g ← getMainGoal
  let f ← instantiateMVars (← Term.elabTermAndSynthesize p none)
  let mut ty ← inferType f
  let mut e := f
  for a in fields do
    let name := a.raw[1].getId
    let stx := a.raw[3]
    let .forallE n d b _ := ty.consumeMData | throwError "expected binder"
    unless n == name do throwError "expected {n}, got {name}"
    let v ← withRef stx <| withCurrHeartbeats <| Term.withSynthesize do
      let v ← Term.elabTerm stx (some d)
      instantiateMVars v
    let v ← instantiateMVars v
    e := mkApp e v
    ty := b.instantiate1 v
  g.assign e
  replaceMainGoal []

open Lean Meta Elab Tactic in
/-- Recover the strip handle and its law together from the conclusion of the strip lemma. -/
local elab "route_strip_pair " z:ident alg:ident " => " body:term " with_args "
    fields:("(" ident " := " term ")")* : tactic => withMainContext do
  let g ← getMainGoal
  let mut t := (← instantiateMVars (← g.getType)).consumeMData
  for _ in [:12] do
    if t.isAppOf ``RouteCoreCtxOpen then break
    let some u ← unfoldDefinition? t | throwError "cannot expose RouteCoreCtxOpen"
    t := u.consumeMData
  let f := mkConst ``RouteCoreCtxOpen.ofOpen t.getAppFn.constLevels!
  let p := mkAppN f t.getAppArgs
  let ty ← instantiateForall (← inferType f) t.getAppArgs
  let .forallE _ sh _ _ := ty.consumeMData | throwError "missing handle"
  let .forallE _ d b _ := sh.consumeMData | throwError "missing tuple"
  let (handle, proof) ← withLocalDeclD z.getId d fun zv => do
    let al ← forallBoundedTelescope (b.instantiate1 zv) (some 10) fun xs _ => do
      let sel ← inferType xs[9]!
      return sel.consumeMData.appArg!
    let q ← withLetDecl alg.getId (← inferType al) al fun av => do
      let q ← instantiateMVars (← Term.elabTermAndSynthesize body none)
      return q.replaceFVar av al
    let shb ← forallTelescope (← inferType q) fun _ e => do
      let some (_,_,rhs) := e.eq? | throwError "expected equality got {e.getAppFn.constName?}"
      return rhs.getAppFn |> fun fn => mkAppN fn (rhs.getAppArgs.extract 0 (rhs.getAppNumArgs-12))
    let ht ← instantiateForall ty #[← mkLambdaFVars #[zv] shb]
    let .forallE _ d _ _ := ht.consumeMData | throwError "expected hsv"
    let .forallE _ _ b _ := d.consumeMData | throwError "expected tuple in hsv"
    let .forallE _ dh _ _ := (b.instantiate1 zv).consumeMData | throwError "expected domain"
    let pf ← withLocalDeclD `hz dh fun hz => mkLambdaFVars #[zv,hz] q
    return (← mkLambdaFVars #[zv] shb, pf)
  let p2 := mkApp2 p handle proof
  let ty2 ← instantiateForall ty #[handle,proof]
  let mut e := p2
  let mut ty := ty2
  for a in fields do
    let name := a.raw[1].getId
    let stx := a.raw[3]
    let .forallE n d b _ := ty.consumeMData | throwError "expected binder"
    unless n == name do throwError "expected {n}, got {name}"
    let v ← withRef stx <| withCurrHeartbeats <| Term.withSynthesize do
      let v ← Term.elabTerm stx (some d)
      instantiateMVars v
    let v ← instantiateMVars v
    e := mkApp e v
    ty := b.instantiate1 v
  e := ShareCommon.shareCommon' (← instantiateMVars e)
  g.assign e
  replaceMainGoal []

open Lean Meta Elab Term in
/-- Recover the cast tuple used by the walk domain. -/
local elab "route_cast_arg% " h:ident : term => do
  let ty := (← instantiateMVars (← inferType (← elabTerm h none))).consumeMData
  unless ty.isAppOf ``RouteD do throwError "expected RouteD, got {ty.getAppFn.constName?}"
  let some v ← unfoldDefinition? ty | throwError "cannot expose RouteD"
  let arg := v.consumeMData.appArg!.consumeMData
  unless arg.isAppOf ``routeCast do throwError "expected routeCast, got {arg.getAppFn.constName?}"
  return arg

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
/-- **The open facts of a context at an entry of the route on the image of its domain** (Lemmas 14.36 and 14.37):
the decorated strip handles at the base of the environment of the entry at the tuples (`routeStripVP_routeC`, the
letters of its strip words the untyped letters of their typed letters (`routeLetterMapProgram`), its base holding the
typed program `routeEntry_envBase`, its table read by the typed program `tabReads_typed`, its windows
`routeCoreBase_winsR` with their words `word_eraseDecorated_typed`, its oracle table the oracle of the entry
`routeCoreBase_turnsR`, the strip coupons on names `routeEntry_hnStrip`), the bound of the cut
(`cutCap_le_envL_of_eq`), the runs of the table (`routeTable_htabT`), the oracle of the base (`routeEnvParts_hOr`)
and the codes of the domain (`routeDzImage_mem`). -/
def routeCoreOpenAt {Γ : Type} [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] {k : ℕ}
    {val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ} (LT : RouteEntryLedgerTables X Γ k val) {d₀' : ℕ}
    (code₀' : ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).Perms ↪ Fin d₀')
    (O : RouteEntryLedgerOpen X d Cp finite LT.env code₀' Γ k val LT) (x : Input D) :
    RouteCoreCtxOpenR X d Cp finite LT code₀' O.legLeafRP O.legLeafOP O.legIslandColProgram (routeIslandTokP X code₀')
      code₀' (tablePerm_dual D DL DR C X.fixed X.finite) (EvenProg.sliceELP LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl
      (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X))) (routeCoreSharedE X d Cp
      finite LT code₀' O) x ((routeEnvIn X d Cp finite LT.env).run (x, [])).2 (RouteDzImage X d Cp finite x)
      (fun z => ((routeEnvIn X d Cp finite LT.env).run (x, List.ofFn z)).2) :=
  by
  route_strip_pair z AZ =>
    (rappN% routeStripVP_routeC [C := 𝐂₀, TD := 𝐂, f := 𝐟, conj := 𝐜, s := routePerm X,
      laws := routeTD_laws X (routeTyping X), table := (routeTableSide X).table,
      M := routeML X, wsT := eraseDecorated (typedDecoProgram 𝐓𝐋𝐑 (𝐗𝐊𝐑).letterOf 𝐭𝐥 (𝐏𝐑 x)),
      Os := routeOracleExt 𝐂₀ 𝐟 𝐜 (routeRail X) (𝐃𝐑).keptTable 𝐓𝐋𝐑
      (routeTD_readerCount_lifted X (routeTyping X) 𝐟 𝐜 (routePerm X)) (eraseDecorated (𝐏𝐑 x)) (𝐏𝐑 x)
      (entryTurns (routeRailP X) (InputBits D) (routeEnvExprP X d Cp finite) (routeEnvPcP X d Cp finite)
        (routeEnvPhiP X d Cp finite) (routeEnvSharedP X d Cp finite) (routeEnvOrigTP X d Cp finite)
        (routeTable X (routeTyping X)).transportLabel 𝐒𝐋𝐑 (x, List.ofFn z))
      (entryVals (textLabelCode (routeTDatum X)) 𝐓𝐋𝐑 𝐗𝐊𝐑 𝔞 (routeRailP X) (InputBits D) (routeEnvExprP X d Cp finite)
        (routeEnvPcP X d Cp finite) (routeEnvPhiP X d Cp finite) (routeEnvSharedP X d Cp finite)
        (routeEnvOrigTP X d Cp finite) (x, List.ofFn z))
      (𝐃𝐑).leafL (𝐂𝐑 x)]
      𝐃𝐑 (routeRail X) LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl
      (textLabelCount (routeTDatum X)) (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) 𝐟 𝐜
      (routePerm X)) 𝐮𝐧 𝔞 LT.Pt code₀' (textLabelCode (routeTDatum X)) (EvenProg.scalarLedgerOps Γ k).wt (TT).σ
      (EvenProg.slotLBits (𝐂₀.datum 𝐟 𝐜).letters (routeReaders X))
      (untypeLetter (R := routeTDatum X) (R₀ := (𝐂₀.datum 𝐟 𝐜)) (routeReaders X) 𝐮𝐧 𝐡𝐮𝐧)
      (untypeLetter (R := routeTDatum X) (R₀ := (𝐂₀.datum 𝐟 𝐜)) (routeReaders X) 𝐮𝐧 𝐡𝐮𝐧) (routeMat 𝐂₀ 𝐟 𝐜)
      (routeTwist X (routeTyping X)) (routeMLs X)
      (fun a Q => (𝐃𝐑).gateLabelsL (routeReaders X)
        (fun t => copySlotConj_apply_one (routeSort X)
          (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X)) t) a Q)
      (routeLetterMapProgram 𝐂 𝐮𝐧) (fun y => 𝐮𝐧 (𝐥𝐨𝐓 y)) (tablePerm_dual D DL DR C X.fixed X.finite)
      (routeLetterMapProgram_run 𝐂 𝐮𝐧) (𝐂𝐑 x) (𝐏𝐑 x) (List.ofFn z) (𝐛𝐑 x z)
      ((EvenProg.envLP LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl 𝐓𝐋𝐑 𝐗𝐊𝐑
        (CompileProg.nameLetterProgram (routeKeyData X (routeTyping X)).names) (routeLetter_val 𝐂₀)
        (textLabelCode (routeTDatum X)) 𝔞 code₀').run (((𝐂𝐑 x, 𝐏𝐑 x), List.ofFn z), 𝐛𝐑 x z))
      (routeLetter_val 𝐂₀) (by kernel_refl)
      (EvenProg.baseOK_of_envBase LT.env.Tb LT.env.Gl (textLabelCode (routeTDatum X))
        (routeEntry_envBase X d Cp finite LT.env O.hloP O.hKs x (List.ofFn z)))
      (by
        rw_shared (EvenProg.envLP_run LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl 𝐓𝐋𝐑 𝐗𝐊𝐑
        (CompileProg.nameLetterProgram (routeKeyData X (routeTyping X)).names) (routeLetter_val 𝐂₀)
        (textLabelCode (routeTDatum X)) 𝔞 code₀' (𝐂𝐑 x) (𝐏𝐑 x) (List.ofFn z) (𝐛𝐑 x z))
        kernel_match (tabReads_typed 𝐓𝐋𝐑 𝐮𝐧 𝐗𝐊𝐑 𝐭𝐥 (𝐏𝐑 x) _ (routeLifted_σ_lo_dual 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ 𝔪)
        (routeTypedLetter_dual 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ 𝔪) (lo_routeTypedLetter 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐡𝐮𝐧𝐥𝐨))
      (routeCoreBase_winsR X d Cp finite LT x O.hKK z)
      (word_eraseDecorated_typed (routeLifted_σ_lo_dual 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ 𝔪)
        (routeTypedLetter_dual 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ 𝔪) (𝐏𝐑 x))
      (routeCoreBase_turnsR X d Cp finite LT code₀' O x z)
      (routeEntry_hnStrip X d Cp finite x (𝐃𝐑).stripL) AZ
      (fun σ => encTyped 𝐓𝐋𝐑 𝐮𝐧 ((EvenProg.envLP LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl 𝐓𝐋𝐑 𝐗𝐊𝐑
        (CompileProg.nameLetterProgram (routeKeyData X (routeTyping X)).names) (routeLetter_val 𝐂₀)
        (textLabelCode (routeTDatum X)) 𝔞 code₀').run (((𝐂𝐑 x, 𝐏𝐑 x), List.ofFn z), 𝐛𝐑 x z)).2.1.2 σ.1)
      (fun _ => True))
  with_args
    (hKn := fun z _ => by kernel_exact (EvenProg.cutCap_le_envL_of_eq (LB := EvenProg.scalarLedgerOps Γ k) LT.Tb LT.Gl
      (EvenProg.envLP_run LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl 𝐓𝐋𝐑 𝐗𝐊𝐑
        (CompileProg.nameLetterProgram (routeKeyData X (routeTyping X)).names) (routeLetter_val 𝐂₀)
        (textLabelCode (routeTDatum X)) 𝔞 code₀' (𝐂𝐑 x) (𝐏𝐑 x) (List.ofFn z) (𝐛𝐑 x z))
      (EvenProg.baseOK_of_envBase LT.env.Tb LT.env.Gl (textLabelCode (routeTDatum X))
        (routeEntry_envBase X d Cp finite LT.env O.hloP O.hKs x (List.ofFn z))).ctx
        (routeCoreSharedE X d Cp finite LT code₀' O).K1))
    (htabT := routeTable_htabT X _ (routeIslandCReplayOld_leafL X))
    (hOr := fun z k hk => by kernel_exact (rapp% routeEnvParts_hOr X d Cp finite 𝐃𝐑 𝐒𝐋𝐑
      (fun l => (routeStripLP_run (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel l).trans
        (congrFun (coreStripL_routeCoreOf X) l)) x (rappN% routeEntry_leafNodes [n := period] X d Cp finite x)
      (List.ofFn z) k hk))
    (hDz := fun a ha => by kernel_exact (rappN% routeDzImage_mem [n := period] X d Cp finite x (route_cast_arg% ha) ha))

open Lean Meta Elab Term in
/-- Specialize methods by using the parameters present in a fully specialized context. -/
local elab "ctx_method% " fld:ident p:term:max : term => do
  let c ← instantiateMVars (← elabTermAndSynthesize p none)
  let mut t := (← inferType c).consumeMData
  for _ in [:12] do
    if t.isAppOf ``RouteCoreAtXCtx then break
    let some q ← unfoldDefinition? t | throwError "cannot expose context"
    t := q.consumeMData
  unless t.isAppOf ``RouteCoreAtXCtx do throwError "expected context"
  let as := t.getAppArgs
  let lev := t.getAppFn.constLevels!
  let method := fun n => mkApp (mkAppN (Lean.mkConst n lev) as) c
  let name ← realizeGlobalConstNoOverload fld
  let ks ← SymPlGH.binderNames (← getConstInfo ``RouteCoreAtXCtx).type as.size
  if name == ``RouteCoreAtXCtx.LeafOut || name == ``RouteCoreAtXCtx.coreOf then
    let pos := ks.toList.idxOf `Pt
    let args := as.pop
    unless ks.back! == `Kd && pos < args.size do throwError "context order changed"
    let actual := ((args.extract 0 pos).push as.back!) ++ args.extract pos args.size
    return mkApp (mkAppN (Lean.mkConst name lev) actual) c
  let mut map : Std.HashMap Lean.Name Lean.Expr := {}
  let mut instances := #[]
  let mut ctxT := (← getConstInfo ``RouteCoreAtXCtx).type
  for k in ks, a in as do
    map := map.insert k a
    let .forallE _ _ b bi := ctxT.consumeMData | throwError "not binder"
    if bi.isInstImplicit then instances := instances.push a
    ctxT := b
  let mut i := 0
  let mut e := Lean.mkConst name lev
  let mut ty := (← getConstInfo name).type
  for _ in [:160] do
    let .forallE n _ b bi := ty.consumeMData | break
    if bi.isExplicit then break
    if bi.isInstImplicit then
      if i >= instances.size then throwError "missing instance at {n}"
      e := mkApp e instances[i]!
      i := i + 1
    else if n == `D then e := mkApp e (method ``RouteCoreAtXCtx.D)
    else if n == `bZ then e := mkApp e (method ``RouteCoreAtXCtx.bZ)
    else
      let some a := map.get? n | throwError "missing context parameter {n}"
      e := mkApp e a
    ty := b
  if name == ``routeCore_hsvT then
    return mkApp2 e (method ``RouteCoreAtXCtx.frames) (method ``RouteCoreAtXCtx.hc)
  return e

set_option maxHeartbeats 1850000
set_option maxRecDepth 100000

def routeCoreCtxAt {Γ : Type} [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] {k : ℕ}
    {val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ} (LT : RouteEntryLedgerTables X Γ k val) {d₀' : ℕ}
    (code₀' : ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).Perms ↪ Fin d₀')
    (O : RouteEntryLedgerOpen X d Cp finite LT.env code₀' Γ k val LT) (x : Input D) :
    RouteCoreCtxRS X d Cp finite LT code₀' O x :=
  by kernel_exact (routeCoreCtxRoute X d Cp finite LT code₀' O x (RouteDzImage X d Cp finite x)
    (routeDzImage_dom X d Cp finite x)
    (routeCoreRestRoute X d Cp finite LT code₀' O x (RouteDzImage X d Cp finite x) (routeDzImage_dom X d Cp finite x)
      (routeCoreOpenAt X d Cp finite LT code₀' O x)))

/-- **The leaves output the output letters of their expansions under the conditions of the frames of a context at an
entry of the route** (Section 14; `RouteCoreAtXCtx.LeafOut` at `routeCoreCtxAt`): the condition `C'` of the frames at
a tuple is that of the walk of the data of the entry at the tuple (`TDEntryTupleData.walk`, `TDWalkC'`), whose laws
give the output letters of a leaf where its condition `Qo` holds (`TDWalkLaws.leafLet`, `NodesFit.here`) on an input
with the input letters of its expansion (`LetIn`); a leaf expanding at the kept table expands alike at the table of
the route (`RouteIslandC.expandVars_table_of_kept_leaf`). -/
theorem routeCoreCtxAt_leafOut {Γ : Type} [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] {k : ℕ}
    {val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ} (LT : RouteEntryLedgerTables X Γ k val) {d₀' : ℕ}
    (code₀' : ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).Perms ↪ Fin d₀')
    (O : RouteEntryLedgerOpen X d Cp finite LT.env code₀' Γ k val LT) (x : Input D) :
    ctx_method% RouteCoreAtXCtx.LeafOut (routeCoreCtxAt X d Cp finite LT code₀' O x) := by
  intro z hz s hs E ps hE y' off ρ τ' h
  have hE' := (𝐃𝐑).expandVars_table_of_kept_leaf (routeRail X) _ s hs hE
  have hCl := rappN% routeEnv_closed [n := period] X d Cp finite x
  have hTr := rappN% routeEnv_hexp [n := period] X d Cp finite x
  have hTrans := hTr.trans hCl.choose_spec.choose_spec
  have hDom := rappN% routeDzImage_dom [n := period] X d Cp finite x z hz
  walk_leaf_at (rappN% RouteEntryLedgerOpen.tupData [E := hCl.choose,
    ps := hCl.choose_spec.choose] O x hTrans z hDom)
    s hs y' off ρ τ' h E ps hE'

/-- **The facts of the visited cores of a context at an entry of the route** (Lemmas 14.36 and 14.37):
`RouteCoreAtXCtx.coreOf` at the facts of the context (`routeCoreCtxAt`), with the island cores of the expression
(`routeEntry_coreCK`), the slices of the environment at the roots (`EvenProg.sliceELP_root`), the lengths of the
output selected words of the cores (`routeCore_hsvT` at the frames of the context, the leaves outputting the output
letters of their expansions by `routeCoreCtxAt_leafOut`), the start letter `(0, false)` at its first reader, the
input shape and the in-letter program of the shared data (`rfl`), the one input letter of an island
(`routeEntry_coreInput`) and the input letters of the reached nodes (`routeCore_hinW`). -/
def routeCoreKcAt {Γ : Type} [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] {k : ℕ}
    {val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ} (LT : RouteEntryLedgerTables X Γ k val) {d₀' : ℕ}
    (code₀' : ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).Perms ↪ Fin d₀')
    (O : RouteEntryLedgerOpen X d Cp finite LT.env code₀' Γ k val LT) (x : Input D) :
    RouteCoreKcRS X d Cp finite LT code₀' O x (routeCoreCtxAt X d Cp finite LT code₀' O x) :=
  fun y hy => by
  apply_fields (ctx_method% RouteCoreAtXCtx.coreOf (routeCoreCtxAt X d Cp finite LT code₀' O x))
    (hcores := fun _ _ _ _ hs hi => by kernel_exact (routeEntry_coreCK X d Cp finite x hs hi))
    (hslT := fun y b _ _ _ hJ => by kernel_exact (EvenProg.sliceELP_root
      (T := LT.Tb) (LB := EvenProg.scalarLedgerOps Γ k) (Gl := LT.Gl) (TL := 𝐓𝐋𝐑) (X := 𝐗𝐊𝐑)
      (letterP := CompileProg.nameLetterProgram (routeKeyData X (routeTyping X)).names)
      (letter_run := routeLetter_val 𝐂₀) (code := textLabelCode (routeTDatum X)) (act := 𝔞) (code₀ := code₀')
      (𝐂𝐑 x) (𝐏𝐑 x) y b hJ))
    (hsvT := by kernel_exact ((ctx_method% routeCore_hsvT (routeCoreCtxAt X d Cp finite LT code₀' O x))
      (routeCoreCtxAt_leafOut X d Cp finite LT code₀' O x)))
    (s₀ := ⟨𝐂₀.lo (0, false), ⟨0, routeReaders_pos X (routeML X) _⟩⟩) (hξ := by kernel_refl) (hinLP := by kernel_refl)
    (hinI := fun _ _ _ _ hs hi {_ _} hE => by kernel_exact (routeEntry_coreInput X d Cp finite x hs hi hE))
    (hinW := (ctx_method% routeCore_hinW (routeCoreCtxAt X d Cp finite LT code₀' O x))
      (hcountT := routeTD_readerCount_pos X (routeML X))
      (couponLetters := routeCouponLetters X (routeTD_readerCount_pos X (routeML X)))
      (hact1 := fun g => copySlotConj_apply_one (routeSort X)
          (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X)) g)
      (x := x)) (y := y) (hy := by kernel_exact hy)

end Route

end SymPlGH.Record.Direct
