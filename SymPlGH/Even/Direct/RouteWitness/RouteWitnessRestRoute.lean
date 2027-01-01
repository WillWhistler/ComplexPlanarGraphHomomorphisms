module

public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessOpenInRoute
public import SymPlGH.Even.Direct.Route.RouteMirrorCoupons
public import SymPlGH.Even.Direct.Route.RouteEnvExpand
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryDomOn
public import SymPlGH.Even.Direct.RouteCore.RouteCoreBaseTurns
public import SymPlGH.Even.Direct.Route.RouteInputShape
public import SymPlGH.Even.Direct.Route.RouteLeafWordsOld
public import SymPlGH.Even.Direct.Route.RouteIslandTablesL
public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessOpenRestRoute
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryZstar
public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessOpenRestH
public import SymPlGH.Even.Direct.RouteCore.RouteCoreCtxOpenRoute
public import SymPlGH.Even.Direct.Route.RouteRuleTAtRoute
public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessTSgFacts
public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessTSgRoot
public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessTSgNodes
public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessTSgOne
public import SymPlGH.Even.Direct.Route.RouteFamOwnersOpenRoute
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryLiveZ
public import SymPlGH.Even.Direct.Route.RouteTransportNodes
public import SymPlGH.Even.Direct.Route.RouteSlotWidth
public import SymPlGH.Even.Direct.Route.RouteIslandZHyps
public import SymPlGH.Even.Direct.Route.RouteTwFamilyRays
public import SymPlGH.Even.Direct.Route.RouteTopAtCodes
public import SymPlGH.Even.Direct.Route.RouteDeadClosed
public import SymPlGH.Even.Direct.Route.RouteNodeLinesP
public import SymPlGH.Even.Direct.Route.RouteNodeSortsP
public import SymPlGH.Even.Direct.Route.RouteEnvKeyWord
public import SymPlGH.Even.Direct.Route.RouteFinalLeaves
public import SymPlGH.Even.Direct.Route.RouteTextExpand
public import SymPlGH.Even.Direct.Route.RouteRuleTLaws
public import SymPlGH.Evaluation.Odd.Record.TrToksBound
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryCoreTabs
public import SymPlGH.Even.Direct.Route.RouteTrTableFacts
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryTransportAtWalk

/-!
# The rest of the inputs of the support witness at the entry of the route

See Lemmas 14.34, 14.36 and 14.37.

The premises `RouteWitnessRestR` of the support witness at an entry ledger, at the labels of the island cores of the
entry (`routeSharedKd`), a segment of the terms and the directions of the entry (`routeWitnessDirP`), are given by
`routeWitnessOpenRest_route` at the data of the entry (`routeWitnessRestR_route`); the flows of the owners are those of
the route (`routeFamOwnersOpen_route`). The remaining premises of `routeWitnessOpenRest_route` are the arguments of
`routeWitnessRestR_route`, in the order of its binders; the tables off the copy label and the transports are those of
the route (`routeFamCf_offCopy`), and the tokens and tags of the further definitions are read on the paired environment
(`routeFIToksProgram`, `routeFITagProgram`); the caps of the walk close words off the rails (`routeEntry_capsOffRailsC`).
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
open SymPlGH.Record.Direct.CompileProg (NB BB PB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (permsBits LedgerOps WEnvL wenvLBits SubAt Tok WFrame WRes wgFrBits wgRsBits
  colBits LiftSt liftStBits)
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
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000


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
local notation "CR" ξ:max => cutReadsOf (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
  (routeDeco X (p ξ)) hpos (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
  (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
  (respellState (p ξ)) (TP ξ) (ss ξ) (rd ξ)
local notation "𝐏𝐟" => routeFamPf X p hpos TP ss rd S
local notation "𝐜𝐟" => routeFamCf X p hpos S
local notation "𝐦𝐤𝐟" => routeFamMk X p
local notation "𝐓𝐦𝐟" => routeFamTm X p hpos TP ss rd S
local notation "𝐖𝐬𝐟" => routeFamWs X p hpos TP ss rd
local notation "𝐖𝐨𝐟" => routeFamWo X p hpos TP ss rd S
local notation "𝐰𝐩𝐟" => routeFamWp X p hpos TP ss rd S
local notation "𝐃₀𝐟" => routeFamD₀ X p hpos
local notation "𝐫𝐎𝐟𝐟" => fun ξ => routeFamRefOff X (p ξ) (CR ξ) (S ξ)
local notation "PCW[" p ", " S "]" =>
  compactDecoW (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts
local notation "PHI[" p ", " S "]" =>
  phiTableW (fun _ => routeRecipeDatum X p) (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts
local notation "𝐭𝐥" => routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X)
local notation "𝐥𝐨𝐓" => (routeTD X (routeTyping X)).lo
local notation "𝐮𝐧" => routeUntyped X (routeTyping X)
local notation "𝐡𝐮𝐧" => fun b => (routeUntyped_readerCount X (routeTyping X) 𝐟 𝐜 b).symm
local notation "𝐡𝐮𝐧𝐥𝐨" => routeUntyped_lo X (routeTyping X) 𝐟 𝐜 (routePerm X)
local notation "𝐡𝐜𝐔" => routeUntyped_readerCount X (routeTyping X) 𝐟 𝐜
local notation "𝐡𝐫₀" => routeTD_readerCount_lifted X (routeTyping X) 𝐟 𝐜 (routePerm X)
local notation "𝐡𝐥𝐨" => routeWord_hlo X
local notation "𝐡𝐝𝐮" => routeWord_hdual X
local notation "𝐡𝐦𝐚" => routeWord_hmate X
local notation "𝐬𝐭𝐚" ξ:max => routeStart (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (𝐏𝐟 ξ)) (𝐜𝐟 ξ)
  (𝐦𝐤𝐟 ξ) (labelDefault 𝐗 (𝐏𝐟 ξ))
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
local notation "𝐡𝐨𝐫𝐢𝐠" => fun ξ => (show ∀ (off w : ℕ) (b : Bool) (s e : ℕ) (y : Option ℕ),
    Sum.inr (w, b, s, e, y) ∈ (List.lookup off (routeOriginTable X (p ξ) hpos)).getD [] →
      (∃ e', w = (routeDeco X (p ξ)).addrOf (respellState (p ξ)) e') ∨
        ∃ t, w = (routeDeco X (p ξ)).raOf (respellState (p ξ)) t from
  fun off w b s e y h => (routeOrigins_live X (p ξ) hpos
    (finalKt (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X (p ξ)) hpos
      (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
      (respellState (p ξ))).2.2.1 off w b s e y h).elim (fun ⟨_, _, e', _, hw⟩ => Or.inl ⟨e'.1, hw⟩)
    (fun ⟨_, _, _, t, _, hw⟩ => Or.inr ⟨t, hw⟩))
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
local notation "𝐡𝐬𝐝" => routeWord_hsd X
local notation "𝐡𝐐𝐰" => fun ξ (Y : List (Fin (textLabelCount (routeTDatum X))))
  (_ : RouteDom (routeReaders X) (textLabelCode (routeTDatum X)) (fun k ρ => (𝐂.datum 𝐟 𝐜).LiftNatural
  (routeTD_laws X (routeTyping X)) (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).dim (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).σ
  ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X)
    𝐂₀).passage (routeTD_laws X (routeTyping X)))
  (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) ρ k) (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀)
    (datumExpansionAt (R := 𝐂₀.datum 𝐟 𝐜)
    𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) (routeTableSide X).table)
  (eraseDecorated (𝐏𝐟 ξ))) (𝐜𝐟 ξ) Y) => (show
  WordNodesFit (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (𝐏𝐟 ξ)) (fun _ J off =>
    StripPairW (eraseDecorated (𝐏𝐟 ξ)) (routeStripL X) J
      (DecoSel.den (typedDecoProgram (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (𝐗).letterOf 𝐭𝐥 (𝐏𝐟 ξ))
        (rwDT 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
          (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) 𝐗 𝐥𝐨𝐓 𝐮𝐧
          𝐡𝐜𝐔 (routeSlotTwistR X) (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐦𝐤𝐟 ξ) (𝐖𝐬𝐟 ξ) (𝐃₀𝐟 ξ) Y)
        (rwOr 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
          (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) 𝐗 𝐡𝐫₀
          (routeSlotTwistR X) (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐓𝐦𝐟 ξ) (𝐖𝐨𝐟 ξ) (𝐰𝐩𝐟 ξ) Y off))) 1 (𝐜𝐟 ξ) 0 from by
  kernel_exact routeStrips_stripPairW_route X (hT := (hst ξ).hT) (hprobes := (hst ξ).hprobes)
    (typed := (hst ξ).typed) (hlabels := (hst ξ).hlabels) (hLC := (hst ξ).hLC) (hs := (hst ξ).hshp) (hcups := (hst
      ξ).hcups) (hpos := hpos) (hS := (hst ξ).hS) (TP := TP ξ) (hss := (hst ξ).hss) (hrd := (hst ξ).hrd) (tl := 𝐭𝐥)
      (hdual := 𝐡𝐝𝐮) (hD := routeFamD₀_dualStarts X p hpos ξ Y
        (fun h => (pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul (𝐖𝐬𝐟 ξ) (liftLeaf (routeLiftedU 𝐂 𝐟 𝐜
          (routePerm X) 𝐂₀) (textLabelCode (routeTDatum X)) (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗
            (eraseDecorated (𝐏𝐟 ξ))) (𝐜𝐟 ξ) Y) h).left) (𝐏𝐟 ξ) 𝔞
        (routeKappaL (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (𝐏𝐟 ξ)) (𝐜𝐟 ξ) (𝐦𝐤𝐟 ξ) (𝐖𝐬𝐟 ξ) (𝐏𝐟 ξ)))
      (val := fun m => (pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul (𝐖𝐨𝐟 ξ) (liftLeaf (routeLiftedU 𝐂 𝐟
        𝐜 (routePerm X) 𝐂₀) (textLabelCode (routeTDatum X)) (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗
          (eraseDecorated (𝐏𝐟 ξ))) (𝐜𝐟 ξ) Y) m).left))
local notation "XE" => datumExpansionAt (R := 𝐂₀.datum 𝐟 𝐜) 𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X)
  (routeTableSide X).table
local notation "TT" => routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀
local notation "PTX" => typedDecoProgram (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀)
  (datumExpansionAt (R := 𝐂₀.datum 𝐟 𝐜) 𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) (routeTableSide
    X).table).letterOf 𝐭𝐥 (𝐏𝐟 ξ)
local notation "DTX" Y => rwDT 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
  (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) (datumExpansionAt (R
    := 𝐂₀.datum 𝐟 𝐜)
  𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) (routeTableSide X).table) 𝐥𝐨𝐓 𝐮𝐧
  𝐡𝐜𝐔 (routeSlotTwistR X) (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐦𝐤𝐟 ξ) (𝐖𝐬𝐟 ξ) (𝐃₀𝐟 ξ) Y
local notation "RDX" Y => RouteDom (routeReaders X) (textLabelCode (routeTDatum X)) (fun k ρ => (𝐂.datum 𝐟
  𝐜).LiftNatural (routeTD_laws X (routeTyping X))
  (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).dim (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).σ ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X)
    𝐂₀).passage (routeTD_laws X (routeTyping X)))
  (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) ρ k) (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀)
    (datumExpansionAt (R := 𝐂₀.datum 𝐟 𝐜)
    𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) (routeTableSide X).table)
  (eraseDecorated (𝐏𝐟 ξ))) (𝐜𝐟 ξ) Y
local notation "ORX" Y => rwOr 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
  (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) (datumExpansionAt (R
    := 𝐂₀.datum 𝐟 𝐜)
  𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) (routeTableSide X).table)
  𝐡𝐫₀ (routeSlotTwistR X) (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐓𝐦𝐟 ξ) (𝐖𝐨𝐟 ξ) (𝐰𝐩𝐟 ξ) Y
local notation "HCX" Y => rw_hc 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
  (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) (datumExpansionAt (R
    := 𝐂₀.datum 𝐟 𝐜)
  𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) (routeTableSide X).table) 𝐭𝐥 𝐥𝐨𝐓
  𝐮𝐧 𝐡𝐮𝐧𝐥𝐨 𝐡𝐜𝐔 (routeSlotTwistR X) (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐦𝐤𝐟 ξ) (𝐖𝐬𝐟 ξ) (𝐃₀𝐟 ξ) 𝐡𝐥𝐨 𝐡𝐝𝐮 𝐡𝐦𝐚 Y
local notation "HRX" Y => rw_hr 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
  (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) (datumExpansionAt (R
    := 𝐂₀.datum 𝐟 𝐜)
  𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) (routeTableSide X).table) 𝐭𝐥 𝐥𝐨𝐓
  𝐮𝐧 𝐡𝐮𝐧 𝐡𝐮𝐧𝐥𝐨 𝐡𝐜𝐔 (routeSlotTwistR X) (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐦𝐤𝐟 ξ) (𝐖𝐬𝐟 ξ) (𝐃₀𝐟 ξ) 𝐡𝐥𝐨 𝐡𝐝𝐮 Y
local notation "𝐈𝐁" ξ:max Y:max => routeBaseIr X (𝐏𝐟 ξ) (𝐜𝐟 ξ) (routeFamInputMerged X (p ξ) hpos (CR ξ) (S ξ)) Y
local notation "HOX" Y => tdHoutLR (R₀ := 𝐂₀.datum 𝐟 𝐜) (routeTD_laws X (routeTyping X)) (routeLiftedU 𝐂 𝐟 𝐜 (routePerm
  X) 𝐂₀) (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) 𝐮𝐧 𝐡𝐮𝐧
  𝔞 _ _ 𝐡𝐮𝐧𝐥𝐨 (routeActsOnSortsR X) (HCX Y) I 𝐂₀.lo (routeTableSide X).table (eraseDecorated (𝐏𝐟 ξ)) couponOut cl tr
    trLabel hrd couponOutL (textLabelCode (routeTDatum X))
  (datumExpansionAt (R := 𝐂₀.datum 𝐟 𝐜) 𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) (routeTableSide
    X).table).letterOf (𝐏𝐟 ξ) Dᵢ.stripL
  (routeBaseOr X (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐓𝐦𝐟 ξ) (𝐖𝐨𝐟 ξ) leafFlag Y) (𝐈𝐁 ξ Y)
local notation "ALX" Y => rwAL 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
  (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) (datumExpansionAt (R
    := 𝐂₀.datum 𝐟 𝐜)
  𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) (routeTableSide X).table) 𝐭𝐥 𝐥𝐨𝐓
  𝐮𝐧 𝐡𝐮𝐧 𝐡𝐮𝐧𝐥𝐨 (routeActsOnSortsR X) 𝐡𝐜𝐔 (routeSlotTwistR X) (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐦𝐤𝐟 ξ) (𝐖𝐬𝐟 ξ) (𝐃₀𝐟 ξ) 𝐡𝐥𝐨 𝐡𝐝𝐮 𝐡𝐦𝐚 Y
local notation "HRLX" Y => letters_den_retypeRef (datumExpansionAt (R := 𝐂₀.datum 𝐟 𝐜) 𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟)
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
  𝐡𝐮𝐧𝐥𝐨 𝐡𝐥𝐨 𝐡𝐝𝐮 𝐡𝐦𝐚
local notation "𝐈𝐫" ξ:max => routeFamIr X (p ξ) hpos (CR ξ) (S ξ) 𝐡𝐫₀
local notation "𝐇𝐨𝐮𝐭" => fun ξ Y => fun t y off ρ σ => (HOX Y) t y off ρ σ
local notation "𝐨𝐜𝐜" => fun ξ k hk => routeFam_hocc X (p ξ) hpos _ _ k hk
local notation "𝐭𝐯𝐘" => routeFam_htvY X (hrd := hrd) (M := M) (tl := 𝐭𝐥) (loT := 𝐥𝐨𝐓) (un := 𝐮𝐧) (hcount := 𝐡𝐜𝐔)
  (hreaders₀ := 𝐡𝐫₀) (Pf := 𝐏𝐟) (cf := 𝐜𝐟) (mkf := 𝐦𝐤𝐟) (Tmf := 𝐓𝐦𝐟) (Wsf := 𝐖𝐬𝐟) (Wof := 𝐖𝐨𝐟) (wpf := 𝐰𝐩𝐟) (D₀f
    := 𝐃₀𝐟) (refOff := 𝐫𝐎𝐟𝐟) (hext := 𝐡𝐞𝐱𝐭) (hdec := 𝐡𝐝𝐞𝐜) (hbase := 𝐡𝐛𝐚𝐬𝐞) (hsd := 𝐡𝐬𝐝) (htyped := 𝐡𝐭𝐲𝐩𝐞𝐝) (hfit :=
      𝐡𝐟𝐢𝐭) (hstart := 𝐡𝐬𝐭𝐚𝐫𝐭) (hEf := hEf) (hlo := 𝐡𝐥𝐨) (hdual := 𝐡𝐝𝐮)
local notation "𝐫𝐚𝐢𝐥𝐘" => routeFam_hrailY X (hrd := hrd) (M := M) (tl := 𝐭𝐥) (loT := 𝐥𝐨𝐓) (un := 𝐮𝐧) (hcount :=
  𝐡𝐜𝐔) (hreaders₀ := 𝐡𝐫₀) (Pf := 𝐏𝐟) (cf := 𝐜𝐟) (mkf := 𝐦𝐤𝐟) (Tmf := 𝐓𝐦𝐟) (Wsf := 𝐖𝐬𝐟) (Wof := 𝐖𝐨𝐟) (wpf :=
    𝐰𝐩𝐟) (D₀f := 𝐃₀𝐟) (refOff := 𝐫𝐎𝐟𝐟) (hext := 𝐡𝐞𝐱𝐭) (hdec := 𝐡𝐝𝐞𝐜) (hbase := 𝐡𝐛𝐚𝐬𝐞) (hsd := 𝐡𝐬𝐝) (htyped := 𝐡𝐭𝐲𝐩𝐞𝐝)
      (hfit := 𝐡𝐟𝐢𝐭) (hunm := 𝐡𝐮𝐧𝐦) (hzero := 𝐡𝐳𝐞𝐫𝐨) (hEf := hEf) (hlo := 𝐡𝐥𝐨) (hdual := 𝐡𝐝𝐮)
local notation "𝐟𝐢𝐭𝐘" => fun ξ => rwOracleFits_strip (C := 𝐂) (f := 𝐟) (conj := 𝐜) (s := routePerm X) (C₀ := 𝐂₀) (A :=
  routeTwist X (routeTyping X)) (act := 𝔞) (readers := routeReaders X) (hreaders := routeTD_readerCount_lifted X
    (routeTyping X) _ _ (routePerm X)) (code := textLabelCode (routeTDatum X)) (X := 𝐗) (tl := 𝐭𝐥) (loT := 𝐥𝐨𝐓) (un :=
      𝐮𝐧) (hcount := 𝐡𝐜𝐔) (hreaders₀ := 𝐡𝐫₀) (hτ := routeSlotTwistR X) (P := 𝐏𝐟 ξ) (c := 𝐜𝐟 ξ) (mk := 𝐦𝐤𝐟 ξ)
        (Tm := 𝐓𝐦𝐟 ξ) (Ws := 𝐖𝐬𝐟 ξ) (Wo := 𝐖𝐨𝐟 ξ) (wp := 𝐰𝐩𝐟 ξ) (D₀ := 𝐃₀𝐟 ξ) (stripL := routeStripL X) (hE := hEf ξ)
          (hfit := 𝐡𝐟𝐢𝐭 ξ) (Dom := fun Y => RDX Y) (hQw := 𝐡𝐐𝐰 ξ)
local notation "𝔡𝔣" => routeFamDflt X
    (Pf := 𝐏𝐟) (cf := 𝐜𝐟) (hEf := hEf) (hpos := hcount)
local notation "𝔥𝔠𝔩" => routeFam_hclosed X (hrd := hrd) (M := M) (hop := hop)
    (Pf := 𝐏𝐟) (cf := 𝐜𝐟) (hEf := hEf) (laws₀ := laws₀) (hML := hML) (hcol := hcol)
    (hmal := hmal) (hfam := hfam)
local notation "𝔥𝔡" => routeFam_hD X (hrd := hrd) (M := M)
    (Pf := 𝐏𝐟) (cf := 𝐜𝐟) (hEf := hEf) (laws₀ := laws₀) (hML := hML) (hcol := hcol)
    (hmal := hmal) (hfam := hfam)
local notation "𝔥𝔯𝔡" => routeFam_hRD X (hrd := hrd) (M := M)
    (Pf := 𝐏𝐟) (cf := 𝐜𝐟) (hEf := hEf)
local notation "𝔥𝔴𝔟" => routeFam_hwb X (Pf := 𝐏𝐟) (wpf := 𝐰𝐩𝐟) (hwp := (fun _ => rfl))
local notation "𝔥𝔴𝔫" => routeFam_hwn X (Pf := 𝐏𝐟) (wpf := 𝐰𝐩𝐟) (hwp := (fun _ => rfl))
local notation "𝔥𝔠₀" => routeFam_hcover₀ X (M := M)
    (Pf := 𝐏𝐟) (cf := 𝐜𝐟) (hEf := hEf) (wpf := 𝐰𝐩𝐟) (hwp := (fun _ => rfl)) (hML := hML)
local notation "𝔥𝔠𝔳" => routeFam_hcover X (M := M) (Pf := 𝐏𝐟) (wpf := 𝐰𝐩𝐟) (hwp := (fun _ => rfl)) (hML :=
  hML)
local notation "𝔥𝔠𝔭" => routeFam_hcoup X (M := M) (un := 𝐮𝐧) (hun := 𝐡𝐮𝐧) (hunlo := 𝐡𝐮𝐧𝐥𝐨)
    (Pf := 𝐏𝐟) (cf := 𝐜𝐟) (hEf := hEf)
    (dflt := 𝔡𝔣) (hpos := hcount) (hco := hcoK) (hocc := 𝐨𝐜𝐜)
local notation "𝐁" => routeWitnessLeafFacts X p hpos TP ss rd S hrd hrL M couponOutL carries closeL leafFlag I
  couponOut cl tr trLabel Bm Tr NT states Dᵢ coreL e₀f psf hEf hst hd' hcup couponLettersT hcoT hcoL hA1 hact htabU
  forcedT lo tp tin tout capG Q natural keeps htrans hroot hO hQs hcore hsc hnat hunt hleaf
local notation "𝕎" => routeWitnessWalks X p hpos TP ss rd S hrd hrL M hML hcol op hop couponOutL carries closeL
  leafFlag I couponOut cl tr trLabel Bm Tr NT states Dᵢ coreL e₀f psf hEf laws₀ hcount hfam hmal hcoK hst hc htm
  hsplit hlifts Xf hshapes hcapR hTin hanc hfree hd' hcup couponLettersT hcoT hcoL hA1 hact htabU forcedT lo tp tin
  tout capG Q natural keeps htrans hroot hO hQs hcore hsc hnat hunt hleaf
local notation "𝔞𝔯" => fun x => textBlockArity 𝐂 (routePerm X) 𝐂₀ (routeTD_laws X (routeTyping X))
  (RecordCodeLegs.ofSlots (𝐂.datum 𝐟 𝐜) (le_refl _) (routeTD_laws X (routeTyping X))) 𝐗 (EvenDatumCore.routeWordsC
    (routeCutsOf X)) 𝐞
  (st x)
local notation "𝕔" x => routeCast 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping
  X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _) (textLabelCode
    (𝐂.datum 𝐟 𝐜)) hrd hrL
  M 𝔱𝔰 𝐗 (SelAlg.explicit (routeTDatum X)) Finset.univ [] op hop couponOutL carries (isIslandC closeL) 𝔞𝔯 𝕎 harity x
local notation "𝔸" x => routeAL 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping X))
  𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _) (textLabelCode
    (𝐂.datum 𝐟 𝐜)) hrd hrL
  M 𝔱𝔰 𝐗 (SelAlg.explicit (routeTDatum X)) Finset.univ [] op hop couponOutL carries (isIslandC closeL) 𝔞𝔯 𝕎 harity x
local notation "ℍ" x => routeHoutL 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping
  X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _) (textLabelCode
    (𝐂.datum 𝐟 𝐜)) hrd hrL
  M 𝔱𝔰 𝐗 (SelAlg.explicit (routeTDatum X)) Finset.univ [] op hop couponOutL carries (isIslandC closeL) 𝔞𝔯 𝕎 harity x
local notation "𝕆" x => routeO 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞
  (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _) (textLabelCode (𝐂.datum
    𝐟 𝐜)) hrd hrL
  M 𝔱𝔰 𝐗 (SelAlg.explicit (routeTDatum X)) Finset.univ [] op hop couponOutL carries (isIslandC closeL) 𝔞𝔯 𝕎 harity x
local notation "𝔻" x => RouteD 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞
  (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _) (textLabelCode (𝐂.datum
    𝐟 𝐜)) hrd hrL
  M 𝔱𝔰 𝐗 (SelAlg.explicit (routeTDatum X)) Finset.univ [] op hop couponOutL carries (isIslandC closeL) 𝔞𝔯 𝕎 harity x
local notation "ℝ" x => routeWalkRoot 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X
  (routeTyping X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _)
    (textLabelCode (𝐂.datum 𝐟 𝐜)) hrd
  hrL M 𝔱𝔰 𝐗 (SelAlg.explicit (routeTDatum X)) Finset.univ [] op hop couponOutL carries (isIslandC closeL) 𝔞𝔯 𝕎 harity x
local notation "𝒱" => (routeLoopCaps 𝐂 𝐂₀ 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) (routeTwist X (routeTyping
  X)) 𝔪 𝔥𝔄₁ 𝔣₀ 𝔣₁).visibleReached (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) M
    𝔥𝔄 𝔥𝔗 (routeWordTotalLines X M hML hcol hrow)
local notation "𝕥" => fun x a => topCL (textLabelCode (𝐂.datum 𝐟 𝐜)) 𝔞 (𝕎 x).inProgram (𝕎 x).outP (𝕎 x).c
  (List.ofFn ((𝕎 x).cz ((𝕔 x) a))) 1
local notation "𝔽" => Lg.append (Ls.append Dg)
local notation "𝕃𝔸𝔹" => fun x => labelsLab W K ((𝔽).append (rootSegment (le_refl _) hqr topP 𝕥 htop dfl)) x
local notation "𝔽𝕀𝔹" => fun x => fibreDefs id (labelsRds W K ((𝔽).append (rootSegment (le_refl _) hqr topP 𝕥 htop dfl))
  x)
local notation "𝔼" => routeWalkEnvP Tb LB Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C)) dE (routeLiftedU 𝐂 𝐟
  𝐜 (routePerm X) 𝐂₀) act_e
  (InputBits D) envInP 𝐗 letterP letter_run codeE code₀
local notation "𝔈" => WEnvL Tb Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C)) dE
local notation "𝔈𝔅" => wenvLBits Tb LB Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C)) dE
local notation "𝕆𝔽" => EvenProg.envOffProgram Tb LB Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C)) dE
local notation "𝔼𝔓" => pairEnvProgram (InputBits D) 𝔈𝔅 𝔼
local notation "𝔈𝔓" => (Input D) × 𝔈
local notation "𝔈𝔓𝔅" => prodBitEncoding (InputBits D) 𝔈𝔅
local notation "𝕆𝔓" => pairProgProgram (InputBits D) 𝔈𝔅 𝕆𝔽

variable (d : ℕ) [NumberField (Fld D d)] [DecidableEq (routeLetters X).K.K] {n : ℕ}
  (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType)

attribute [local instance] Classical.propDecidable
attribute [local instance] RouteEnvTables.instΛ

attribute [local irreducible] Program.transport Program.fanout Program.comp Program.identity Program.certifyOutput
  Program.eraseSubtype
attribute [local irreducible] CExpr.PortsMoved TypedMergedL WordNodesFit RouteOwnerShapes RouteStripFits
  CExpr.CoreTablesIn fieldedCheckerboardReplayProgram Program.restrictInput respellState


/-- The tuples of the text at an input. -/
local notation "𝐓𝐔" ξ:max => RouteTuples 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (le_refl _) 𝐗 (𝕎
  ξ).ws (𝕎 ξ).hE
/-- The codes of a tuple of the text at an input. -/
local notation "𝐘𝐋" ξ:max z:max => rwY 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (le_refl _)
  (textLabelCode (routeTDatum X)) 𝐗 (𝐏𝐟 ξ) (𝐜𝐟 ξ) (hEf ξ) z
/-- The values of the decorations at the codes `Y` at an input. -/
local notation "𝐕𝐋" ξ:max Y:max => fun h => (pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul (𝐖𝐬𝐟 ξ)
  (liftLeaf TT (textLabelCode (routeTDatum X)) (EvenProg.outPC TT 𝐗 (eraseDecorated (𝐏𝐟 ξ))) (𝐜𝐟 ξ) Y) h).left
/-- The twists of the decorations at an input. -/
local notation "𝐊𝐋" ξ:max => routeKappaL TT 𝐗 (eraseDecorated (𝐏𝐟 ξ)) (𝐜𝐟 ξ) (𝐦𝐤𝐟 ξ) (𝐖𝐬𝐟 ξ) (𝐏𝐟 ξ)
/-- The relifting algebra at the codes `Y` at an input. -/
local notation "𝐀𝐋" ξ:max Y:max => rwAL 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
  (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) 𝐗 𝐭𝐥 𝐥𝐨𝐓 𝐮𝐧 𝐡𝐮𝐧
  𝐡𝐮𝐧𝐥𝐨 (routeActsOnSortsR X) 𝐡𝐜𝐔 (routeSlotTwistR X) (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐦𝐤𝐟 ξ) (𝐖𝐬𝐟 ξ) (𝐃₀𝐟 ξ) 𝐡𝐥𝐨 𝐡𝐝𝐮 𝐡𝐦𝐚 Y
/-- The typed program at an input. -/
local notation "𝐏𝐓𝐋" ξ:max => typedDecoProgram TT 𝐗.letterOf 𝐭𝐥 (𝐏𝐟 ξ)
/-- The environment of the leaves of the legs at an input, at the codes `y` and the base `bb`. -/
local notation "𝐄𝐋" ξ:max y:max bb:max => (EvenProg.envLP TbL LBL GlL TT 𝐗 letterPL letter_runL (textLabelCode
  (routeTDatum X)) 𝔞 code₀L).run ((((𝕎 ξ).c, 𝐏𝐟 ξ), y), bb)
/-- The walk facts at the environment of the leaves of the legs. -/
local notation "𝐖𝐋𝐊" => TDLegWalk TbL LBL GlL (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount
  (routeTDatum X)) TT (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) 𝐮𝐧 𝐡𝐮𝐧 𝔞
  leafRP leafOP islandColP islandTokPL carries 𝐗 (textLabelCode (routeTDatum X)) (moveRtProgram TT (routeReaders X)
  (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) 𝐮𝐧 𝐡𝐮𝐧 𝔞)
/-- The walk at the typed datum at every input. -/
local notation "𝐓𝐃𝐅" => fun ξ => routeFamLegTD 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X
  (routeTyping X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _)
  (textLabelCode (routeTDatum X)) hrd hrL M 𝐗 op hop couponOutL carries (isIslandC closeL) 𝐭𝐥 𝐥𝐨𝐓 𝐮𝐧 𝐡𝐮𝐧 𝐡𝐮𝐧𝐥𝐨
  (routeActsOnSortsR X) 𝐡𝐜𝐔 𝐡𝐫₀ (routeSlotTwistR X) 𝐏𝐟 𝐜𝐟 𝐦𝐤𝐟 𝐓𝐦𝐟 𝐖𝐬𝐟 𝐖𝐨𝐟 𝐰𝐩𝐟 𝐃₀𝐟 hEf 𝐡𝐥𝐨 𝐡𝐝𝐮 𝐡𝐦𝐚 𝐇𝐨𝐮𝐭 𝐐𝐰 𝐁 𝔡𝔣 𝐫𝐎𝐟𝐟
  𝔥𝔠𝔩 𝔥𝔡 𝔥𝔯𝔡 𝔥𝔴𝔟 𝔥𝔴𝔫 (routeReaders_pos X M) 𝐭𝐯𝐘 𝐫𝐚𝐢𝐥𝐘 𝐟𝐢𝐭𝐘 𝔥𝔠₀ 𝔥𝔠𝔳 𝔥𝔠𝔭 TbL LBL GlL leafRP leafOP islandColP
  islandTokPL (InputBits D) envInPL letterPL letter_runL code₀L CwL ewL bL henvL hact1 hact yB cB PBL KB lensL valsL
  hEB WLg ξ
/-- The segment of the word tables. -/
local notation "𝐖𝐒" => routeWordTabSegment X 𝔞𝔯 stP cutsP NTP KDP SP st mk letterCup PP MKP WP hpos₀ hMK hWP
  (routeFoldR_slots X nP) (routeFoldR_twists X nP) (routeFoldDfl X nP)
/-- The segment of the legs. -/
local notation "𝐋𝐆" => legsSeg 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ 𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X)
  _ _ (routePerm X)) (textLabelCode (routeTDatum X)) 𝐗 carries 𝔞𝔯 TbL LBL GlL 𝐮𝐧 𝐡𝐮𝐧 leafRP leafOP islandColP
  islandTokPL (InputBits D) envInPL letterPL letter_runL code₀L CwL ewL By KdL (routeFoldR X nP)
  (routeFoldR_textLabels X nP) (routeFoldR_readers X nP) (routeFoldDfl X nP) eSl (routeWordCodesProgram X KDP)
      (routeFIEnvToksP (s := routePerm X) Tb LB Gl dE act_e (InputBits D) envInP letterP letter_run codeE code₀)
/-- The segment of the last letters. -/
local notation "𝐋𝐒" => lastSeg 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ 𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X)
  _ _ (routePerm X)) (textLabelCode (routeTDatum X)) 𝐗 carries 𝔞𝔯 TbL LBL GlL 𝐮𝐧 𝐡𝐮𝐧 leafRP leafOP islandColP
  islandTokPL (InputBits D) envInPL letterPL letter_runL code₀L CwL ewL (routeFoldR X nP) (routeFoldR_readers X nP)
  (routeFoldDfl X nP) eSl (routeWordCodesProgram X KDP) (routeFIEnvToksP (s := routePerm X) Tb LB Gl dE act_e (InputBits D)
      envInP letterP letter_run codeE code₀)
/-- The directions followed by the terms. -/
local notation "𝐃𝐆" => routeFIDg X st (routeFoldR X nP) TSg M.blocks (routeFITokProgram (s := routePerm X) Tb LB Gl dE act_e
      (InputBits D) envInP letterP letter_run codeE code₀) (routeFIIsTrProgram (s := routePerm X) Tb LB Gl dE act_e
      (InputBits D) envInP letterP letter_run codeE code₀ (routeTable X (routeTyping X)).transportLabel) dirP
      (routeFoldDfl X nP)

open Lean Meta Elab Term in
/-- Read the walk parameters directly from the required root and use the generic base turn theorem. -/
elab "core_turn% " fn:ident rail:term:max tab:term:max mate:term:max act:term:max
    countT:term:max cup:term:max : term <= ty => do
  let n ← realizeGlobalConstNoOverloadWithInfo fn
  let ty ← instantiateMVars ty
  let some root := ty.find? (·.isAppOfArity ``routeCoreRootFam 75)
    | throwError "missing routeCoreRootFam in the base turn goal"
  let r := root.getAppArgs
  let pre := mkAppN (mkConst n) (r.extract 0 10)
  let sr ← synthInstance (← inferType pre).bindingDomain!
  let rail ← elabTerm rail none
  let tab ← elabTerm tab none
  let mt ← elabTerm mate none
  let args := #[sr] ++ r.extract 10 15 ++ #[rail, tab, r[15]!, r[16]!] ++ r.extract 18 27 ++
    r.extract 28 33 ++ r.extract 35 74 ++ #[mt]
  let mut app := ShareCommon.shareCommon' (mkAppN pre args)
  if n == ``routeCore_hletv then
    app := mkApp2 app (← elabTerm countT none) (← elabTerm cup none)
  let act ← elabTermEnsuringType act (← inferType app).bindingDomain!
  let mut t := ty.consumeMData
  for _ in [:(if n == ``routeCore_hletv then 3 else 6)] do
    t := t.bindingBody!.consumeMData
  let dom := t.bindingDomain!.consumeMData.appFn!
  if dom.hasLooseBVars then throwError "open domain in the base turn goal"
  app := mkApp3 app act r[74]! dom
  let hd ← forallBoundedTelescope (← inferType app).bindingDomain! (some 2) fun xs _ =>
    mkLambdaFVars xs xs[1]!
  return ShareCommon.shareCommon' (mkApp app hd)

open Lean Elab Term Meta in
/-- Reuse a parameter of the remaining walk hypotheses in the already elaborated
type of the entry constructor. The input stops immediately before its Hr argument. -/
local elab "walk_param% " fld:ident h:term:max : term => do
  let v ← elabTerm h none
  let T ← whnfR (← instantiateMVars (← inferType v))
  unless T.isForall && T.bindingName! == `Hr do
    throwError "expected an entry constructor waiting for Hr"
  let r := T.bindingDomain!.consumeMData
  let some s := r.getAppFn.constName? | throwError "expected a structure application"
  let a := r.getAppArgs
  let ci ← getConstInfo s
  let names ← forallBoundedTelescope ci.type (some a.size) fun xs _ =>
    xs.mapM fun x => x.fvarId!.getUserName
  unless names.back? == some `Wt do
    throwError "expected a walk argument at the end of {s}"
  if fld.getId == `WLg then
    let w ← mkConstWithFreshMVarLevels ``routeWitnessOpenIn_WLg
    let mut app := w
    let mut ty ← inferType w
    let mut j : Nat := 0
    repeat
      match ty with
      | .forallE n d b bi =>
        let x ← match names.idxOf? n with
        | some i => pure a[i]!
        | none =>
          if bi.isInstImplicit then synthInstance d
          else throwError "unmatched parameter {n} at {j}"
        app := mkApp app x
        ty := b.instantiate1 x
        j := j+1
        if n == `Wt then break
      | _ => break
    return ShareCommon.shareCommon' app
  let some i := names.idxOf? fld.getId | throwError "unknown parameter {fld.getId}"
  -- Keep the argument at its declared type in the entry construction.
  let pre := mkAppN r.getAppFn (a.extract 0 i)
  let t ← whnfR (← inferType pre)
  unless t.isForall && t.bindingName! == fld.getId do
    throwError "expected the {fld.getId} parameter"
  return ShareCommon.shareCommon' (← mkExpectedTypeHint a[i]! t.bindingDomain!)

/-- **The rest of the inputs of the support witness at an entry ledger** (Lemma 14.36): `routeWitnessOpenRest_routeH`
at the data of the entry, the labels of its island cores, a segment of the terms and its directions, with the flows of
the owners of the route, and the domain of its fold cut by the gate of the carried positions of the entry
(`routeEntryZstarP`), which passes the live labellings when the carried entries are at their sorts (`hsortL`,
`routeEntry_liveZ`), with the shared programs and the contexts of the island cores at the entry
(`routeCoreSharedE`, `routeCoreCtxAt`), and the rule of the transports at the bank currents of the route
(`routeRuleT_route`); the other premises of `routeWitnessOpenRest_route` are the arguments. -/
def routeWitnessRestR_route {Γ : Type} [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] {k : ℕ}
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
  routeWitnessOpenRest_routeH X
    (nodupZ := routeNames_nodup X (routeTyping X)) (rotIdxZ := routeRotIdx X (routeTyping X))
    (rotInZ := route_rot_in X (routeTyping X)) (rotOutZ := route_rot_out X (routeTyping X))
    (lineZ := routeLine X (routeTyping X))
    (ℓ₀Z := (routeDatumAt X (routeTyping X)).lo ((routeTable X (routeTyping X)).L.host, false))
    (hTCZ := routeTypedCouponsOf X (routeTyping X))
    (IZ := routeCouponImage (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)
      (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite)
      (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X (routeTyping X))
      (RingHom.id (routeLetters X).K.K) (fun _ => rfl))
    (hgoodZ := fun _ h => h) (hgateZ := fun _ _ => rfl) (hIZ := routeZ_hI X (routeTyping X))
    (hfTZ := routeTD_rangeSection X (routeTyping X)) (hfZ := routeDatum_rangeSection X (routeTyping X))
    (hcZ := routeZ_hc X) (hneZ := routeZ_hne X (routeTyping X)) (hAZ := routeZ_hA X (routeTyping X))
    (hrailZ := routeZ_hrail X (routeTyping X)) (dataZ := routeZ_data X (routeTyping X))
    (hcodeZ := routeZ_hcode X (routeTyping X)) (rotTableZ := routeZ_rotTable X (routeTyping X))
    (hdimZ := routeZ_hdim X (routeTyping X)) (hlegPZ := fun _ => Iff.rfl)
    (hB1Z := (routeTwist_laws X (routeTyping X)).one) (hredSh := LT.hred)
    (finiteZ := routeTwPlanarFamily_rays_finite X (routeTyping X) Cp finite _)
    (htopAtK := fun x a u q' v' hs ρ' => routeTopAt_run
        (Tb := LT.env.Tb) (LB := LT.env.LB) (Gl := LT.env.Gl) (envInP := routeEnvIn X d Cp finite LT.env)
        (letterP := (routeNTPrograms X).readLetter) (letter_run := readLetter_run_route X (routeNTPrograms X))
        (code₀ := code₀') (hKD := envKindsP_run (fun x => ⟨_, _, Prod.ext
        (routeEnvIn_fst X d Cp finite (LT.env) x []) rfl, rfl⟩) ((routeNTPrograms X).readLetter)
        (readLetter_run_route X (routeNTPrograms X))) (hcz := fun _ _ => rfl) (henvY := fun x y => ⟨_, _, Prod.ext
        (routeEnvIn_fst X d Cp finite (LT.env) x y) rfl, rfl⟩) (hin := fun _ => rfl) (hout := fun _ => rfl)
        (arity := fun x => textBlockArity 𝐂 (routePerm X) 𝐂₀ (routeTD_laws X (routeTyping X))
          (RecordCodeLegs.ofSlots (𝐂.datum 𝐟 𝐜) (le_refl _) (routeTD_laws X (routeTyping X))) 𝐗
          (EvenDatumCore.routeWordsC (routeCutsOf X)) 𝐞
          (respellState ((routeDesignAt X d Cp finite).replay.run x).1))
        (RW := _) (harity := walk_param% harity (routeWitnessOpenInRoute X d Cp finite LT code₀' O
          (routeDomPAt_of_dom X d Cp finite))) (KDP := _) x a hs ρ')
    (st := (fun x => respellState ((routeDesignAt X d Cp
        finite).replay.run x).1))
    (p := (fun x => ((routeDesignAt X d Cp finite).replay.run x).1))
    (hpos :=
        routeReaders_pos X (routeML X))
    (TP := fun _ => letterSrcTablePieces (transportLabel := (routeTable X
        (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
        (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne)
    (ss := routeEnvSs X d Cp finite)
    (rd := routeEnvRd
        X d Cp finite)
    (S := routeEnvS X d Cp finite)
    (hq₀ := routeTD_slotWidth_pos X (routeML X))
    (hrd :=
        readerCount_le_textLabelCount (routeTDatum X))
    (hrL := routeReaders_le_textLabelCount X)
    (M := routeML X)
    (hcol := routeML_col X)
    (hrow := routeML_row X)
    (op := (routeLabelledOp_exists X Cp finite
        (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine X) (routeML_col X) (textLabelCode
        (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))).choose)
    (hop := (routeLabelledOp_exists X Cp
        finite (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine X) (routeML_col X) (textLabelCode
        (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))).choose_spec.fst)
    (couponOutL := (couponOutLOf
        (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
        (routePerm X) (routeDatumAt X (routeTyping X))) (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _
        _ (routePerm X)) (routeUntyped X (routeTyping X)) (fun b => (routeUntyped_readerCount X (routeTyping X)
        (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) b).symm) (routeCouponImage
        (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite) (routeDatum_rangeSection X
        (routeTyping X)) (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ => rfl)) (kindCouponOut
        (routeTDatum X) (routeTD_readerCount_pos X (routeML X)))))
    (carries := routeCarry X)
    (closeL := coreCloseL
        (routeIslandKinds X))
    (leafFlag := fun l => (LT.env).leafFlagP.run l)
    (I := (routeCouponImage
        (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite) (routeDatum_rangeSection X
        (routeTyping X)) (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ => rfl)))
    (couponOut :=
        kindCouponOut (routeTDatum X) (routeTD_readerCount_pos X (routeML X)))
    (cl := stateCl (routeTD X (routeTyping
        X)) (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X))
    (tr := stateTrT (routeKeyData X
        (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X))
    (trLabel := (routeTable X
        (routeTyping X)).transportLabel)
    (htrL := rfl)
    (hleafF := fun l h => (congrFun (coreStripL_routeCoreOf X) l).trans (by
      cases hs : routeStripL X l
      · rfl
      · have h' := (O.hleafFL l).symm.trans h
        rw [leafOfCore_of_routeStripL X hs] at h'
        exact absurd h' Bool.false_ne_true))
    (Tr := routeTable X (routeTyping X))
    (states := {p' | ∃ x, p' = respellState ((routeDesignAt X d Cp finite).replay.run
        x).1})
    (Dᵢ := routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X)
        (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
        x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite))
    (coreL := fun l => decide
        (l ≠ (routeTable X (routeTyping X)).transportLabel))
    (e₀f := fun x => (routeEnv_closed X d Cp finite x).choose)
    (psf := fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose)
    (hEf := fun x => (routeEnv_closed X d Cp
        finite x).choose_spec.choose_spec)
    (laws₀ := route_laws₀ X)
    (hcount := (routeTD_readerCount_pos X (routeML X)))
    (hfam := (routeLabelledOp_exists X Cp finite (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine
        X) (routeML_col X) (textLabelCode (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum
        X))).choose_spec.snd.2)
    (hmal := (routeLabelledOp_exists X Cp finite (routeTD_couponsMem X (routeTyping X))
        (routeML X) (routeML_isLine X) (routeML_col X) (textLabelCode (routeTDatum X)) (readerCount_le_textLabelCount
        (routeTDatum X))).choose_spec.snd.1)
    (hcoK := rfl)
    (hst := routeFamStates_env X d Cp finite)
    (hc := routeEnv_hc
        X d Cp finite)
    (htm := routeWitnessOpen_htm X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
        (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping
        X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping
        X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS
        X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed X d Cp finite x).choose) (fun x =>
        (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp finite
        x).choose_spec.choose_spec))
    (hsplit := routeWitnessOpen_hsplit X (fun x => ((routeDesignAt X d Cp
        finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel :=
        (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable
        X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp
        finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite))
    (hlifts := routeWitnessOpen_hlifts X (fun
        x => ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ =>
        letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf
        (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne)
        (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp
        finite) (fun x => (routeEnv_closed X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite
        x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose_spec))
    (Xf := fun _ =>
        routeExtraction X)
    (hshapes := route_shapes_at X d Cp finite)
    (hcapR := fun ξ _ _ r _ => routeCapsRead X
        ((routeDesignAt X d Cp finite).replay.run ξ).1 r)
    (hTin := fun ξ => routeInputUnitG X _ (routeFinal_terminal X d
        Cp finite ξ) (routeFinal_probes X d Cp finite ξ) (routeFinal_typed X d Cp finite ξ) (routeFinal_ownerLabels X d
        Cp finite ξ) (routeFinal_labelComponents X d Cp finite ξ))
    (hanc := routeWitnessOpen_hanc)
    (hfree := fun {_} hT typed {_} hv {_} hr => anchorEnd_of_freeEnd_route X hT typed hv hr)
    (hd' := (routeTD X (routeTyping X)).lo_dual_datum (f
        := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
    (hcup := fun ρ a =>
        routeTypedCoupon_cup_lo (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite) ρ a)
    (couponLettersT := kindCouponOut_letters (routeTDatum X) (routeTD_readerCount_pos X (routeML X)))
    (hcoT :=
        couponOutLOf_spec _ _ _ _ _ _ _ (routeUntyped_lo X (routeTyping X) (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routePerm X)) (kindCouponOut_letters (routeTDatum X)
        (routeTD_readerCount_pos X (routeML X))))
    (hcoL := routeCouponLetters X (routeTD_readerCount_pos X (routeML X)))
    (hA1 := (routeTwist_laws X (routeTyping X)).one)
    (hact := walk_param% hact (routeWitnessOpenInRoute X d Cp finite LT code₀' O
      (routeDomPAt_of_dom X d Cp finite)))
    (htabU :=
        routeTableSide_untwisted X)
    (forcedT := fun l _ u v e he ρ hU => LiftedLetters.forcedR_typedImage
        (routeCouponImage (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite)
        (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ =>
        rfl)) (routeTD_laws X (routeTyping X)) (routeTwist X (routeTyping X)) (routeTwist_laws X (routeTyping X)).one ρ
        e hU ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
        ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
        x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).forced l u v e he))
    (tp := stateTpT (routeTD X
        (routeTyping X)) (routeCouponsAt X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf
        X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (RouteCurTD X) (routeM₀
        X))
    (tin := routeTpTD_input X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
        X).K.K))
    (tout := routeTpTD_output X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd
        (routeLetters X).K.K))
    (capG := stateCapG (routeTD X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite)
        (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (cur := RouteCurTD X) (m₀ := routeM₀ X)
        (tablePerm_dual D DL DR C X.fixed X.finite))
    (Q := RouteTransportQ X)
    (natural := natural_stateTpT (routeTD X (routeTyping X)) (routeCouponsAt X (routeTyping X))
      (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X (routeTyping X)) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (fun x hx M
        => routeTD_natural_stateTp X (routeTyping X) (routeTD_rangeSection X (routeTyping X)) (routeTD_laws X
        (routeTyping X)) (routeM₀_mem X) x hx M))
    (keeps := fun _ N g s₀ s₁ h₀ h₁ => transportKeepsS_typedCouponOut (TD
        := routeTD X (routeTyping X)) (s := tablePerm D DL DR C X.fixed X.finite) (cur := RouteCurTD X) (m₀ := routeM₀
        X) (H := routeCouponsAt X (routeTyping X)) (hTC := routeTypedCouponsOf X (routeTyping X)) (f := rangeSection
        (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)
      (routeCur_perm X (routeTyping X)) (routeCur_tr X (routeTyping X)) (routeM₀_mem X)
      (routeTD_readerCount_pos X (routeML X))
        (routeTD_currentCounts X (routeTyping X) _ _ (routeM₀_mem X)) _ N g s₀ s₁ h₀ h₁)
    (htrans := fun _ a b e he ρ hU
        i fb hpw => routeTransportNodeT X _ rfl _ _ a b e he ρ hU i fb hpw)
    (hroot := routeOpen_hroot X (st := (fun x =>
        respellState ((routeDesignAt X d Cp finite).replay.run x).1)) (p := (fun x => ((routeDesignAt X d Cp
        finite).replay.run x).1)) (hpos := routeReaders_pos X (routeML X)) (TP := fun _ => letterSrcTablePieces
        (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X
        (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (ss := routeEnvSs X
        d Cp finite) (rd := routeEnvRd X d Cp finite) (S := routeEnvS X d Cp finite) (hrd :=
        readerCount_le_textLabelCount (routeTDatum X)) (hrL := routeReaders_le_textLabelCount X) (M := routeML X)
        (carries := routeCarry X) (e₀f := fun x => (routeEnv_closed X d Cp finite x).choose) (psf := fun x =>
        (routeEnv_closed X d Cp finite x).choose_spec.choose) (hEf := fun x => (routeEnv_closed X d Cp finite
        x).choose_spec.choose_spec) (hcount := (routeTD_readerCount_pos X (routeML X))) (hst := routeFamStates_env X d
        Cp finite) (hc := routeEnv_hc X d Cp finite) (htm := routeWitnessOpen_htm X (fun x => ((routeDesignAt X d Cp
        finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel :=
        (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable
        X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp
        finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed X d Cp finite
        x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp
        finite x).choose_spec.choose_spec)) (hsplit := routeWitnessOpen_hsplit X (fun x => ((routeDesignAt X d Cp
        finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel :=
        (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable
        X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp
        finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite)) (hlifts := routeWitnessOpen_hlifts X (fun
        x => ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ =>
        letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf
        (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne)
        (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp
        finite) (fun x => (routeEnv_closed X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite
        x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose_spec)) (Xf := fun _ =>
        routeExtraction X) (hshapes := route_shapes_at X d Cp finite) (hcapR := fun ξ _ _ r _ => routeCapsRead X
        ((routeDesignAt X d Cp finite).replay.run ξ).1 r) (hTin := fun ξ => routeInputUnitG X _ (routeFinal_terminal X d
        Cp finite ξ) (routeFinal_probes X d Cp finite ξ) (routeFinal_typed X d Cp finite ξ) (routeFinal_ownerLabels X d
        Cp finite ξ) (routeFinal_labelComponents X d Cp finite ξ)) (hanc := routeWitnessOpen_hanc) (hfree := fun {_} hT
          typed {_} hv {_} hr => anchorEnd_of_freeEnd_route X hT typed hv hr) (tp := stateTpT (routeTD X (routeTyping
          X))
        (routeCouponsAt X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X (routeTyping
        X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (RouteCurTD X) (routeM₀ X)) (Q :=
        RouteTransportQ X) (natural := natural_stateTpT (routeTD X (routeTyping X)) (routeCouponsAt X (routeTyping X))
      (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X (routeTyping X)) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (fun x hx M => routeTD_natural_stateTp X (routeTyping X)
        (routeTD_rangeSection X (routeTyping X)) (routeTD_laws X (routeTyping X)) (routeM₀_mem X) x hx M)))
    (hO :=
        routeWitnessOpen_hO X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X))
        (fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf :=
        routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide
        X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite)
        (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed X d Cp finite x).choose) (fun x =>
        (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp finite
        x).choose_spec.choose_spec))
    (hQs := routeWitnessOpen_hQs X (fun x => ((routeDesignAt X d Cp finite).replay.run
        x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X
        (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
        (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp
        finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed X d Cp finite
        x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp
        finite x).choose_spec.choose_spec) (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X)
        (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d
        Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite))
        (routeIslandCReplayOld_stripL X))
    (hcore := fun ξ => routeEntry_coreTablesIn X (routeFinal_terminal X d Cp
        finite ξ) (route_shapes_at X d Cp finite ξ) _ _)
    (hsc := fun _ h => routeStripL_ne_transport X h)
    (hnat := fun _
        => routeLeaf_hnat (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
        X).K.K) (routePerm X) (routeTD_laws X (routeTyping X)) (routeDatumAt X (routeTyping X)) (routeTwist X
        (routeTyping X)) (routeRail X) (routeTableSide X).table (tablePerm_dual D DL DR C X.fixed X.finite)
        (routeTwist_laws X (routeTyping X)).one (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X
        (routeTyping X)) (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld
        X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
        x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).forced _)
    (hunt := fun _
        => routeLeaf_hunt (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
        X).K.K) (routePerm X) (routeDatumAt X (routeTyping X)) (routeRail X) (routeTableSide X).table (tablePerm_dual D
        DL DR C X.fixed X.finite) (routeTableSide_untwisted X) _)
    (hleaf := routeWitnessOpen_hleaf X (fun x =>
        ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces
        (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X
        (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp
        finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (routeEnv_hc X d
        Cp finite))
    (harity := walk_param% harity (routeWitnessOpenInRoute X d Cp finite LT code₀' O
      (routeDomPAt_of_dom X d Cp finite)))
    (WL := routeWL X)
    (hsize := routeML_size_pos X)
    (lawsE := (LT.env).lawsE)
    (ME :=
        (LT.env).ME)
    (hsizeE := (LT.env).hsizeE)
    (Λ := (LT.env).Λ)
    (instΛ := (LT.env).instΛ)
    (val := (LT.env).val)
    (LB := (LT.env).LB)
    (Gl := (LT.env).Gl)
    (act_e :=
        copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X)))
    (letterP := (routeNTPrograms X).readLetter)
    (letter_run :=
        readLetter_run_route X (routeNTPrograms X))
    (d₀ := d₀')
    (code₀ :=
        code₀')
    (henv := walk_param% henv (routeWitnessOpenInRoute X d Cp finite LT code₀' O
      (routeDomPAt_of_dom X d Cp finite)))
    (h₀ := walk_param% h₀ (routeWitnessOpenInRoute X d Cp finite LT code₀' O
      (routeDomPAt_of_dom X d Cp finite)))
    (islandTokProgram := routeIslandTokP X code₀')
    (hisl := routeIslandTokP_tokens X code₀')
    (topP := routeFItopP
        X ((liftKindsProgram (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd
        (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))) ((routeDatumAt X (routeTyping
        X)).routeExpansion (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routeRail X)
        (routeTableSide X).table) ((routeNTPrograms X).readLetter) (readLetter_run_route X (routeNTPrograms X))).comp
        (envTokensWordsProgram (routeEnvIn X d Cp finite (LT.env)))) (LT.env).Tb (LT.env).LB (LT.env).Gl (routeEnvIn X d Cp
        finite (LT.env)) ((routeNTPrograms X).readLetter) (readLetter_run_route X (routeNTPrograms X)) code₀')
    (htop := walk_param% htop (routeWitnessOpenInRoute X d Cp finite LT code₀' O
      (routeDomPAt_of_dom X d Cp finite)))
    (couponLetters := routeCouponLetters X
        (routeTD_readerCount_pos X (routeML X)))
    (couponOutLM := mirrorExtSel (routeRd X) (routeReaders_pos X (routeML X)) (couponOutLOf (routeLiftedU
        (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X)
        (routeDatumAt X (routeTyping X))) (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm
        X)) (routeUntyped X (routeTyping X)) (fun b => (routeUntyped_readerCount X (routeTyping X) (rangeSection
        (routeLetters X).K) (starRingEnd (routeLetters X).K.K) b).symm) (routeCouponImage (routeTypedCouponsOf X
        (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite) (routeDatum_rangeSection X (routeTyping X))
        (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ => rfl)) (kindCouponOut (routeTDatum X)
        (routeTD_readerCount_pos X (routeML X)))))
    (hco := fun ρ k g tu => mirrorExtSel_embedIdx (routeRd X) (routeReaders_pos X (routeML X)) _ ρ k g tu)
    (φK := RingHom.id _)
    (hφ := fun _ => rfl)
    (hexp := walk_param% hexp (routeWitnessOpenInRoute X d Cp finite LT code₀' O
      (routeDomPAt_of_dom X d Cp finite)))
    (nP := routeWitnessNP X d Cp
        finite LT.Pt)
    (ΛL := ScalarLedger Γ k)
    (stP := routeTextStProgram X d Cp finite)
    (cutsP := routeCutsP X d Cp finite)
    (NTP := routeNTPrograms X)
    (SP := routeTextS X d Cp finite)
    (mk := routeFamMk X (fun x => ((routeDesignAt X d
        Cp finite).replay.run x).1))
    (letterCup := routeLetterCup X)
    (PP := routeTextPP X d Cp finite LT.env)
    (MKP :=
        routeTypingMarksFamilyProgram (routeNTPrograms X) (routeEnvQ X) (routeEx X) (routeNTPrograms X).readLetter
        (readLetter_run_route X (routeNTPrograms X)) (routeEnvO X) (routeEnvLegsRP X) (routeEnvNslProgram X) (routeEnvTtProgram X)
        (routeEnvTbProgram X) (routeNTPrograms X).listOne (InputBits D) (routeEnvStProgram X d Cp finite) (routeEnvCE X d Cp
        finite).1 (routeEnvCE X d Cp finite).2)
    (WP := routeTextWP X d Cp finite)
    (hpos₀ := routeReaders_pos X (routeML
        X))
    (hMK := routeEnv_hMK X d Cp finite)
    (hWP := routeTextWP_run X d Cp finite)
    (KDP := (liftKindsProgram
        (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
        (routePerm X) (routeDatumAt X (routeTyping X))) ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection
        (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) ((routeNTPrograms
        X).readLetter) (readLetter_run_route X (routeNTPrograms X))).comp (envTokensWordsProgram (routeEnvIn X d Cp finite
        LT.env)))
    (valL := val)
    (TbL := LT.Tb)
    (LBL := EvenProg.scalarLedgerOps Γ k)
    (GlL := LT.Gl)
    (islandTokPL := routeIslandTokP X code₀')
    (envInPL := routeEnvIn X d Cp finite LT.env)
    (letterPL := (routeNTPrograms X).readLetter)
    (letter_runL :=
        readLetter_run_route X (routeNTPrograms X))
    (code₀L := code₀')
    (eSl := finTypeBits _)
    (hact1 := walk_param% hact1 (routeWitnessOpenInRoute X d Cp finite LT code₀' O
      (routeDomPAt_of_dom X d Cp finite)))
    (hcodes := walk_param% hcodes (routeWitnessOpenInRoute X d Cp finite LT code₀' O
      (routeDomPAt_of_dom X d Cp finite)))
    (bL := walk_param% bL (routeWitnessOpenInRoute X d Cp finite LT code₀' O
      (routeDomPAt_of_dom X d Cp finite)))
    (henvL := walk_param% henvL (routeWitnessOpenInRoute X d Cp finite LT code₀' O
      (routeDomPAt_of_dom X d Cp finite)))
    (yB := fun _ _ => [])
    (cB := fun _ _ => LT.c₀)
    (PBL := fun ξ _ =>
        (typedDecoProgram (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd
        (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))) (routeEx X).letterOf (routeTypedLetter
        (routeKeyData X (routeTyping X)).names (routePerm X)) (routeFamPf X (fun x => ((routeDesignAt X d Cp
        finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel :=
        (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable
        X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp
        finite) (routeEnvS X d Cp finite) ξ)))
    (KB := fun _ _ => LT.Ks)
    (lensL := fun ξ _ => CompileProg.lensOf (typedDecoProgram
        (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
        (routePerm X) (routeDatumAt X (routeTyping X))) (routeEx X).letterOf (routeTypedLetter (routeKeyData X
        (routeTyping X)).names (routePerm X)) (routeFamPf X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
        (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping
        X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping
        X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS
        X d Cp finite) ξ)))
    (valsL := fun ξ z => typedDecoVals (fun h => (pairValue (routeSlotTwistR X).act
        (routeSlotTwistR X).mul (routeFamWs X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
        (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping
        X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping
        X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) ξ)
        (liftLeaf (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
        X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))) (textLabelCode (routeTDatum X)) (EvenProg.outPC
        (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
        (routePerm X) (routeDatumAt X (routeTyping X))) (routeEx X) (eraseDecorated (routeFamPf X (fun x =>
        ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces
        (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X
        (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp
        finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) ξ))) (routeFamCf X (fun x => ((routeDesignAt X d Cp
        finite).replay.run x).1) (routeReaders_pos X (routeML X)) (routeEnvS X d Cp finite) ξ) (rwY (routeTD X
        (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X)
        (routeTD_laws X (routeTyping X)) (routeDatumAt X (routeTyping X)) (le_refl _) (textLabelCode (routeTDatum X))
        (routeEx X) (routeFamPf X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML
        X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf :=
        routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide
        X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) ξ) (routeFamCf X
        (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X)) (routeEnvS X d Cp
        finite) ξ) (routeEnv_closed X d Cp finite ξ).choose_spec.choose_spec z)) h).left) (routeFamPf X (fun x =>
        ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces
        (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X
        (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp
        finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) ξ) (copySlotConj (routeSort X)
        (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X))) (routeKappaL (routeLiftedU (routeTD
        X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X)
        (routeDatumAt X (routeTyping X))) (routeEx X) (eraseDecorated (routeFamPf X (fun x => ((routeDesignAt X d Cp
        finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel :=
        (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable
        X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp
        finite) (routeEnvS X d Cp finite) ξ)) (routeFamCf X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
        (routeReaders_pos X (routeML X)) (routeEnvS X d Cp finite) ξ) (routeFamMk X (fun x => ((routeDesignAt X d Cp
        finite).replay.run x).1) ξ) (routeFamWs X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
        (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping
        X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping
        X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) ξ)
        (routeFamPf X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _
        => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf
        (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne)
        (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) ξ)))
    (hEB := walk_param% hEB (routeWitnessOpenInRoute X d Cp finite LT code₀' O
      (routeDomPAt_of_dom X d Cp finite)))
    (leafRP := O.legLeafRP)
    (leafOP := O.legLeafOP)
    (islandColP := O.legIslandColProgram)
    (CwL := O.legCw)
    (ewL := O.legEw)
    (By := routeLegBy X)
    (KdL := routeLegBy X)
    (hML
        := routeML_isLine X)
    (NT
        := (routeTableSide X).NT)
    (lo
        := stateLoT (routeTD X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite))
    (Tb
        := (LT.env).Tb)
    (envInP
        := routeEnvIn X d Cp finite (LT.env))
    (Kd := routeSharedKd X d Cp finite LT code₀' O) (TSg₀ := TSg) (dirP := routeWitnessDirP X d Cp finite LT code₀' O)
    (hown := routeFamOwnersOpen_route X d Cp finite (routeReaders_pos X (routeML X))
      (readerCount_le_textLabelCount (routeTDatum X)) (routeML X) (fun _ => routeExtraction X))
    (copyL := (routeTable X (routeTyping X)).L.copy)
    (hcopy := fun x => routeFamCf_offCopy X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
      (routeReaders_pos X (routeML X)) (routeEnvS X d Cp finite) x (routeFamStates_env X d Cp finite x).hT
      (routeFamStates_env X d Cp finite x).typed (route_shapes_at X d Cp finite x))
    (htab := fun _ _ _ _ hc _ => by simpa using hc)
    (toksP := routeFIToksProgram (LT.env).Tb (LT.env).LB (LT.env).Gl (textLabelCount (routeTDatum X)) (InputBits D))
    (tagP := routeFITagProgram (LT.env).Tb (LT.env).LB (LT.env).Gl (textLabelCount (routeTDatum X)) (InputBits D))
    (htagE := fun x t => routeFITagProgram_run (LT.env).Tb (LT.env).LB (LT.env).Gl
      (textLabelCount (routeTDatum X))
      (copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X)))
      (InputBits D) (routeEnvIn X d Cp finite LT.env) (routeNTPrograms X).readLetter
      (readLetter_run_route X (routeNTPrograms X)) (textLabelCode (routeTDatum X)) code₀' x t)
    (hcapOff := fun ξ => routeEntry_capsOffRailsC X d Cp finite ξ)
    (letterZ := (routeNTPrograms X).readLetter) (letterZ_run := readLetter_run_route X (routeNTPrograms X))
    (ctZ := routeEntryCtP X d Cp finite (LT.env)) (sdZ := routeEntrySdP X d Cp finite)
    (labZ := routeEntryLabP X d Cp finite)
    (domP := (textFrameP (routeTD_laws X (routeTyping X))
        (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
        (routePerm X) (routeDatumAt X (routeTyping X))) (routeML X) ((routeDatumAt X (routeTyping X)).routeExpansion
        (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table)
        ((routeNTPrograms X).readLetter) (readLetter_run_route X (routeNTPrograms X)) (le_refl _) (routeMat
        (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
        (routeTwist X (routeTyping X)) (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X))
        ⟨0, routeTD_slotWidth_pos X (routeML X)⟩ ((routeLabelledOp_exists X Cp finite (routeTD_couponsMem X (routeTyping
        X)) (routeML X) (routeML_isLine X) (routeML_col X) (textLabelCode (routeTDatum X))
        (readerCount_le_textLabelCount (routeTDatum X))).choose)).comp (envTokensWordsProgram (routeEnvIn X d Cp finite
        (LT.env))))
    (hdomFor := fun x => routeD_frameFor_env (walk_param% henv (routeWitnessOpenInRoute X d Cp finite LT code₀' O
        (routeDomPAt_of_dom X d Cp finite))) _
        (fun ξ => rwD_frameFor (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routePerm X) (routeTD_laws X (routeTyping X)) (routeDatumAt X (routeTyping
        X)) (routeTwist X (routeTyping X)) (copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X)
        (routeCodes X) (routeSort_full X))) (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _
        (routePerm X)) (le_refl _) (routeML X) ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection
        (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) ((routeNTPrograms
        X).readLetter) (readLetter_run_route X (routeNTPrograms X)) (routeSlotTwistR X) ⟨0, routeTD_slotWidth_pos X
        (routeML X)⟩ ((routeLabelledOp_exists X Cp finite (routeTD_couponsMem X (routeTyping X)) (routeML X)
        (routeML_isLine X) (routeML_col X) (textLabelCode (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum
        X))).choose) (routeFamPf X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X
        (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel)
        (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
        (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite)
        ξ) (routeFamCf X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X))
        (routeEnvS X d Cp finite) ξ) ((fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose_spec) ξ)
        (routeTD_slotWidth_pos X (routeML X)) ((routeLabelledOp_exists X Cp finite (routeTD_couponsMem X (routeTyping
        X)) (routeML X) (routeML_isLine X) (routeML_col X) (textLabelCode (routeTDatum X))
        (readerCount_le_textLabelCount (routeTDatum X))).choose_spec.snd.1) (routeFrame_hG X (routeML X) (textLabelCode
        (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X)) ((routeLabelledOp_exists X Cp finite
        (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine X) (routeML_col X) (textLabelCode
        (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))).choose_spec.snd.2) (route_laws₀ X))
        (routeFrame_hS X (routeML X) (textLabelCode (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))
        ((routeLabelledOp_exists X Cp finite (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine X)
        (routeML_col X) (textLabelCode (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum
        X))).choose_spec.snd.2) (routeML_isLine X) (routeML_col X))) x)
    (fbZ := ⟨0, routeTD_slotWidth_pos X (routeML X)⟩)
    (h2Z := routeTD_two_le_slotWidth X)
    (hctZ := routeEntryCtP_run X d Cp finite (LT.env))
    (hmkZ := fun x => by
      rw [routeEntrySdP_run X d Cp finite x]
      exact routeFam_hmk X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X))
        (fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel)
          (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
          (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite)
        (routeFamStates_env X d Cp finite) x)
    (hliveZ := by kernel_exact routeEntry_liveZ X d Cp finite (LT.env) hsortL)
    (htabT := fun u v e he => by
      obtain ⟨Y, N, hu, -⟩ := routeTableSide_transportTableRead X u v e he
      exact ⟨Y, N, hu⟩)
    (toksLs := routeFIEnvToksP (s := routePerm X) (LT.env).Tb (LT.env).LB (LT.env).Gl (textLabelCount (routeTDatum X))
      (copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X)))
      (InputBits D) (routeEnvIn X d Cp finite (LT.env)) (routeNTPrograms X).readLetter
      (readLetter_run_route X (routeNTPrograms X)) (textLabelCode (routeTDatum X)) code₀')
    (htoksE := by
      kernel_exact routeFIToksProgram_run (LT.env).Tb (LT.env).LB (LT.env).Gl (textLabelCount (routeTDatum X))
        (copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X)))
        (InputBits D) (routeEnvIn X d Cp finite (LT.env)) (routeNTPrograms X).readLetter
        (readLetter_run_route X (routeNTPrograms X)) (textLabelCode (routeTDatum X)) code₀'
        (walk_param% henv (routeWitnessOpenInRoute X d Cp finite LT code₀' O
          (routeDomPAt_of_dom X d Cp finite))))
    (htoksLs := fun x => routeFIEnvToksProgram_length (LT.env).Tb (LT.env).LB (LT.env).Gl (textLabelCount (routeTDatum X))
      (copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X)))
      (InputBits D) (routeEnvIn X d Cp finite (LT.env)) (routeNTPrograms X).readLetter
      (readLetter_run_route X (routeNTPrograms X)) (textLabelCode (routeTDatum X)) code₀'
      (fun x => ⟨_, _, Prod.ext (routeEnvIn_fst X d Cp finite (LT.env) x []) rfl, rfl⟩) x)
    (toksL := routeFIEnvToksP (s := routePerm X) (LT.env).Tb (LT.env).LB (LT.env).Gl (textLabelCount (routeTDatum X))
      (copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X)))
      (InputBits D) (routeEnvIn X d Cp finite (LT.env)) (routeNTPrograms X).readLetter (readLetter_run_route X
      (routeNTPrograms X)) (textLabelCode (routeTDatum X)) code₀')
    (htoks := fun x => routeFIEnvToksProgram_length (LT.env).Tb (LT.env).LB (LT.env).Gl (textLabelCount (routeTDatum X))
      (copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X)))
      (InputBits D) (routeEnvIn X d Cp finite (LT.env)) (routeNTPrograms X).readLetter (readLetter_run_route X
      (routeNTPrograms X)) (textLabelCode (routeTDatum X)) code₀' (fun x => ⟨_, _, Prod.ext (routeEnvIn_fst X d Cp
      finite (LT.env) x []) rfl, rfl⟩) x)
    (hByE := rfl)
    (hKdE := rfl)
    (nb := (routeML X).blocks)
    (cnt := shapeCount (routeReaders X) (textLabelCount (routeTDatum X)) (CoreShape.closure 1 : CoreShape
      ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
      ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).leafNVR (routeRail X) +
      (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
      ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).turnKR (routeRail X) *
      (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
      ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).leafNWR (routeRail X) +
      (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
      ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).turnKR (routeRail X) + 1)
      ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
      ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).leafKOR (routeRail X))))
    (tokP := routeFITokProgram (s := routePerm X) (LT.env).Tb (LT.env).LB (LT.env).Gl (textLabelCount (routeTDatum X))
      (copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X)))
      (InputBits D) (routeEnvIn X d Cp finite (LT.env)) (routeNTPrograms X).readLetter (readLetter_run_route X
      (routeNTPrograms X)) (textLabelCode (routeTDatum X)) code₀')
    (codesP := routeWordCodesProgram X ((liftKindsProgram (routeLiftedU (routeTD X (routeTyping X))
      (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X
      (routeTyping X))) ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) ((routeNTPrograms X).readLetter)
      (readLetter_run_route X (routeNTPrograms X))).comp (envTokensWordsProgram (routeEnvIn X d Cp finite LT.env))))
    (locLP := routeLocLP (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
    (stripLP := routeStripLP (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
    (leafLP := LT.leafFlagP)
    (ρ₀S := 1)
    (σ₀S := 1)
    (islCP := routeIslOccP LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR
      C)) (textLabelCount (routeTDatum X)) (EvenProg.leafTestTokProgram code₀' (routeLocLP (routeTable X (routeTyping X))
      (routeTable X (routeTyping X)).islandLabel) (routeStripLP (routeTable X (routeTyping X)) (routeTable X
      (routeTyping X)).islandLabel) LT.leafFlagP) (routeCarry X))
    (eΞ := (finTypeBits (CoreShape ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X)
      (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d
      Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).leafNVR
      (routeRail X) + (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X)
      (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).turnKR (routeRail X) *
      (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
      ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).leafNWR (routeRail X) +
      (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
      ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).turnKR (routeRail X) + 1)
      ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
      ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).leafKOR (routeRail X)))))
    (ξS := CoreShape.closure 1)
    (turnLP := routeSharedTurnLP X d Cp finite LT)
    (hdd := routeDeadAt X d Cp finite)
    (frP := routeFIFrameProgram (LT.env).Tb (LT.env).LB (LT.env).Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))
      (textLabelCount (routeTDatum X)) (InputBits D) (routeIslandTokP X code₀') (routeCarry X) 1 1)
    (descsP := routeFIDescsProgram (LT.env).Tb (LT.env).LB (LT.env).Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))
      (textLabelCount (routeTDatum X)) (InputBits D) code₀' (routeIslandTokP X code₀') (routeCarry X) (routeLocLP
      (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeStripLP (routeTable X
      (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) LT.leafFlagP 1 1 (routeIslOccP LT.Tb
      (EvenProg.scalarLedgerOps Γ k) LT.Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount
      (routeTDatum X)) (EvenProg.leafTestTokProgram code₀' (routeLocLP (routeTable X (routeTyping X)) (routeTable X
      (routeTyping X)).islandLabel) (routeStripLP (routeTable X (routeTyping X)) (routeTable X (routeTyping
      X)).islandLabel) LT.leafFlagP) (routeCarry X)) (finTypeBits (CoreShape ((routeIslandCReplayOld X (routeTwist_laws
      X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
      (fun x => (routeFinal_terminal X d Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite)
      (route_shapes_at X d Cp finite)).leafNVR (routeRail X) + (routeIslandCReplayOld X (routeTwist_laws X (routeTyping
      X)).one (routeML X) (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x =>
      (routeFinal_terminal X d Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp
      finite)).turnKR (routeRail X) * (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X)
      (routeML_lineOld X) (fun x =>
      ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).leafNWR (routeRail X) +
      (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
      ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).turnKR (routeRail X) + 1)
      ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
      ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).leafKOR (routeRail X))))
      (CoreShape.closure 1) (sigWordBound (𝐂₀.datum 𝐟 𝐜).signature + 2) (routeSharedTurnLP X d Cp finite LT))
    (trProgram := routeFITrP (LT.env).Tb (LT.env).LB (LT.env).Gl (textLabelCount (routeTDatum X)) (InputBits D) (routeTable X
      (routeTyping X)).transportLabel)
    (enc := Fin.castLE ((Nat.succ_le_succ (Nat.le_add_right _ _)).trans (routeFoldR_extra X (routeWitnessNP X d Cp
      finite LT.Pt))))
    (WLg := walk_param% WLg (routeWitnessOpenInRoute X d Cp finite LT code₀' O
      (routeDomPAt_of_dom X d Cp finite)))
    (hCouponK := rfl)
    (hPf := routeTextPP_run X d Cp finite LT.env)
    (hmk := fun _ => rfl)
    (hWs := fun _ => rfl)
    (hstP := walk_param% hstP (routeWitnessOpenInRoute X d Cp finite LT code₀' O
      (routeDomPAt_of_dom X d Cp finite)))
    (hcutsP := routeCutsP_run X d Cp finite)
    (hb := le_max_left _ _)
    (Hc := routeTypedCouponsOf X (routeTyping X))
    (henc := Fin.castLE_injective _)
    (PtC := LT.Pt)
    (outLeftBK := coreDirOutLeft LT.Pt)
    (dcodeK := fun i => Fin.castLE (lt_of_shapeCap_le (routeCoreSharedE X d Cp finite LT code₀' O).hcap) i.castSucc)
    (Wt := walk_param% Wt (routeWitnessOpenInRoute X d Cp finite LT code₀' O
      (routeDomPAt_of_dom X d Cp finite)))
    (hclT := fun Y N => routeLifted_σ_stateCl_trW (hm₀ := routeM₀_mem X) (Y := Y) (N := N) ..)
    (R := routeWitnessTSgRoot X d Cp finite LT code₀' O (routeWitnessTSgNodes X d Cp finite LT code₀' O
      (routeWitnessTSgTurnsRoute X d Cp finite LT code₀' O)))
    (hstpR := fun _ => rfl)
    (hmkpR := fun _ => rfl)
    (hmk2R := fun _ => rfl)
    (hcutsR := fun x => routeCutsOf_respell X (routeFinal_terminal X d Cp finite x) (routeFinal_probes X d Cp finite x))
    (hLR := fun x => routeFinal_leafHistory X d Cp finite x)
    (hSR := fun x => routeEnvS_eq_routeKeyWord X d Cp finite x (routeFamStates_env X d Cp finite x).hT
      (routeFamStates_env X d Cp finite x).hprobes (routeFamStates_env X d Cp finite x).typed
      (routeFamStates_env X d Cp finite x).hlabels)
    (hcodesW := walk_param% hcodes (routeWitnessOpenInRoute X d Cp finite LT code₀' O
      (routeDomPAt_of_dom X d Cp finite)))
    (Sh := routeCoreSharedE X d Cp finite LT code₀' O)
    (Cx := fun x => routeCoreCtxAt X d Cp finite LT code₀' O x)
    (Kc := fun x => routeCoreKcAt X d Cp finite LT code₀' O x)
    (hInLP := rfl) (hξ := rfl) (hstL := coreStripL_routeCoreOf X) (hZ := routeOldLeafWords_old X) (MLr := routeMLs X)
    (hcntξ := rfl) (hρ₀S := rfl) (hσ₀S := rfl) (hlocS := rfl) (hstripS := rfl) (hleafS := rfl) (hislCP := rfl)
    (couponLettersₘ := mirrorExtSel_letters (routeRd X) (routeReaders_pos X (routeML X)) _
      (routeCouponLetters X (routeTD_readerCount_pos X (routeML X))))
    (hgRₘ := fun a Q => RouteIslandC.mGate_hgR _ a Q)
    (Tab_K := fun _ _ _ _ _ _ => LT.Tb) (Rd_K := fun _ _ _ _ _ _ => LT.Rd)
    (hreadT_K := fun _ _ _ _ _ _ => LT.hreadRows)
    (hturns_K := fun x _ _ _ _ _ z _ => routeCoreBase_turnsR X d Cp finite LT code₀' O x z)
    (hroot₀_K := fun x _ _ _ _ _ => ⟨_, _, (routeEnv_closed X d Cp finite x).choose_spec.choose_spec⟩)
    (hnlR := (routeWitnessTSgTurnsRoute X d Cp finite LT code₀' O).hnl)
    (hflR := fun x z hY hZ => (O.hrootInL x ((routeEnv_hexp X d Cp finite x).trans
      (routeEnv_closed X d Cp finite x).choose_spec.choose_spec) _ (routeDomPAt_run_of_dom X d Cp finite x _ hY)
      (by rw [hgate]; exact hZ)).hflIn)
    (hcR_K := fun x _ _ _ _ _ => by
      exact core_turn% routeCore_hcR (routeRail X) ((routeTableSide X).table)
        (tablePerm_dual D DL DR C X.fixed X.finite)
        (fun g => copySlotConj_apply_one (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
          (routeSort_full X)) g)
        (routeTD_readerCount_pos X (routeML X))
        (routeCouponLetters X (routeTD_readerCount_pos X (routeML X))))
    (hTv_K := fun x _ _ _ _ _ => by
      exact core_turn% routeCore_hTv (routeRail X) ((routeTableSide X).table)
        (tablePerm_dual D DL DR C X.fixed X.finite)
        (fun g => copySlotConj_apply_one (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
          (routeSort_full X)) g)
        (routeTD_readerCount_pos X (routeML X))
        (routeCouponLetters X (routeTD_readerCount_pos X (routeML X))))
    (hletv_K := fun x _ _ _ _ _ => by
      exact core_turn% routeCore_hletv (routeRail X) ((routeTableSide X).table)
        (tablePerm_dual D DL DR C X.fixed X.finite)
        (fun g => copySlotConj_apply_one (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
          (routeSort_full X)) g)
        (routeTD_readerCount_pos X (routeML X))
        (routeCouponLetters X (routeTD_readerCount_pos X (routeML X))))
    (valsZ_K := fun x _ _ _ _ _ z => typedDecoVals (fun h => (pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul
      (routeFamWs X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ =>
      (letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf
      (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne))
      (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) x) (liftLeaf (routeLiftedU (routeTD X (routeTyping X))
      (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping
        X)))
      (textLabelCode (routeTDatum X)) (EvenProg.outPC (routeLiftedU (routeTD X (routeTyping X)) (rangeSection
      (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))) (routeEx X)
      (eraseDecorated (routeFamPf X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X
        (routeML
      X)) (fun _ => (letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf :=
      routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide
      X).NT.listOne)) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) x))) (routeFamCf X
      (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X)) (routeEnvS X d Cp
        finite)
      x) (List.ofFn z)) h).left) (routeFamPf X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
        (routeReaders_pos
      X (routeML X)) (fun _ => (letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel)
      (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide
      X).NT.listOne)) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) x) (copySlotConj
      (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X))) (routeKappaL
      (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
      (routePerm X) (routeDatumAt X (routeTyping X))) (routeEx X) (eraseDecorated (routeFamPf X (fun x =>
        ((routeDesignAt
      X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ => (letterSrcTablePieces (transportLabel
        :=
      (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
      (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne)) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp
        finite)
      (routeEnvS X d Cp finite) x)) (routeFamCf X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
      (routeReaders_pos X (routeML X)) (routeEnvS X d Cp finite) x) (routeFamMk X (fun x => ((routeDesignAt X d Cp
      finite).replay.run x).1) x) (routeFamWs X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
      (routeReaders_pos X (routeML X)) (fun _ => (letterSrcTablePieces (transportLabel := (routeTable X (routeTyping
      X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping
      X)).islandLabel) (routeTableSide X).NT.listOne)) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) x)
      (routeFamPf X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ =>
      (letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf
      (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne))
      (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) x)))
    (KsZ_K := fun _ _ _ _ _ _ _ => (LT.env).Ks)
    (hB_K := fun x _ _ _ _ _ z _ => EvenProg.baseOK_of_envBase (LT.env).Tb (LT.env).Gl (textLabelCode (routeTDatum X))
      (routeEntry_envBase X d Cp finite LT.env O.hloP O.hKs x (List.ofFn z)))
    (okTL := _) (dirv := _)
    (PtM := LT.Pt) (hredM := LT.hred) (clPT := LT.clP) (trTT := LT.trProgram) (s₀T := O.s₀) (hnb := rfl)
    (hdirP := fun _ => rfl)
    (htokS := fun x t ht => by simp only [tokCountProgram_run]; exact lt_of_mem_trToksP _ _ _ ht)
    (hisTrS := fun x t => by simp only [envTrProgram_run])
    (okvProgram := _) (hokvPE := rfl) (hokTLE := rfl) (hdirvE := rfl) (hfrPE := rfl) (htrPE := rfl)
    (okTr := fun s col b => ∃ μ, LT.Rd.rd s col b = some (some μ))
    (hclS := rfl) (htrS := rfl)
    (hNoTr := fun x J hJ hi l a b hs => (routeEntry_coreTab X d Cp finite x J hJ hi (.table l a b) hs).1)
    (gateEPT := routeGateEPT X (EvenProg.scalarLedgerOps Γ k) LT.Pt)
    (idEPT := routeIdEPT X (EvenProg.scalarLedgerOps Γ k) LT.Pt)
    (WGT := routeGateWBT X (EvenProg.scalarLedgerOps Γ k) LT.Pt)
    (WIT := routeIdWBT X (EvenProg.scalarLedgerOps Γ k) LT.Pt)
    (hRtS' := fun x t _ _ _ hz₀ hmal hD codes hc hd V hVO hVI => by
      have rows := routeEntry_transportAtWalk X d Cp finite O x t
        (codesP := routeWordCodesProgram X ((liftKindsProgram (routeLiftedU (routeTD X (routeTyping X))
          (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X
          (routeTyping X))) ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) ((routeNTPrograms X).readLetter)
          (readLetter_run_route X (routeNTPrograms X))).comp (envTokensWordsProgram (routeEnvIn X d Cp finite LT.env))))
        hmal hD hz₀ (codes := codes) hc hd V hVO hVI
      first | with_reducible exact rows | exact rows)
    (hRuleT := routeRuleT_route X (code := textLabelCode (routeTDatum X)) (hr := readerCount_le_textLabelCount
      (routeTDatum X)) (I := (routeCouponImage
        (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite) (routeDatum_rangeSection X
        (routeTyping X)) (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ => rfl))) (hI := rfl)
      (Lw := ⟨routeEntry_capForced X, fun a => forced_letterCupOf (R := 𝐂.datum 𝐟 𝐜) (laws := routeTD_laws X
        (routeTyping X)) _ _ a, routeTD_cups X, routeTD_caps X, routeTD_readCapT_letter X _, routeTD_lineExpr_cupDual X,
        routeTD_readerCount_dual X⟩)
      (W := routeWL X) (couponLetters := kindCouponOut_letters (routeTDatum X) (routeTD_readerCount_pos X (routeML X)))
      (hpos := routeTD_readerCount_pos X (routeML X)) (Pt := LT.Pt) (Rd := LT.Rd) (LB := (LT.env).LB)
      (hcovG := O.hcovGL) (hcovI := O.hcovIL) (hprowB := O.hprowBL) (hreadT := LT.hreadRows) (hred := LT.hred)
      (hunlo := routeUntyped_lo X (routeTyping X) _ _ (routePerm X)) (hA := routeTwist_laws X (routeTyping X))
      (hact := fun g => copySlotConj_one _ _ g) (hrL := routeReaders_le_textLabelCount X)
      (Asel := SelAlg.explicit (routeTDatum X)) (hq := le_refl _) (RW := _) (hposR := routeReaders_pos X (routeML X))
      (hτ := routeSlotTwistR X) (hΦall := fun _ => Finset.mem_univ _) (hτΦ := fun _ _ => by simp only [Finset.mem_univ])
      (couponLettersL := routeCouponLetters X (routeTD_readerCount_pos X (routeML X)))
      (hact1 := fun g => copySlotConj_apply_one _ _ g) (hs := routeFoldR_readers X (routeWitnessNP X d Cp finite LT.Pt))
      (dl := routeFoldDfl X (routeWitnessNP X d Cp finite LT.Pt)))

end Route

end SymPlGH.Record.Direct
