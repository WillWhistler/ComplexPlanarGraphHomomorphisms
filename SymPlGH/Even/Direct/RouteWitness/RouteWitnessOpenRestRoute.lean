module

public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessOpenOf
public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessFIParts
public import SymPlGH.Even.Direct.Route.RouteFoldLeaves
public import SymPlGH.Even.Direct.Route.RouteTransportGatedLeaves
public import SymPlGH.Even.Direct.Route.RouteFoldLeafBlocks
public import SymPlGH.Even.Direct.Route.RouteFamLiveA
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkDenOpenRoute
public import SymPlGH.Even.Direct.Route.RouteFamPremises
public import SymPlGH.Even.Direct.RouteCore.RouteCoreBlockAt
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkLeafNodes
public import SymPlGH.Even.Direct.Route.RouteWordRowsAt
public import SymPlGH.Even.Direct.Route.RouteTablesKept
public import SymPlGH.Even.Direct.Route.RouteLeafBounds
public import SymPlGH.Even.Direct.Route.RouteCutReps
public import SymPlGH.Even.Direct.Route.RouteWordLines
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkTurnDiag
public import SymPlGH.Even.Direct.Route.RouteLeafBlocks
public import SymPlGH.Even.Direct.RouteCore.RouteCoreShapes
public import SymPlGH.Even.Direct.Route.RouteLeafTermKeys
public import SymPlGH.Even.Direct.Route.RouteHandleMoveOne
public import SymPlGH.Even.Direct.Route.RouteFIPartProgs
public import SymPlGH.Even.Direct.Route.RouteFoldDomZstar
public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessOpenInRoute
public import SymPlGH.Even.Direct.Route.RouteRestRows
public import SymPlGH.Even.Direct.Route.RouteRuleT
public import SymPlGH.Evaluation.Odd.Record.ReadersBound
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotFibreBounds
public import SymPlGH.Even.Direct.Route.RouteTableTokens
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkLastLetter
public import SymPlGH.Evaluation.Odd.Record.OkSegFoldBound
public import SymPlGH.Even.Direct.Route.RouteFISitesZ
public import SymPlGH.Even.Direct.Route.RouteFISitesJ
public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessOpenInShared

/-!
# The premises of the support witness at the route after its label segments

See Lemmas 14.34, 14.36 and 14.37, with Lemma 12.4.

The premises `RouteWitnessOpenRest` of the data of the support witness at the route, at the label segments of the
route (the word tables `routeWordTabSegment`, the island cores `Kd.segment`, the legs `legsSeg`, the last letters
`lastSeg` and the directions with the terms `routeFIDg`), are given by `routeWitnessOpenRest_route`: the further
definitions are the six parts `routeFIps` on the paired environment of the walk, with the facts of the fold at their
starts; the blocks of the leaves are the blocks `routeLeafBlk` (the leaves of kind F by `routeLeafBlkF`), read by the
program `routeLeafBlkProgram` at the slot bases `A₀ + t κ` and the ok bases `b₀ + i w` (`routeFold_blockL`), of the width of
a row and unions (`length_routeFoldLeafBlk`, `routeFoldLeafBlk_unions`), denoting the supports and output classes of
the leaves (`routeFoldLeaves`). The word tables of a word node are the term tables at the roots of the input and the
output combs of its token, whose members are read off the tuple (`termKeyBase`, `routeLeaves_hIn_of_terms`,
`routeLeaves_hOut_of_terms`). The label of the root is congruent (`routeFold_rootCong`); and the live labellings read
the walk tuple against the replay (`routeFam_hliveA`, at the compatible turn tuples `routeCompatOpen_route`). The
expression of the walk has no table node at COPY (`routeFamCf_offCopy`).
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
local notation "𝐡𝐬𝐝" => (routeWord_hsd X)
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
      𝐡𝐟𝐢𝐭) (hstart := 𝐡𝐬𝐭𝐚𝐫𝐭) (hEf := hEf) (hlo := 𝐡𝐥𝐨) (hdual := 𝐡𝐝𝐮))
local notation "𝐫𝐚𝐢𝐥𝐘" => (routeFam_hrailY X (hrd := hrd) (M := M) (tl := 𝐭𝐥) (loT := 𝐥𝐨𝐓) (un := 𝐮𝐧) (hcount :=
  𝐡𝐜𝐔) (hreaders₀ := 𝐡𝐫₀) (Pf := 𝐏𝐟) (cf := 𝐜𝐟) (mkf := 𝐦𝐤𝐟) (Tmf := 𝐓𝐦𝐟) (Wsf := 𝐖𝐬𝐟) (Wof := 𝐖𝐨𝐟) (wpf :=
    𝐰𝐩𝐟) (D₀f := 𝐃₀𝐟) (refOff := 𝐫𝐎𝐟𝐟) (hext := 𝐡𝐞𝐱𝐭) (hdec := 𝐡𝐝𝐞𝐜) (hbase := 𝐡𝐛𝐚𝐬𝐞) (hsd := 𝐡𝐬𝐝) (htyped := 𝐡𝐭𝐲𝐩𝐞𝐝)
      (hfit := 𝐡𝐟𝐢𝐭) (hunm := 𝐡𝐮𝐧𝐦) (hzero := 𝐡𝐳𝐞𝐫𝐨) (hEf := hEf) (hlo := 𝐡𝐥𝐨) (hdual := 𝐡𝐝𝐮))
local notation "𝐟𝐢𝐭𝐘" => fun ξ => rwOracleFits_strip (C := 𝐂) (f := 𝐟) (conj := 𝐜) (s := routePerm X) (C₀ := 𝐂₀) (A :=
  routeTwist X (routeTyping X)) (act := 𝔞) (readers := routeReaders X) (hreaders := routeTD_readerCount_lifted X
    (routeTyping X) _ _ (routePerm X)) (code := textLabelCode (routeTDatum X)) (X := 𝐗) (tl := 𝐭𝐥) (loT := 𝐥𝐨𝐓) (un :=
      𝐮𝐧) (hcount := 𝐡𝐜𝐔) (hreaders₀ := 𝐡𝐫₀) (hτ := routeSlotTwistR X) (P := 𝐏𝐟 ξ) (c := 𝐜𝐟 ξ) (mk := 𝐦𝐤𝐟 ξ)
        (Tm := 𝐓𝐦𝐟 ξ) (Ws := 𝐖𝐬𝐟 ξ) (Wo := 𝐖𝐨𝐟 ξ) (wp := 𝐰𝐩𝐟 ξ) (D₀ := 𝐃₀𝐟 ξ) (stripL := routeStripL X) (hE := hEf ξ)
          (hfit := 𝐡𝐟𝐢𝐭 ξ) (Dom := fun Y => RDX Y) (hQw := 𝐡𝐐𝐰 ξ)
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
local notation "𝐁" => (routeWitnessLeafFacts X p hpos TP ss rd S hrd hrL M couponOutL carries closeL leafFlag I
  couponOut cl tr trLabel Bm Tr NT states Dᵢ coreL e₀f psf hEf hst hd' hcup couponLettersT hcoT hcoL hA1 hact htabU
  forcedT lo tp tin tout capG Q natural keeps htrans hroot hO hQs hcore hsc hnat hunt hleaf)
local notation "𝕎" => (routeWitnessWalks X p hpos TP ss rd S hrd hrL M hML hcol op hop couponOutL carries closeL
  leafFlag I couponOut cl tr trLabel Bm Tr NT states Dᵢ coreL e₀f psf hEf laws₀ hcount hfam hmal hcoK hst hc htm
  hsplit hlifts Xf hshapes hcapR hTin hanc hfree hd' hcup couponLettersT hcoT hcoL hA1 hact htabU forcedT lo tp tin
  tout capG Q natural keeps htrans hroot hO hQs hcore hsc hnat hunt hleaf)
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

/-- The domain of the fold of the support at the route, with its frame. -/
local notation "𝐆𝐓" => (RouteFoldDom (C := 𝐂) (f := 𝐟) (conj := 𝐜) (s := routePerm X)
  (laws := routeTD_laws X (routeTyping X)) (C₀ := 𝐂₀) (A := routeTwist X (routeTyping X)) (act := 𝔞)
  (readers := routeReaders X) (hreaders := routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X))
  (hq := le_refl _) (hrd := hrd) (hrL := hrL) (M := M) (τ := 𝔱𝔰) (X := 𝐗) (Asel := SelAlg.explicit (routeTDatum X))
  (Φ := Finset.univ) (words := []) (op := op) (hop := hop) (couponOutL := couponOutL) (carries := carries)
  (island := isIslandC closeL) (wsOf := EvenDatumCore.routeWordsC (routeCutsOf X)) (cOf := 𝐞) (st := st) (RW := 𝕎)
  (harity := harity) (bits := InputBits D))
/-- The gate of the carried positions on the codes of the tuples. -/
local notation "𝐙𝐏" => (routeZstarGateP (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝔱𝔰 𝐗 letterZ letterZ_run
  (textLabelCode (𝐂.datum 𝐟 𝐜)) 𝔞 ctZ sdZ labZ)
/-- The tuples of the walk whose codes the gate passes. -/
local notation "𝐙𝐠" => fun x w => (𝐙𝐏).run (x, List.ofFn ((𝕎 x).cz w)) = true
/-- The gate passes the support of the record of the text in the domain of the walk. -/
local notation "𝐒𝐔𝐏" => (zstar_supp_of_live 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀
  (routeTwist X (routeTyping X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X))
  (le_refl _) hrd hrL M 𝔱𝔰 𝐗 (SelAlg.explicit (routeTDatum X)) Finset.univ [] op hop couponOutL carries
  (isIslandC closeL) (EvenDatumCore.routeWordsC (routeCutsOf X)) 𝐞 st 𝕎 harity (InputBits D) letterZ letterZ_run ctZ
  sdZ labZ 𝔥𝔄 𝔥𝔗 hexp hliveZ)
/-- The domain of the fold: the domain of the walk cut by the gate. -/
local notation "𝐆" => (RouteFoldDom.ofZstar 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀
  (routeTwist X (routeTyping X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X))
  (le_refl _) hrd hrL M 𝔱𝔰 𝐗 (SelAlg.explicit (routeTDatum X)) Finset.univ [] op hop couponOutL carries
  (isIslandC closeL) (EvenDatumCore.routeWordsC (routeCutsOf X)) 𝐞 st 𝕎 harity (InputBits D) letterZ letterZ_run h2Z
  ctZ sdZ labZ codesP fbZ hmal domP hdomFor (routeSlotTwistR X) hctZ hcodes (fun _ => rfl) (fun _ => Finset.mem_univ _)
  𝐡𝐫₀ hcount hmkZ 𝐒𝐔𝐏)
/-- A tuple of the domain of the fold is one of the domain of the walk passed by the gate. -/
local notation "𝐆𝐃𝐳" => (RouteFoldDom.ofZstar_Dz 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀
  (routeTwist X (routeTyping X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X))
  (le_refl _) hrd hrL M 𝔱𝔰 𝐗 (SelAlg.explicit (routeTDatum X)) Finset.univ [] op hop couponOutL carries
  (isIslandC closeL) (EvenDatumCore.routeWordsC (routeCutsOf X)) 𝐞 st 𝕎 harity (InputBits D) letterZ letterZ_run h2Z
  ctZ sdZ labZ codesP fbZ hmal domP hdomFor (routeSlotTwistR X) hctZ hcodes (fun _ => rfl) (fun _ => Finset.mem_univ _)
  𝐡𝐫₀ hcount hmkZ 𝐒𝐔𝐏)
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
local notation "𝔼" => (routeWalkEnvP Tb LB Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))
  (textLabelCount (routeTDatum X)) (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) act_e
  (InputBits D) envInP 𝐗 letterP letter_run (textLabelCode (routeTDatum X)) code₀)
local notation "𝔈" => (WEnvL Tb Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum
    X)))
local notation "𝔈𝔅" => (wenvLBits Tb LB Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))
  (textLabelCount (routeTDatum X)))
local notation "𝕆𝔽" => (EvenProg.envOffProgram Tb LB Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))
  (textLabelCount (routeTDatum X)))
local notation "𝔼𝔓" => (pairEnvProgram (InputBits D) 𝔈𝔅 𝔼)
local notation "𝔈𝔓" => (Input D) × 𝔈
local notation "𝔈𝔓𝔅" => (prodBitEncoding (InputBits D) 𝔈𝔅)
local notation "𝕆𝔓" => (pairProgProgram (InputBits D) 𝔈𝔅 𝕆𝔽)

variable (d : ℕ) [NumberField (Fld D d)] [DecidableEq (routeLetters X).K.K] {n : ℕ}
  (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType)

attribute [local instance] Classical.propDecidable
attribute [local instance] RouteEnvTables.instΛ

attribute [local irreducible] CExpr.PortsMoved TypedMergedL WordNodesFit RouteOwnerShapes RouteStripFits
  CExpr.CoreTablesIn fieldedCheckerboardReplayProgram Program.restrictInput respellState


/-- The tuples of the text at an input. -/
local notation "𝐓𝐔" ξ:max => (RouteTuples 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (le_refl _) 𝐗 (𝕎
  ξ).ws (𝕎 ξ).hE)
/-- The codes of a tuple of the text at an input. -/
local notation "𝐘𝐋" ξ:max z:max => (rwY 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (le_refl _)
  (textLabelCode (routeTDatum X)) 𝐗 (𝐏𝐟 ξ) (𝐜𝐟 ξ) (hEf ξ) z)
/-- The values of the decorations at the codes `Y` at an input. -/
local notation "𝐕𝐋" ξ:max Y:max => fun h => (pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul (𝐖𝐬𝐟 ξ)
  (liftLeaf TT (textLabelCode (routeTDatum X)) (EvenProg.outPC TT 𝐗 (eraseDecorated (𝐏𝐟 ξ))) (𝐜𝐟 ξ) Y) h).left
/-- The twists of the decorations at an input. -/
local notation "𝐊𝐋" ξ:max => (routeKappaL TT 𝐗 (eraseDecorated (𝐏𝐟 ξ)) (𝐜𝐟 ξ) (𝐦𝐤𝐟 ξ) (𝐖𝐬𝐟 ξ) (𝐏𝐟 ξ))
/-- The relifting algebra at the codes `Y` at an input. -/
local notation "𝐀𝐋" ξ:max Y:max => (rwAL 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
  (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) 𝐗 𝐭𝐥 𝐥𝐨𝐓 𝐮𝐧 𝐡𝐮𝐧
  𝐡𝐮𝐧𝐥𝐨 (routeActsOnSortsR X) 𝐡𝐜𝐔 (routeSlotTwistR X) (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐦𝐤𝐟 ξ) (𝐖𝐬𝐟 ξ) (𝐃₀𝐟 ξ) 𝐡𝐥𝐨 𝐡𝐝𝐮 𝐡𝐦𝐚 Y)
/-- The typed program at an input. -/
local notation "𝐏𝐓𝐋" ξ:max => (typedDecoProgram TT 𝐗.letterOf 𝐭𝐥 (𝐏𝐟 ξ))
/-- The environment of the leaves of the legs at an input, at the codes `y` and the base `bb`. -/
local notation "𝐄𝐋" ξ:max y:max bb:max => (EvenProg.envLP TbL LBL GlL TT 𝐗 letterPL letter_runL (textLabelCode
  (routeTDatum X)) 𝔞 code₀L).run ((((𝕎 ξ).c, 𝐏𝐟 ξ), y), bb)
/-- The walk facts at the environment of the leaves of the legs. -/
local notation "𝐖𝐋𝐊" => (TDLegWalk TbL LBL GlL (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount
  (routeTDatum X)) TT (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) 𝐮𝐧 𝐡𝐮𝐧 𝔞
  leafRP leafOP islandColP islandTokPL carries 𝐗 (textLabelCode (routeTDatum X)) (moveRtProgram TT (routeReaders X)
  (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) 𝐮𝐧 𝐡𝐮𝐧 𝔞))
/-- The walk at the typed datum at every input. -/
local notation "𝐓𝐃𝐅" => fun ξ => routeFamLegTD 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X
  (routeTyping X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _)
  (textLabelCode (routeTDatum X)) hrd hrL M 𝐗 op hop couponOutL carries (isIslandC closeL) 𝐭𝐥 𝐥𝐨𝐓 𝐮𝐧 𝐡𝐮𝐧 𝐡𝐮𝐧𝐥𝐨
  (routeActsOnSortsR X) 𝐡𝐜𝐔 𝐡𝐫₀ (routeSlotTwistR X) 𝐏𝐟 𝐜𝐟 𝐦𝐤𝐟 𝐓𝐦𝐟 𝐖𝐬𝐟 𝐖𝐨𝐟 𝐰𝐩𝐟 𝐃₀𝐟 hEf 𝐡𝐥𝐨 𝐡𝐝𝐮 𝐡𝐦𝐚 𝐇𝐨𝐮𝐭 𝐐𝐰 𝐁 𝔡𝔣 𝐫𝐎𝐟𝐟
  𝔥𝔠𝔩 𝔥𝔡 𝔥𝔯𝔡 𝔥𝔴𝔟 𝔥𝔴𝔫 (routeReaders_pos X M) 𝐭𝐯𝐘 𝐫𝐚𝐢𝐥𝐘 𝐟𝐢𝐭𝐘 𝔥𝔠₀ 𝔥𝔠𝔳 𝔥𝔠𝔭 TbL LBL GlL leafRP leafOP islandColP
  islandTokPL (InputBits D) envInPL letterPL letter_runL code₀L CwL ewL bL henvL hact1 hact yB cB PBL KB lensL valsL
  hEB WLg ξ
/-- The segment of the word tables. -/
local notation "𝐖𝐒" => (routeWordTabSegment X 𝔞𝔯 stP cutsP NTP KDP SP st mk letterCup PP MKP WP hpos₀ hMK hWP
  (routeFoldR_slots X nP) (routeFoldR_twists X nP) (routeFoldDfl X nP))
/-- The segment of the legs. -/
local notation "𝐋𝐆" => (legsSeg 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ 𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X)
  _ _ (routePerm X)) (textLabelCode (routeTDatum X)) 𝐗 carries 𝔞𝔯 TbL LBL GlL 𝐮𝐧 𝐡𝐮𝐧 leafRP leafOP islandColP
  islandTokPL (InputBits D) envInPL letterPL letter_runL code₀L CwL ewL By KdL (routeFoldR X nP)
  (routeFoldR_textLabels X nP) (routeFoldR_readers X nP) (routeFoldDfl X nP) eSl codesP toksL)
/-- The segment of the last letters. -/
local notation "𝐋𝐒" => (lastSeg 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ 𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X)
  _ _ (routePerm X)) (textLabelCode (routeTDatum X)) 𝐗 carries 𝔞𝔯 TbL LBL GlL 𝐮𝐧 𝐡𝐮𝐧 leafRP leafOP islandColP
  islandTokPL (InputBits D) envInPL letterPL letter_runL code₀L CwL ewL (routeFoldR X nP) (routeFoldR_readers X nP)
  (routeFoldDfl X nP) eSl codesP toksLs)
/-- The test of the transports at a token of an input: the tag `2` and the label of the transports. -/
local notation "𝐢𝐬𝐓𝐫" => (routeFIIsTrProgram (s := routePerm X) Tb LB Gl (textLabelCount (routeTDatum X)) act_e (InputBits D)
  envInP letterP letter_run (textLabelCode (routeTDatum X)) code₀ trLabel)
/-- The directions followed by the terms. -/
local notation "𝐃𝐆" => (routeFIDg X st (routeFoldR X nP) TSg nb tokP 𝐢𝐬𝐓𝐫 dirP (routeFoldDfl X nP))

local notation "𝐨𝐋" => (routeCouponOutL X (routeWalkImage X) (routeWalk_readerPos X M) (routeUntyped X (routeTyping X))
  (routeWalk_hun X))
local notation "WR[" ξ "]" => (routeDeco X (p ξ)).words (respellState (p ξ))
local notation "PZ[" ξ "]" => (routeDeco X (p ξ)).prog (respellState (p ξ))
local notation "CRp[" ξ "]" => (compressReplayC (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
  (routeDeco X (p ξ)).progOf (routeDeco X (p ξ)).addrOf (routeDeco X (p ξ)).raOf
  (decoCapOf (routeTableSide X).NT (routeDeco X (p ξ))) (respellState (p ξ)))
local notation "DFW[" ξ "]" => (decoFinalW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
  (routeDeco X (p ξ)) hpos (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
  (respellState (p ξ)))
local notation "TV[" ξ "]" => (routeTabVOf hpos (routeEx X) (routeDeco X (p ξ)).progOf (routeDeco X (p ξ)).addrOf
  (routeDeco X (p ξ)).segsAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
  (stripLetterVal (routeDeco X (p ξ)).segsAt))
local notation "STR[" ξ "]" => (routeStart (routeTL X) (routeEx X) (routeDecoWords X (p ξ))
  (routeDecoFinal X hpos (p ξ)).1.1 (routeDecoFinal X hpos (p ξ)).2
  (labelDefault (routeEx X) (compactProg (CR ξ).build PCW[p ξ, S ξ])))
local notation "PVW[" ξ ", " Y "]" => (pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul (CR ξ).build.words
  (liftLeaf (routeTL X) (textLabelCode (routeTDatum X))
    (EvenProg.outPC (routeTL X) (routeEx X) (eraseDecorated (compactProg (CR ξ).build PCW[p ξ, S ξ])))
    (𝐜𝐟 ξ) Y))
local notation "KZ[" ξ ", " Y "]" => (decoKappa (routeTL X) (routeEx X).letterOf STR[ξ]
  (fun h => (PVW[ξ, Y] h).right) PZ[ξ])
local notation "NU[" ξ "]" => (routeDecoTwist X (routeTL X) hpos (p ξ))
local notation "PL[" ξ "]" => fun (lam : Equiv.Perm (ClassVariant D DL DR C)) (q : ℕ × Bool) =>
  (permLift (portPermL (EvenProg.outPC (routeTL X) (routeEx X) WR[ξ]) ((routeDeco X (p ξ)).addrOf (respellState (p ξ)))
    q) lam : Equiv.Perm (ClassVariant D DL DR C))
local notation "TC[" ξ "]" => (RouteLiftTabC X (routeEx X) WR[ξ] (routeWalkImage X) (routeWalk_readerPos X M))
local notation "TF[" ξ "]" => (routeLiftTabF X (routeEx X) WR[ξ] (routeWalkImage X) 𝐨𝐋)
local notation "DS[" ξ ", " Y "]" => (startsReading (routeEx X) WR[ξ] (routeLetterCup X) hpos
  (routeTypingMarks X (p ξ) (decoNodePorts (routeTableSide X).NT (routeDeco X (p ξ)))
    (decoNodeTurns (routeTableSide X).NT (routeDeco X (p ξ)) TV[ξ] (routeRail X))
    (decoNodeCarried (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X (p ξ))))
  CRp[ξ] Y [] (routeFamVals X))
local notation "RDXh" ξ:max Y:max => (RouteDom (routeReaders X) (textLabelCode (routeTDatum X))
  (fun k ρ => (𝐂.datum 𝐟 𝐜).LiftNatural (routeTD_laws X (routeTyping X))
    (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).dim (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).σ
    ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).passage (routeTD_laws X (routeTyping X)))
    (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) ρ k)
  (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (𝐏𝐟 ξ))) (𝐜𝐟 ξ) Y)

attribute [local instance] routeFoldGFintype

/-- The root segment of the labels of the fold. -/
local notation "𝐑𝐭" => (rootSegment (le_refl _) (routeFoldR_slotWidth X nP) topP 𝕥 htop (routeFoldDfl X nP))
/-- The third segment of the labels with the root. -/
local notation "𝐅𝟑" => (((𝐋𝐆).append ((𝐋𝐒).append 𝐃𝐆)).append 𝐑𝐭)
/-- The labels of the fold. -/
local notation "𝐋𝐀" => fun x => labelsLab 𝐖𝐒 Kd.segment 𝐅𝟑 x
/-- The fibres of the readings of the labels of the fold. -/
local notation "𝐅𝐈" => fun x => fibreDefs id (labelsRds 𝐖𝐒 Kd.segment 𝐅𝟑 x)
/-- The island cores visited by the walk, on the paired environment. -/
local notation "𝐜𝐨𝐫𝐞𝐬" => (routeFICoresProgram Tb LB Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))
  (textLabelCount (routeTDatum X)) (InputBits D) islandTokProgram carries ρ₀S σ₀S)
/-- The word subdivisions of the visited cores without letters, on the paired environment. -/
local notation "𝐬𝐢𝐭𝐞𝐬" => (routeFISitesJP Tb LB Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))
  (textLabelCount (routeTDatum X)) (InputBits D) ((lengthFramedList decoNodeBits).comp PP) code₀ locLP stripLP
  leafLP islCP)
/-- The readings of the word subdivisions of the visited island cores at the word offsets (`fiStripOffProgram`). -/
local notation "𝐫𝐞𝐚𝐝𝐋" => (fiStripOffProgram Tb LB Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))
  (textLabelCount (routeTDatum X)) (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) act_e (InputBits D) envInP 𝐗 letterP letter_run
  (textLabelCode (routeTDatum X)) code₀ islandTokProgram carries locLP stripLP leafLP ρ₀S σ₀S islCP eΞ ξS
  (sigWordBound (𝐂₀.datum 𝐟 𝐜).signature + 2) turnLP)
/-- The offsets of the word nodes before the subterms, on the paired environment. -/
local notation "𝐨𝐟𝐟𝐀𝐭" => (routeFIOffAtProgram Tb LB Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))
  (textLabelCount (routeTDatum X)) (InputBits D))
/-- The place offsets of the readings of the word subdivisions, on the paired environment. -/
local notation "𝐲𝐨𝐟𝐟" => (routeFIYoffProgram Tb LB Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))
  (textLabelCount (routeTDatum X)) (InputBits D) (sigWordBound (𝐂₀.datum 𝐟 𝐜).signature + 2))
/-- The places of the far letters, on the paired environment. -/
local notation "𝐟𝐚𝐫" => (routeFIFarProgram Tb LB Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))
  (textLabelCount (routeTDatum X)) (InputBits D))
/-- The places of the dual letters of the far letters, on the paired environment. -/
local notation "𝐝𝐮𝐚𝐥" => (routeFIDualProgram Tb LB Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))
  (textLabelCount (routeTDatum X)) (InputBits D) turnLP)
/-- The six parts of the further definitions. -/
local notation "𝐏𝐒" => (routeFIps X M hML hcol hrow hrd hrL op hop couponOutL carries closeL st 𝕎 harity
  (routeFoldR X nP) (routeFoldR_slotWidth X nP) (routeFoldDfl X nP) KDP Kd 𝐋𝐆 𝐋𝐒 TSg nb tokP 𝐢𝐬𝐓𝐫 dirP
  (routeFoldDfl X nP) Tb LB Gl stP cutsP NTP SP mk letterCup PP MKP WP LNP SFP hpos₀ hMK hWP (routeFoldR_slots X nP)
  (routeFoldR_twists X nP) topP htop tdP toksP tagP (routeFoldR X nP) frP trProgram enc ℓP okvProgram 𝐜𝐨𝐫𝐞𝐬 𝐬𝐢𝐭𝐞𝐬 descsP eΞ ξS
  𝐫𝐞𝐚𝐝𝐋 𝐨𝐟𝐟𝐀𝐭 𝐲𝐨𝐟𝐟 𝐟𝐚𝐫 𝐝𝐮𝐚𝐥 cnt tabUP ℓUP startK offK islK coreK islCK inPtK outPtK ρ₀K σ₀K nbK nPK nCK CpK repBK dcodeK
  outLeftBK repOK)
/-- The further definitions at an input. -/
local notation "𝐑𝐒" => fun x => (restListProgram 𝐏𝐒).run ((𝔼𝔓).run x)
/-- The definitions of the fold at an input. -/
local notation "𝐏𝐑" => fun x => (𝐅𝐈) x ++ (𝐑𝐒) x
/-- The program of the first fibre of the last letters: after the fibres of the first two segments and of the legs. -/
local notation "𝐒𝐀𝐏" => (EvenProg.addP (thirdFibreBaseProgram 𝐖𝐒 Kd.segment) (valueCountProgram (𝐋𝐆).rdsProgram)).comp
  (projectFirst (InputBits D) 𝔈𝔅)
/-- The first fibre of the last letters at an input. -/
local notation "𝐒𝐀" => fun x => 𝐒𝐀𝐏.run ((𝔼𝔓).run x)
/-- The program of the first ok fibre: the start of the part of the ok fibres in the further definitions. -/
local notation "𝐎𝐊𝐏" => (restBaseProgram ((labelsFibreLenProgram 𝐖𝐒 Kd.segment 𝐅𝟑).comp (projectFirst (InputBits D) 𝔈𝔅)) 𝐏𝐒 3)
/-- The first ok fibre at an input. -/
local notation "𝐎𝐊" => fun x => 𝐎𝐊𝐏.run ((𝔼𝔓).run x)
/-- The number of the slots of the end letter of a table entry. -/
local notation "𝐦𝐓" => fun x c => routeReaders X (tableEndLetter 𝐂₀.lo (𝕎 x).ws c)
/-- The slots of an end letter are at most the labels. -/
local notation "𝐡𝐦𝐓" => fun _ _ => readers_le_of_card_le (routeFoldR_readers X nP) _
/-- The visited nodes of the walk at the tuples of the route at an input. -/
local notation "𝕌" x => (RowVisit (𝐂₀.datum 𝐟 𝐜).signature (Equiv.Perm (ClassVariant D DL DR C))
  (RouteTuples 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (le_refl _) 𝐗 (𝕎 x).ws (𝕎 x).hE)
  (fun z => ((𝕎 x).AL z).Sel) (textLabelCount (𝐂.datum 𝐟 𝐜)))

/-- The last leg of the input of a transport is a slot of its end letter. -/
local notation "𝐏𝐯" => fun x (v₁ : 𝕌 x) (a : Fin (𝐦𝐓 x v₁.node)) z => lastValue (routeFoldR_readers X nP)
  (routeFoldDfl X nP) (((𝕎 x).AL z).den (v₁.σ z)) =
    slotLegCode (routeFoldR_readers X nP) ⟨tableEndLetter 𝐂₀.lo (𝕎 x).ws v₁.node, a⟩
/-- The bases of the fibres of the slots. -/
local notation "𝐛𝐀" => fun x t => 𝐒𝐀 x + t * (routeFoldR X nP)
/-- The bases of the ok fibres of the transports. -/
local notation "𝐛𝐎" => fun x t => 𝐎𝐊 x + (trIdxProgram toksP tagP).run ((𝔼𝔓).run x, t) * (M.blocks * (routeFoldR X nP) * nE)
/-- The bases of the word tables of the inputs of the tokens: the roots of the input combs in the term tables at the
word tokens. -/
local notation "𝐛𝐈𝐧" => fun x t => termKeyBase (isWP.run (x, t)) (BtP.run x) (tInP.run (x, t)) (termWidth 𝒱)
/-- The bases of the word tables of the outputs of the tokens. -/
local notation "𝐛𝐎𝐮𝐭" => fun x t => termKeyBase (isWP.run (x, t)) (BtP.run x) (tOutP.run (x, t)) (termWidth 𝒱)
/-- The program of the bases of the inputs at a site. -/
local notation "𝐛𝐈𝐧𝐏" => (termKeySiteProgram isWP BtP tInP (termWidth 𝒱))
/-- The program of the bases of the outputs at a site. -/
local notation "𝐛𝐎𝐮𝐭𝐏" => (termKeySiteProgram isWP BtP tOutP (termWidth 𝒱))
/-- The programs of the bases at a site read the bases. -/
local notation "𝐡𝐛𝐊" => fun x _ _ _ _ _ _ _ => by rw [pairEnvProgram_run, termKeySiteProgram_run]
/-- **The output handle of the walk reads the input of a word node moved by the unit at its left lift as the input**
(`tdHoutLR_relift_move_one`): the left lift of the input is the lift of the move, the input having the letters of
the input word (`hletW`). -/
local notation "𝐡𝐇𝐦" => fun ξ v t hv hw z hz => by
  obtain ⟨E, qs, hE⟩ := expands_of_rowVisits (code := textLabelCode (𝐂.datum 𝐟 𝐜)) (act := 𝔞) (inProgram := (𝕎 ξ).inProgram)
    (outP := (𝕎 ξ).outP) (ws := (𝕎 ξ).ws) (AL := 𝔸 ξ) (HoutL := ℍ ξ) (carries := carries)
    (island := isIslandC closeL) (X := 𝐗) (v₀ := ℝ ξ) ⟨_, _, (𝕎 ξ).hE⟩ v hv.row_visits
  have hl : permLift ((𝕎 ξ).inProgram v.node) v.ρ = leftLift (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).σ
      (TSel.letters (((𝔸 ξ) z).den (v.σ z))) v.ρ := by
    rw [hletW ξ v t hv hw hE z hz, (𝕎 ξ).hinP v.node hE]
    rfl
  let Y := 𝐘𝐋 ξ ((𝕔 ξ) z)
  have key := tdHoutLR_relift_move_one (R₀ := 𝐂₀.datum 𝐟 𝐜) (laws := routeTD_laws X (routeTyping X))
    (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (routeReaders X)
    (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) 𝐮𝐧 𝐡𝐮𝐧 𝔞 PTX (DTX Y)
    𝐡𝐮𝐧𝐥𝐨 (routeActsOnSortsR X) (HCX Y) 𝐗.letterOf (𝐏𝐟 ξ) (HRX Y) I 𝐂₀.lo
    (routeTableSide X).table (eraseDecorated (𝐏𝐟 ξ)) couponOut cl tr trLabel hrd couponOutL
    (textLabelCode (routeTDatum X)) (fun t a b => copySlotConj_mul _ _ t a b)
    (fun g => copySlotConj_one _ _ g) Dᵢ.stripL
    (routeBaseOr X (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐓𝐦𝐟 ξ) (𝐖𝐨𝐟 ξ) leafFlag Y) (𝐈𝐁 ξ Y)
    v.node (v.y z) v.off v.ρ (permLift ((𝕎 ξ).inProgram v.node) v.ρ) (v.σ z) hl
  exact congrArg ((𝔸 ξ) z).den (congrArg (rtR (R₀ := 𝐂₀.datum 𝐟 𝐜) (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀)
      (routeReaders X)
    (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) 𝐮𝐧 𝐡𝐮𝐧 𝔞 PTX (DTX Y)
    𝐡𝐮𝐧𝐥𝐨 (routeActsOnSortsR X) (HCX Y) 𝐗.letterOf (𝐏𝐟 ξ) v.ρ) key)
/-- The reached test of the term tables. -/
local notation "𝐨𝐤𝐑" => (reachedB ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).Reached M))
/-- **The fold has a row of keys**: its further definitions start with the word tables of the typed program, which has
its empty node (`blocks_classes_le_fold`). -/
local notation "𝐡𝐫𝐨𝐰𝟎" x:max => (blocks_classes_le_fold 𝒱 _ _ _ _ _ _ _ _ _ _ _ _ _ _ x
  (by rw [routeWordPTP_run]; exact typedDecoProgram_pos _ _ _ _) (Fintype.card_pos_iff.2 ⟨1⟩)
  (Fintype.card_pos_iff.2 ⟨1⟩))
/-- The blocks of the leaves of kind F. -/
local notation "𝐁𝐅" => (routeLeafBlkF (C := 𝐂) (f := 𝐟) (conj := 𝐜) (s := routePerm X)
  (laws := routeTD_laws X (routeTyping X)) (C₀ := 𝐂₀) (A := routeTwist X (routeTyping X)) (act := 𝔞)
  (readers := routeReaders X) (hreaders := routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X))
  (hq := le_refl _) (hrL := hrL) (M := M) (X := 𝐗) (couponOutL := couponOutL)
  (wsOf := EvenDatumCore.routeWordsC (routeCutsOf X)) (cOf := 𝐞) (st := st) (WL := WL) (hsize := hsize) (hA := 𝔥𝔄)
  (hT := 𝔥𝔗) (mate := 𝔪) (hA1 := 𝔥𝔄₁) (hf₀ := 𝔣₀) (hf := 𝔣₁) (hL := routeWordTotalLines X M hML hcol hrow)
  (Vals := List.finRange (routeFoldR X nP)) (W := 𝐖𝐒) (Kc := Kd) (By := By) (Kd := KdL))
/-- The visited nodes of the walk at the cast tuples of an input. -/
local notation "𝕍ʳ" x => (RowVisit (𝐂₀.datum 𝐟 𝐜).signature (Equiv.Perm (ClassVariant D DL DR C))
  (Fin (𝔞𝔯 x) → Fin (routeTDatum X).slotWidth) (fun z => ((𝔸 x) z).Sel) (textLabelCount (𝐂.datum 𝐟 𝐜)))

/-- The program of the blocks of the island cores. -/
local notation "𝐩𝐂" => (coreLeafBlockP (r₀ := routeFoldR X nP) M.blocks nPc (𝒱).classes trCP b₁P b₂P βP)
/-- The blocks of the island cores. -/
local notation "𝐛𝐂" => (coreBlkOf 𝔼𝔓 𝐩𝐂)


/-- The program of the blocks of the leaves of kind F: the template of the table at the tokens of the subterm at the
token and the right lift, placed at the first fibre of the legs of the token. -/
local notation "𝐩𝐅" => (leafBlockFP WL (𝐂₀.datum 𝐟 𝐜) (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (routeReaders X)
  (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) 𝔞
  couponOutL hsize (textLabelCode (routeTDatum X)) hrL 𝐗 𝒱 (List.finRange (routeFoldR X nP)) By (By + KdL) 𝔈𝔓𝔅
  ((thirdFibreBaseProgram 𝐖𝐒 Kd.segment).comp (projectFirst (InputBits D) 𝔈𝔅))
  (pairProgProgram (InputBits D) 𝔈𝔅 (EvenProg.sliceELP Tb LB Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))
    (textLabelCount (routeTDatum X)))) (sigWordBound (routeRd X).signature + 1))

/-- **The expression of the walk of the route has no table node at COPY** (Theorem 14.1 and
Lemmas 14.34 and 14.37): at a
terminal route-typed state with the owner shapes of the route, it is the compiled expression of the respelled state with
its ports moved (`routeExpr_decoFinalW`), whose table nodes are off COPY (`routeTables_keptOffCopy`). -/
theorem routeFamCf_offCopy {Ctx : Type} (p : Ctx → MacroState) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (S : Ctx → KeySLP) (x : Ctx) (hT : TerminalState (routeTable X (routeTyping X)) (p x))
    {decoder : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {tl : ℕ}
    (typed : (p x).RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (shapes : RouteOwnerShapes (routeTable X (routeTyping X))
      ((routeTableInputs X).tableFoldedExtraction X.fixed X.finite (route_fd X) (routeTyping X) rfl)
      (routeTableSide X).NT.listOne decoder tsrc rail tl (p x)) :
    (routeFamCf X p hpos S x).TablesAll fun l _ _ => l ≠ (routeTable X (routeTyping X)).L.copy := by
  unfold routeFamCf
  rw [routeExpr_decoFinalW X (p x) hpos]
  refine tablesAll_mapAddr (P := fun l _ _ => l ≠ (routeTable X (routeTyping X)).L.copy) _ (fun _ _ _ h => h) _ ?_
  exact tablesAll_imp (fun _ _ _ h => h.2) _ (routeTables_keptOffCopy X hT typed shapes)

/-- **Moving the addresses keeps the bound of the selections.** -/
theorem selBound_mapAddr {n : ℕ} {S : CouponSignature n} {B : ℕ} (f : ℕ × Bool → ℕ × Bool) :
    ∀ c : CExpr S, SelBound B c → SelBound B (c.mapAddr f)
  | .comp a b, h => ⟨selBound_mapAddr f a h.1, selBound_mapAddr f b h.2⟩
  | .tensor a b, h => ⟨selBound_mapAddr f a h.1, selBound_mapAddr f b h.2⟩
  | .select _, h => h
  | .occ _, _ => trivial
  | .read _, _ => trivial
  | .table _ _ _, _ => trivial
  | .identity _, _ => trivial
  | .cup _, _ => trivial
  | .cap _, _ => trivial

/-- **The expression of the walk of the route selects the words of the coupons only**
(Lemmas 14.34 and 14.37): it is the
compiled expression of the respelled state with its ports moved (`routeExpr_decoFinalW`), whose selections have at
most `sigWordBound` letters, the nodes of list `1` of the route being identities (`selBound_decoReplayC`). -/
theorem routeFamCf_selBound {Ctx : Type} (p : Ctx → MacroState) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (S : Ctx → KeySLP) (x : Ctx) : SelBound (sigWordBound (routeRd X).signature) (routeFamCf X p hpos S x) := by
  unfold routeFamCf
  rw [routeExpr_decoFinalW X (p x) hpos]
  exact selBound_mapAddr _ _ (selBound_decoReplayC _ _ _ _ _ (routeTableSide_listOneNode X))

/-- **A block carried from a reached block by a selected word of line letters at its left lift is reached**
(Lemma 14.36; `Reached.append` at the selection of the letters). -/
theorem reached_leftOf_selWord {Lp : ExactFieldPresentation} {Rr : RecordDatum Lp} {lw : Rr.Laws} {m : ℕ} {G : Type}
    [Group G] (Tl : LiftedLetters Rr m G) (rds : Fin m → ℕ) (hrds : ∀ l a, Rr.readerCount (Tl.lo l a) = rds a)
    {Mo : MoritaLines Rr lw} (sel : TSel rds) (W : List (Fin m)) (ρ : G) (hlet : TSel.letters sel = W)
    (hl : ∀ y ∈ Tl.selWord rds hrds sel (leftLift Tl.σ W ρ), Mo.isLine y.1) {c b : Fin Mo.blocks}
    (hc : Tl.Reached Mo ρ c) (hb : Mo.leftOf (Tl.selWord rds hrds sel (leftLift Tl.σ W ρ)) c = some b) :
    Tl.Reached Mo (leftLift Tl.σ W ρ) b := by
  have hmap : (Tl.selWord rds hrds sel (leftLift Tl.σ W ρ)).map Sigma.fst = Tl.word W (leftLift Tl.σ W ρ) :=
    Tl.letters_selWord rds hrds sel _ hlet
  obtain ⟨pos, hpos⟩ := exists_selectedAt _ _ hmap
  refine LiftedLetters.Reached.append hc W pos (fun y hy => ?_) (by rw [hpos]; exact hb)
  rw [← hmap, List.mem_map] at hy
  obtain ⟨y', hy', rfl⟩ := hy
  exact hl y' hy'

/-- **The selected word of a selection of line letters is of lines** when the letters are lines at every lift. -/
theorem isLine_of_selWord {Lp : ExactFieldPresentation} {Rr : RecordDatum Lp} {lw : Rr.Laws} {m : ℕ} {G : Type}
    [Group G] (Tl : LiftedLetters Rr m G) (rds : Fin m → ℕ) (hrds : ∀ l a, Rr.readerCount (Tl.lo l a) = rds a)
    {Mo : MoritaLines Rr lw} (sel : TSel rds) (W : List (Fin m)) (l : G) (hlet : TSel.letters sel = W)
    (hW : ∀ a ∈ W, ∀ l, Mo.isLine (Tl.lo l a)) : ∀ y ∈ Tl.selWord rds hrds sel l, Mo.isLine y.1 := by
  intro y hy
  have hm : y.1 ∈ Tl.word W l := by
    rw [← Tl.letters_selWord rds hrds sel l hlet]
    exact List.mem_map.mpr ⟨y, hy, rfl⟩
  obtain ⟨l', a, ha, he⟩ := exists_of_mem_word W l y.1 hm
  rw [he]
  exact hW a ha l'

set_option maxHeartbeats 35000000 in
/-- **The premises of the support witness at the route after its label segments**
(Lemmas 12.4, 12.5, 14.34, 14.36 and 14.37): at the parameters of `RouteWitnessOpen` and the label
segments of the route, the six parts `routeFIps` of the
further definitions with the facts of the fold at their starts (`hpartsP`); the blocks of the leaves `routeLeafBlk`, of
kind F by `routeLeafBlkF`, with the slot bases `A₀ + t κ`, the ok bases `b₀ + i w`, the bases of the word tokens at the
roots of their combs in the term tables (`termKeyBase`) and the blocks `coreLeafBlockP` of the island cores, read by
`routeLeafBlkProgram` (`routeFold_blockL`) and denoting the supports and output classes of the leaves on the domain of the
fold (`routeFoldLeaves`, the entries of the word nodes by their term tables, `routeLeaves_hIn_of_terms`,
`routeLeaves_hOut_of_terms`; the read caps by their inputs at the tuples whose codes the gate of the carried positions
passes, `hinA`); and the live labellings of the walk read against the replay (`routeFam_hliveA`).
The domain of the fold is the domain of the walk cut by that gate
(`RouteFoldDom.ofZstar`), which passes the support of the record of the text there when it passes every tuple read by
a consistent labelling with a nonzero record (`hliveZ`, `zstar_supp_of_live`). -/
def routeWitnessOpenRest_route
    (st p : Input D → MacroState) (hpos : ∀ a, 0 < (routeRd X).readerCount a) (TP : Input D → TablePieces LO TS)
    (ss : Input D → List CEnd) (rd : Input D → ℕ → ℕ → List (ℕ × ℕ)) (S : Input D → KeySLP)
    (hq₀ : 0 < (routeTDatum X).slotWidth) (hrd : ∀ a, (routeTDatum X).readerCount a ≤ textLabelCount (routeTDatum X))
    (hrL : ∀ a, routeReaders X a ≤ textLabelCount (routeTDatum X))
    (M : MoritaLines (routeTDatum X) (routeTD_laws X (routeTyping X)))
    (hML : M.isLine = EvenDatumCore.nameIsLine (typedNameCarriers (fun n => tablePerm D DL DR C X.fixed X.finite (n,
      false)) (routeNameSort X) (routeLabelledName X (routeTyping X))))
    (hcol : ∀ x, M.isLine x → ∀ i c, ∃ b, 0 < M.mult x i b c) (hrow : ∀ x, M.isLine x → ∀ i b, ∃ c, 0 < M.mult x i b c)
    (op : Fin (routeTDatum X).slotWidth → Fin (routeTDatum X).slotWidth → Fin (routeTDatum X).slotWidth → Fin
      (routeTDatum X).slotWidth) (hop : TwistOperation ((routeTDatum X).sortFrame (le_refl _) Finset.univ) op)
    (couponOutL : Equiv.Perm (ClassVariant D DL DR C) → Fin ((𝐂₀).datum 𝐟 𝐜).signature.coupons → (routeTDatum X).Perms
      → TSel (routeReaders X) → TSel (routeReaders X)) (carries : Fin ((𝐂₀).datum 𝐟 𝐜).signature.coupons → Bool)
    (closeL : ℕ → Bool) (leafFlag : ℕ → Bool) (I : (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).CouponImage (routeMat 𝐂₀ 𝐟 𝐜))
    (couponOut : Fin (𝐂.datum 𝐟 𝐜).signature.coupons → (𝐂.datum 𝐟 𝐜).Perms → SelWord (𝐂.datum 𝐟 𝐜) → SelWord (𝐂.datum 𝐟
      𝐜)) (cl : ℕ → Fin (𝐂.datum 𝐟 𝐜).letters) (tr : Letter → ℕ → ℕ) (trLabel : ℕ)
    (Bm : Equiv.Perm (ClassVariant D DL DR C) → Matrix (𝐂.datum 𝐟 𝐜).Reg (𝐂.datum 𝐟 𝐜).Reg (routeLetters X).K.K)
    (Tr : ReplayTable (routeLetters X).K.K) (NT : NodeTables (𝐂₀.datum 𝐟 𝐜).signature) (states : Set MacroState)
    (Dᵢ : RouteIslandC 𝐂₀ 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) Bm M (routeRail X) (routeTableSide
      X).table Tr NT states) (coreL : ℕ → Bool) (e₀f : (Input D) → OExpr (𝐂₀.datum 𝐟 𝐜).signature [] [])
    (psf : (Input D) → List ℕ)
    (hEf : ∀ ξ, CExpr.expandVars 𝐗 (eraseDecorated (𝐏𝐟 ξ)) (𝐜𝐟 ξ) = some (⟨[], [], e₀f ξ⟩, psf ξ))
    (laws₀ : ((𝐂₀).datum 𝐟 𝐜).Laws) (hcount : ∀ x, 0 < (routeTDatum X).readerCount x)
    (hfam : ∀ m (F : (Fin m → Fin (routeTDatum X).slotWidth) → (routeLetters X).K.K), F ∈ (twPlanarFamily
      (routeCodeLegs X) (routeTwist X (routeTyping X)) 𝔞).functions m → PreservesRelation op (fun a => F a ≠ 0))
    (hmal : IsMalTsev op)
    (hcoK : couponOutL = couponOutLOf (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (routeReaders X)
      (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) 𝐮𝐧 𝐡𝐮𝐧 (routeCouponImage (routeTypedCouponsOf X
      (routeTyping X)) 𝔪 𝔣₀ 𝔣₁ (RingHom.id _) (fun _ => rfl)) (kindCouponOut (routeTDatum X) hcount))
    (hst : ∀ ξ, RouteFamStates X (p ξ) (S ξ) (ss ξ) (rd ξ))
    (hc : ∀ ξ, (routeDecoExpr X (p ξ)).PortsMoved (routeDecoWords X (p ξ)) (eraseDecorated ((𝐏𝐟 ξ))) fun q =>
      (KeyRuns.phiOf PHI[p ξ, S ξ] q.1, q.2))
    (htm : ∀ ξ, TypedMergedL (routeSlotTwistR X) (pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul (CR
      ξ).build.words (liftLeaf (routeTL X) (textLabelCode (routeTDatum X)) (EvenProg.outPC (routeTL X) (routeEx X)
      (eraseDecorated ((𝐏𝐟 ξ)))) ((𝐜𝐟 ξ)) 𝐲₀)) (routeEx X).letterOf (𝐬𝐭𝐚 ξ) ((𝐏𝐟 ξ)) (routeRail X) (compactTurns (CR
      ξ).build (PCW[p ξ, S ξ]).length) (fun o => ((moveOrigins PHI[p ξ, S ξ] (routeOriginTable X (p ξ) hpos)).lookup
      o).getD []) (slotLiftsC (routeTL X) (routeEx X) (eraseDecorated ((𝐏𝐟 ξ))) (turnCoords (routeEx X) (routeLetterCup
      X) (eraseDecorated ((𝐏𝐟 ξ)))) (EvenProg.outPC (routeTL X) (routeEx X) (eraseDecorated ((𝐏𝐟 ξ)))) 1 ((𝐜𝐟 ξ))) ((𝐜𝐟
      ξ)))
    (hsplit : ∀ ξ, WordNodesFit (routeTL X) (routeEx X) (eraseDecorated ((𝐏𝐟 ξ))) (fun _ J off => ((wordKinds
      (routeStripL X) (routeTable X (routeTyping X)).transportLabel J).getD 0 0 ≠ 0 → PathTerm ((((routeFamMerged X p
      hpos TP ss rd S ξ)).1.lookup off).getD (.lit []))) ∧ ((wordKinds (routeStripL X) (routeTable X (routeTyping
      X)).transportLabel J).getD 0 0 = 1 ∨ (wordKinds (routeStripL X) (routeTable X (routeTyping X)).transportLabel
      J).getD 0 0 = 2 → 2 * ((((((routeFamMerged X p hpos TP ss rd S ξ)).1.lookup off).getD (.lit [])).refs.take
      (midRefs ((𝐏𝐟 ξ)).len ((((routeFamMerged X p hpos TP ss rd S ξ)).1.lookup off).getD (.lit [])))).map fun r =>
      ((𝐏𝐟 ξ)).len r.1).sum = (((((routeFamMerged X p hpos TP ss rd S ξ)).1.lookup off).getD (.lit [])).refs.map fun r
      => ((𝐏𝐟 ξ)).len r.1).sum)) 1 ((𝐜𝐟 ξ)) 0)
    (hlifts : ∀ ξ, WordNodesFit (routeTL X) (routeEx X) (eraseDecorated ((𝐏𝐟 ξ))) (fun ρ J off => ∀ q, J = .cup q ∨ J =
      .cap q → (nodeSlotLifts (routeTL X) (routeEx X) (eraseDecorated ((𝐏𝐟 ξ))) (turnCoords (routeEx X) (routeLetterCup
      X) (eraseDecorated ((𝐏𝐟 ξ)))) ρ J).take (decoSelLetters (routeEx X).letterOf ((𝐏𝐟 ξ)) (normAt ((𝐏𝐟 ξ)).len
      ((wordKinds (routeStripL X) (routeTable X (routeTyping X)).transportLabel ((𝐜𝐟 ξ))).getD off 0)
      ((((routeFamMerged X p hpos TP ss rd S ξ)).1.lookup off).getD (.lit [])))).length = runLifts (leftLift (routeTL
      X).σ (outLettersC (routeEx X) (eraseDecorated ((𝐏𝐟 ξ))) J) ρ) ((decoSelLetters (routeEx X).letterOf ((𝐏𝐟 ξ))
      (normAt ((𝐏𝐟 ξ)).len ((wordKinds (routeStripL X) (routeTable X (routeTyping X)).transportLabel ((𝐜𝐟 ξ))).getD off
      0) ((((routeFamMerged X p hpos TP ss rd S ξ)).1.lookup off).getD (.lit [])))).map (routeTL X).σ)) 1 ((𝐜𝐟 ξ)) 0)
    (Xf : Input D → (routeTable X (routeTyping X)).FoldedExtraction)
    (hshapes : ∀ ξ, RouteOwnerShapes (routeTable X (routeTyping X)) (Xf ξ) (routeTableSide X).NT.listOne
      (routeTableSide X).NT.decoder (letterSrcAt (routeTable X (routeTyping X)).transportLabel (routeCoreOf (routeTable
      X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (routeRail X) (routeTable X (routeTyping
      X)).transportLabel (p ξ))
    (hcapR : ∀ ξ, ∀ v ∈ (respellState (p ξ)).1.2.2, ∀ r, v.1 = .inr r → RecipeCapsRead ((routeDeco X (p ξ)).words
      (respellState (p ξ))) ((routeDeco X (p ξ)).raOf (respellState (p ξ))) (routeRail X) (routeEx X) (routeLetterCup
      X) r)
    (hTin : ∀ ξ, ∀ v ∈ (respellState (p ξ)).1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r, (routeTableSide
      X).NT.listOne c.1 = true → ∀ j s, ((routeDeco X (p ξ)).segsAt (respellState (p ξ)) ((routeDeco X (p ξ)).raOf
      (respellState (p ξ)) c.2.1))[j]? = some s → segInFresh (routeTableSide X).NT ((routeDeco X (p ξ)).segsAt
      (respellState (p ξ))) c.1 ((routeDeco X (p ξ)).raOf (respellState (p ξ)) c.2.1) ((routeDeco X (p ξ)).raOf
      (respellState (p ξ)) c.2.2) j = true → s.2.2.1 = false → ∀ leaf fr : ℕ → (routeRd X).Perms, ((routeDeco X (p
      ξ)).memOf (respellState (p ξ)) v s).eval leaf fr = 1)
    (hanc : ∀ {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {p₁ : MacroState} {lab : ℕ
      → List LabelSeg} {r : Recipe}, r.addresses.Nodup → r.TablesOnce p₁.1.1 listOne tsrc → r.Typed p₁.1.1 →
      r.LabelTyped lab p₁.1.1 listOne tsrc → Expr.TablesContinue p₁.1.1 listOne tsrc r → (∀ a, rail (dualLetter a) =
      rail a) → ∀ {e : (ℕ × ℕ) × Bool}, e.1 ∈ Expr.positions p₁.1.1 r → rail (Expr.letterOf p₁.1.1 e.1) = false →
      Expr.CutFree p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1 listOne tsrc rail r) r (Expr.anchorOf p₁.1.1 listOne tsrc
      (Expr.ownerCut p₁.1.1 listOne tsrc rail r) lab r e) ∧ Expr.CutLinked p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1
      listOne tsrc rail r) r (Expr.anchorOf p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1 listOne tsrc rail r) lab r e) e ∧
      (Expr.anchorOf p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1 listOne tsrc rail r) lab r e).1 ∈ Expr.positions p₁.1.1
      r ∧ ((Expr.anchorOf p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1 listOne tsrc rail r) lab r e ∈ Expr.tgtEnds p₁.1.1
      r ∧ Expr.endOut lab (Expr.anchorOf p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1 listOne tsrc rail r) lab r e) =
      false) ∨ Expr.FreeEnd p₁.1.1 listOne tsrc lab r (Expr.anchorOf p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1 listOne
      tsrc rail r) lab r e) ∨ ∃ x ∈ Expr.circleCutsOf p₁.1.1 listOne tsrc rail r, Expr.anchorOf p₁.1.1 listOne tsrc
      (Expr.ownerCut p₁.1.1 listOne tsrc rail r) lab r e = (x, false)))
    (hfree : ∀ {p₁ : MacroState}, TerminalState (routeTable X (routeTyping X)) p₁ → p₁.RouteTyped (routeTable X
      (routeTyping X)) (routeTyping X) → ∀ {v : MacroVertex}, v ∈ (respellState p₁).1.2.2 → ∀ {r : Recipe}, v.1 = .inr
      r → ∀ {ws : WordProgram} {ra : ℕ → ℕ} {cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)} {segs : ℕ → List (ℕ × Bool × Bool × ℕ)}
      {cw cv : ℕ → List AccTerm} {P : DecoProgram} {Xc : CompressedExpansion ((routeDatumAt X (routeTyping X)).datum
      (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)).signature} {letterCup : ∀ a : Letter, OExpr
      ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
      X).K.K)).signature [] [Xc.letterOf a, Xc.letterOf (dualLetter a)]} {carries : Fin ((routeDatumAt X (routeTyping
      X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)).signature.coupons → Bool}
      {tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc} {tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)}
      {tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel ((routeDatumAt X (routeTyping X)).datum
      (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)) AccTerm)} {TableOK : ℕ → ℕ → ℕ → List
      AccTerm → List AccTerm → Option (DecoSel ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters
      X).K) (starRingEnd (routeLetters X).K.K)) AccTerm) → Prop} {chartL : ℕ → Bool} {lab : ℕ → List LabelSeg},
      OwnerStartFacts (routeTableSide X).NT ws ra cutsAt segs cw cv P Xc letterCup carries tabOrig tabSteps tabV
      (routeRail X) TableOK (respellState p₁).1.1 (routeTableSide X).NT.listOne (routeTable X (routeTyping
      X)).transportLabel (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) chartL
      lab r → r.OccEmpty (respellState p₁).1.1 (routeTableSide X).NT.listOne → ∀ {s : (ℕ × ℕ) × Bool}, Expr.FreeEnd
      (respellState p₁).1.1 (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) lab r s → routeRail X
      (Expr.letterOf (respellState p₁).1.1 s.1) = false → Expr.AnchorEnd (respellState p₁).1.1 (routeTableSide
      X).NT.listOne (routeTable X (routeTyping X)).transportLabel r s)
    (hd' : ∀ a, 𝐥𝐨𝐓 (dualLetter a) = (𝐂.datum 𝐟 𝐜).dual (𝐥𝐨𝐓 a))
    (hcup : ∀ ρ a, I.coupon ρ (datumCup (𝐂₀.datum 𝐟 𝐜) (𝐂₀.lo a)) = datumCup (𝐂.datum 𝐟 𝐜) (𝐥𝐨𝐓 (𝐭𝐥 a ρ)))
    (couponLettersT : ∀ k g (su : SelWord (𝐂.datum 𝐟 𝐜)), su.letters = (𝐂.datum 𝐟 𝐜).signature.input k → (couponOut k g
      su).letters = (𝐂.datum 𝐟 𝐜).signature.output k)
    (hcoT : ∀ ρ k g (tu : TSel (routeReaders X)), TSel.letters tu = (𝐂₀.datum 𝐟 𝐜).signature.input k → couponOut
      (I.coupon ρ k) g ((TT).selWord (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X))
      tu (leftLift (TT).σ ((𝐂₀.datum 𝐟 𝐜).signature.input k) ρ)) = (TT).selWord (routeReaders X)
      (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (couponOutL ρ k g tu) (leftLift (TT).σ
      ((𝐂₀.datum 𝐟 𝐜).signature.output k) ρ))
    (hcoL : ∀ ρ k g (tu : TSel (routeReaders X)), TSel.letters tu = (𝐂₀.datum 𝐟 𝐜).signature.input k → TSel.letters
      (couponOutL ρ k g tu) = (𝐂₀.datum 𝐟 𝐜).signature.output k) (hA1 : (routeTwist X (routeTyping X)) 1 = 1)
    (hact : ∀ g, 𝔞 1 g = g) (htabU : ∀ l u v e, (routeTableSide X).table l u v = some e → Expr.Untwisted (TT).σ e)
    (forcedT : ∀ l, l ≠ trLabel → ∀ (u v : Word) (e : OExpr (𝐂₀.datum 𝐟 𝐜).signature (u.map 𝐂₀.lo) (v.map 𝐂₀.lo)),
      (routeTableSide X).table l u v = some e → ∀ (ρ : Equiv.Perm (ClassVariant D DL DR C)) (hU : Expr.Untwisted (TT).σ
      e), ForcedR (𝐂.datum 𝐟 𝐜) (routeTD_laws X (routeTyping X)) (LiftedLetters.typedImage I ρ e hU))
    (lo : ℕ → Letter → Fin (𝐂.datum 𝐟 𝐜).letters) (tp : Letter → ℕ → Fin (𝐂.datum 𝐟 𝐜).signature.coupons)
    (tin : ∀ x N, (𝐂.datum 𝐟 𝐜).signature.input (tp x N) = [lo N x, cl N])
    (tout : ∀ x N, (𝐂.datum 𝐟 𝐜).signature.output (tp x N) = [cl (tr x N), lo N x])
    (capG : ∀ (N : ℕ) (y : Letter), OExpr (𝐂.datum 𝐟 𝐜).signature [lo N y, lo (tr y N) (dualLetter y)] [])
    (Q : Letter → Prop)
    (natural : ∀ x, Q x → ∀ N, (𝐂.datum 𝐟 𝐜).NaturalCoupon (routeTD_laws X (routeTyping X)) (tp x N))
    (keeps : TransportKeepsS couponOut lo cl tp)
    (htrans : ∀ ξ, ∀ (a b : ℕ × Bool) (e : OExpr (𝐂₀.datum 𝐟 𝐜).signature ((portWordAt (eraseDecorated (𝐏𝐟 ξ)) a).map
      𝐂₀.lo) ((portWordAt (eraseDecorated (𝐏𝐟 ξ)) b).map 𝐂₀.lo)), (routeTableSide X).table trLabel (portWordAt
      (eraseDecorated (𝐏𝐟 ξ)) a) (portWordAt (eraseDecorated (𝐏𝐟 ξ)) b) = some e → ∀ (ρ : Equiv.Perm (ClassVariant D DL
      DR C)) (hU : Expr.Untwisted (TT).σ e) (i : ℕ) (fb : Bool), pw (eraseDecorated PTX) i (!fb) = typedWordAt TT 𝐂₀.lo
      𝐭𝐥 (portWordAt (eraseDecorated (𝐏𝐟 ξ)) a) (leftLift (TT).σ ((portWordAt (eraseDecorated (𝐏𝐟 ξ)) a).map 𝐂₀.lo) ρ)
      → TransportNodeT (R := 𝐂.datum 𝐟 𝐜) 𝐥𝐨𝐓 hd' PTX lo cl tr tp tin tout capG Q i (!fb) ⟨_, _,
        LiftedLetters.typedImage I ρ e hU⟩)
    (hroot : ∀ ξ, ∀ Y, (RDX Y) → ∃ (e₀ : OExpr (𝐂₀.datum 𝐟 𝐜).signature [] []) (ps : List ℕ), CExpr.expandVars XE
      (eraseDecorated (𝐏𝐟 ξ)) (𝐜𝐟 ξ) = some (⟨[], [], e₀⟩, ps) ∧ ∃ ℓ : Expr.Labels (𝐂.datum 𝐟 𝐜).Perms (routeReaders X)
      e₀, (𝐂.datum 𝐟 𝐜).LiftConsistentNode (routeTD_laws X (routeTyping X)) (TT).dim (TT).σ ((TT).passage (routeTD_laws
      X (routeTyping X))) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) 𝔞 (routeReaders X) 1 e₀ ℓ ∧ Agrees
      (textLabelCode (routeTDatum X)) hrL e₀ ℓ ps Y ∧ Agrees (textLabelCode (routeTDatum X)) hrL e₀ ℓ (wordCoords
      (eraseDecorated (𝐏𝐟 ξ)) XE (𝐰𝐩𝐟 ξ) (𝐜𝐟 ξ)) (oracleTurns hrd (decoAlg PTX (DTX Y)) (ORX Y) (𝐜𝐟 ξ) 0))
    (hO : ∀ ξ, ∀ Y, (RDX Y) → RouteOracleTyped (R₀ := 𝐂₀.datum 𝐟 𝐜) TT PTX (DTX Y) 𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟)
      (conj := 𝐜)) (routeRail X) (routeTableSide X).table (eraseDecorated (𝐏𝐟 ξ)) trLabel 𝐥𝐨𝐓 𝐭𝐥 (ORX Y) ((𝐈𝐫 ξ) Y) 1
      (𝐜𝐟 ξ) 0)
    (hQs : ∀ ξ, ∀ Y, (RDX Y) → RouteStripFits Dᵢ (eraseDecorated (𝐏𝐟 ξ)) trLabel PTX (DTX Y) (ORX Y) (𝐂₀.lo_dual_datum
      (f := 𝐟) (conj := 𝐜)) (𝐜𝐟 ξ)) (hcore : ∀ ξ, CExpr.CoreTablesIn coreL (isIslandC closeL) (𝐜𝐟 ξ))
    (hsc : ∀ l, Dᵢ.stripL l = true → coreL l = true)
    (hnat : ∀ ξ, ∀ g : CExpr (𝐂₀.datum 𝐟 𝐜).signature, IsLeafC g → (∀ k, g ≠ .occ k) → ∀ {E : Σ u v, OExpr (𝐂₀.datum 𝐟
      𝐜).signature u v} {ps' : List ℕ}, CExpr.expandVars XE (eraseDecorated (𝐏𝐟 ξ)) g = some (E, ps') → CouponsAll
      (NaturalAll TT (routeTwist X (routeTyping X)) (routeTD_laws X (routeTyping X)) (routeMat 𝐂₀ 𝐟 𝐜)) E.2.2)
    (hunt : ∀ ξ, ∀ g : CExpr (𝐂₀.datum 𝐟 𝐜).signature, IsLeafC g → (∀ k, g ≠ .occ k) → ∀ {E : Σ u v, OExpr (𝐂₀.datum 𝐟
      𝐜).signature u v} {ps' : List ℕ}, CExpr.expandVars XE (eraseDecorated (𝐏𝐟 ξ)) g = some (E, ps') → Expr.Untwisted
      (TT).σ E.2.2)
    (hleaf : ∀ ξ, ∀ g : CExpr (𝐂₀.datum 𝐟 𝐜).signature, RouteWalkNode carries (isIslandC closeL) (𝐜𝐟 ξ) g → IsEvalLeaf
      carries (isIslandC closeL) g → ∀ {E : Σ u v, OExpr (𝐂₀.datum 𝐟 𝐜).signature u v} {qs : List ℕ}, CExpr.expandVars
      XE (eraseDecorated (𝐏𝐟 ξ)) g = some (E, qs) → (TT).KeepsSelL (routeReaders X) (routeTD_readerCount_lifted X
      (routeTyping X) _ _ (routePerm X)) couponOutL (routeTD_laws X (routeTyping X)) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X
      (routeTyping X)) 𝔞 E.2.2 ∧ (∀ a ∈ E.1, ∀ l, M.isLine ((TT).lo l a)) ∧ ∀ a ∈ E.2.1, ∀ l, M.isLine ((TT).lo l a))
    (harity : ∀ x, textBlockArity 𝐂 (routePerm X) 𝐂₀ (routeTD_laws X (routeTyping X)) (routeCodeLegs X) 𝐗
      (EvenDatumCore.routeWordsC (routeCutsOf X)) 𝐞 (st x) = ∑ j, LiftedLetters.textWidth (routeLiftedU 𝐂 𝐟 𝐜
      (routePerm X) 𝐂₀) (routeTD_laws X (routeTyping X)) (le_refl _) (𝕎 x).e₀ (CExpr.selectOf 𝐗 (𝕎 x).ws (𝕎 x).hE) j)
    (WL : WordLines M) (hsize : ∀ b, 0 < M.size b) (lawsE : (𝐂.datum 𝐟 𝐜).Laws) (ME : MoritaLines (𝐂.datum 𝐟 𝐜) lawsE)
    (hsizeE : ∀ b, 0 < ME.size b) (Λ : Type) (instΛ : CommGroup Λ) (val : Λ →* (routeLetters X).K.Kˣ)
    (Tb : EvenTables ME hsizeE Λ val) (LB : LedgerOps Λ) (Gl : List ℕ)
    (act_e : inst% Equiv.Perm (ClassVariant D DL DR C) → (𝐂.datum 𝐟 𝐜).Perms → (𝐂.datum 𝐟 𝐜).Perms)
    (envInP : inst% Program ((Input D) × List (Fin (textLabelCount (routeTDatum X)))) (((CExpr (𝐂₀.datum 𝐟 𝐜).signature
      ×
      DecoProgram) × List (Fin (textLabelCount (routeTDatum X)))) × EvenProg.TDBase Tb Gl) (prodBitEncoding (InputBits
      D) (listBitEncoding (finBitEncoding (textLabelCount (routeTDatum X))))) (EvenProg.envLInBits Tb LB Gl (R₀ :=
      𝐂₀.datum 𝐟 𝐜) (d := (textLabelCount (routeTDatum X))))) (letterP : Program (ℕ × Bool) ℕ PB NB)
    (letter_run : inst% ∀ x, letterP.run x = (𝐗.letterOf x).val) (d₀ : ℕ) (code₀ : (𝐂₀.datum 𝐟 𝐜).Perms ↪ Fin d₀)
    (henv : inst% RouteEnvWalks 𝕎 envInP) (h₀ : ∀ x, (𝕎 x).off₀ = 0)
    (islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB)
    (hisl : inst% ∀ t : CExpr (𝐂₀.datum 𝐟 𝐜).signature, islandTokProgram.run t.tokens = (isIslandC closeL) t)
    (topP : inst% Program ((Input D) × List (Fin (routeTDatum X).slotWidth)) (𝐂.datum 𝐟 𝐜).Perms (prodBitEncoding
      (InputBits
      D) (listBitEncoding (finBitEncoding (routeTDatum X).slotWidth))) permsBits)
    (htop : inst% ∀ x (a : Fin (𝔞𝔯 x) → Fin (routeTDatum X).slotWidth), topP.run (x, List.ofFn a) = 𝕥 x a)
    (couponLetters : inst% ∀ ρ k g (tu : TSel (routeReaders X)), tu.letters = ((𝐂₀).datum 𝐟 𝐜).signature.input k →
      (couponOutL ρ k g tu).letters = ((𝐂₀).datum 𝐟 𝐜).signature.output k)
    (couponOutLM : inst% Equiv.Perm (ClassVariant D DL DR C) → Fin (routeSignatureM 𝐂₀ 𝐟 𝐜).coupons → (routeTDatum
      X).Perms →
      TSel (routeReaders X) → TSel (routeReaders X))
    (hco : inst% ∀ ρ k g tu, couponOutLM ρ (((𝐂₀).datum 𝐟 𝐜).embedIdx k) g tu = couponOutL ρ k g tu)
    (φK : (routeLetters X).K.K →+* (routeLetters X).K.K)
    (hφ : ∀ x, (routeLetters X).K.complexEmbedding (φK x) = (routeLetters X).K.complexEmbedding x)
    (hexp : inst% ∀ x, CExpr.expandVars 𝐗 (EvenDatumCore.routeWordsC (routeCutsOf X) (st x)) (𝐞 (st x)) =
      CExpr.expandVars 𝐗
      (𝕎 x).ws (𝕎 x).c) (nP : ℕ)
    (stP : Program (Input D) MacroState (InputBits D) macroStateBits)
    (cutsP : Program (Input D) (List (ℕ × ℕ)) (InputBits D) (listBitEncoding (prodBitEncoding NB NB))) {b : ℕ}
    (NTP : CompileProg.NodeTablePrograms (routeTableSide X).NT b) (SP : Input D → SharedPositions (𝐂₀.datum 𝐟 𝐜))
    (mk : Input D → StartMarks)
    (letterCup : ∀ a : Letter, OExpr (𝐂₀.datum 𝐟 𝐜).signature [] [(𝐗).letterOf a, (𝐗).letterOf (dualLetter a)])
    (PP : Program (Input D) DecoProgram (InputBits D) decoProgramBits)
    (MKP : Program (Input D) (List ((ℕ × ℕ) × ℕ)) (InputBits D) (listBitEncoding (prodBitEncoding (prodBitEncoding NB
      NB) NB))) (WP : Program (Input D) (List GroupWordNode) (InputBits D) (listBitEncoding EvenProg.gwBits))
    (hpos₀ : ∀ a, 0 < (𝐂₀.datum 𝐟 𝐜).readerCount a) (hMK : ∀ x, MKP.run x = (mk x).1)
    (hWP : ∀ x, WP.run x = (SP x).words)
    (KDP : Program (Input D) (List (Fin ((routeTDatum X).letters + 1))) (InputBits D) (kindListBits (routeTDatum
      X).letters)) {Δ Θ : Type} {eΔ : BitEncoding Δ} {eΘ : BitEncoding Θ}
    (Kd : DescLabels (InputBits D) (routeTDatum X).slotWidth (routeFoldR X nP) 𝔞𝔯 eΔ eΘ)
    (TSg : LabelSegment (InputBits D) (routeTDatum X).slotWidth (routeFoldR X nP) 𝔞𝔯) (nb : ℕ)
    (tokP : Program (Input D) ℕ (InputBits D) NB)
    (dirP : Fin nb → Program ((Input D × ℕ) × List (Fin (routeTDatum X).slotWidth)) (Fin (routeFoldR X nP))
      (labelQueryBits (InputBits D) (routeTDatum X).slotWidth) (finBitEncoding (routeFoldR X nP))) {ΛL : Type}
    [instΛL : CommGroup ΛL] {valL : ΛL →* (routeLetters X).K.Kˣ} {lawsTL : (𝐂.datum 𝐟 𝐜).Laws}
    {MTL : MoritaLines (𝐂.datum 𝐟 𝐜) lawsTL} {hsizeTL : ∀ b, 0 < MTL.size b} (TbL : EvenTables MTL hsizeTL ΛL valL)
    (LBL : LedgerOps ΛL) (GlL : List ℕ)
    (leafRP leafOP : Program (WEnvL TbL GlL (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount
      (routeTDatum X)) × WFrame (LiftSt (Equiv.Perm (ClassVariant D DL DR C)) (𝐂.datum 𝐟 𝐜).Perms) (List (Tok (𝐂.datum
      𝐟 𝐜) × (Equiv.Perm (ClassVariant D DL DR C) × Equiv.Perm (ClassVariant D DL DR C))))) (WRes (Fin MTL.blocks →
      TbL.Entry) (List (Tok (𝐂.datum 𝐟 𝐜) × (Equiv.Perm (ClassVariant D DL DR C) × Equiv.Perm (ClassVariant D DL DR
      C))))) (prodBitEncoding (wenvLBits TbL LBL GlL (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))
      (textLabelCount (routeTDatum X))) (wgFrBits (liftStBits (𝐂.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C)))
      (aToksBits (𝐂.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))))) (wgRsBits (aToksBits (𝐂.datum 𝐟 𝐜) (Equiv.Perm
      (ClassVariant D DL DR C))) TbL LBL))
    (islandColP : Program (WEnvL TbL GlL (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount
      (routeTDatum X)) × (WFrame (LiftSt (Equiv.Perm (ClassVariant D DL DR C)) (𝐂.datum 𝐟 𝐜).Perms) (List (Tok (𝐂.datum
      𝐟 𝐜) × (Equiv.Perm (ClassVariant D DL DR C) × Equiv.Perm (ClassVariant D DL DR C)))) × List (Tok (𝐂.datum 𝐟 𝐜) ×
      (Equiv.Perm (ClassVariant D DL DR C) × Equiv.Perm (ClassVariant D DL DR C))))) (Fin MTL.blocks → TbL.Entry)
      (prodBitEncoding (wenvLBits TbL LBL GlL (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount
      (routeTDatum X))) (prodBitEncoding (wgFrBits (liftStBits (𝐂.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C)))
      (aToksBits (𝐂.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C)))) (aToksBits (𝐂.datum 𝐟 𝐜) (Equiv.Perm
      (ClassVariant D DL DR C))))) (colBits TbL LBL))
    (islandTokPL : Program (List CToken) Bool (listBitEncoding ctokenBits) BB)
    (envInPL : Program (Input D × List (Fin (textLabelCount (routeTDatum X)))) (((CExpr (𝐂₀.datum 𝐟 𝐜).signature ×
      DecoProgram) × List (Fin (textLabelCount (routeTDatum X)))) × EvenProg.TDBase TbL GlL) (prodBitEncoding
      (InputBits D) (listBitEncoding (finBitEncoding (textLabelCount (routeTDatum X))))) (EvenProg.envLInBits TbL LBL
      GlL (R₀ := 𝐂₀.datum 𝐟 𝐜) (d := textLabelCount (routeTDatum X)))) (letterPL : Program (ℕ × Bool) ℕ PB NB)
    (letter_runL : ∀ x, letterPL.run x = (𝐗.letterOf x).val) {d₀L : ℕ} (code₀L : (𝐂₀.datum 𝐟 𝐜).Perms ↪ Fin d₀L)
    (CwL ewL By KdL : ℕ) (eSl : BitEncoding (Σ a : Fin (𝐂₀.datum 𝐟 𝐜).letters, Fin (routeReaders X a)))
    (codesP : Program (Input D × List (Fin (routeTDatum X).slotWidth)) (List (Fin (textLabelCount (routeTDatum X))))
      (prodBitEncoding (InputBits D) (listBitEncoding (finBitEncoding (routeTDatum X).slotWidth))) (listBitEncoding
      (finBitEncoding (textLabelCount (routeTDatum X)))))
    (hcodes : ∀ x a, (𝔻 x) a → codesP.run (x, List.ofFn a) = List.ofFn ((𝕎 x).cz ((𝕔 x) a))) {α : Type}
    {eα : BitEncoding α} (toksL toksLs : Program (Input D) (List α) (InputBits D) (listBitEncoding eα))
    (hact1 : ∀ t, 𝔞 t 1 = 1) (bL : ∀ ξ, (𝐓𝐔 ξ) → EvenProg.TDBase TbL GlL)
    (henvL : ∀ ξ z, envInPL.run (ξ, List.ofFn ((𝕎 ξ).cz z)) = ((((𝕎 ξ).c, 𝐏𝐟 ξ), List.ofFn ((𝕎 ξ).cz z)), bL ξ z))
    (yB : ∀ ξ, (𝐓𝐔 ξ) → List (Fin (textLabelCount (routeTDatum X)))) (cB : ∀ ξ, (𝐓𝐔 ξ) → CExpr (𝐂.datum 𝐟 𝐜).signature)
    (PBL : ∀ ξ, (𝐓𝐔 ξ) → DecoProgram) (KB : ∀ ξ, (𝐓𝐔 ξ) → ℕ) (lensL : ∀ ξ, (𝐓𝐔 ξ) → List ℕ)
    (valsL : ∀ ξ, (𝐓𝐔 ξ) → List (𝐂.datum 𝐟 𝐜).Perms)
    (hEB : ∀ ξ z, (𝕎 ξ).D z → EvenProg.EnvBase TbL GlL (textLabelCode (routeTDatum X)) (yB ξ z) (cB ξ z) (𝐏𝐓𝐋 ξ)
      (tdReading (𝐃₀𝐟 ξ (𝐘𝐋 ξ z)) 𝐥𝐨𝐓 𝐮𝐧 𝐡𝐜𝐔 (𝐕𝐋 ξ (𝐘𝐋 ξ z)) (𝐏𝐟 ξ) 𝔞 (𝐊𝐋 ξ)) (lensL ξ z) (valsL ξ z) (KB ξ z)
      (EvenProg.tdEnv TbL GlL (textLabelCode (routeTDatum X)) (PBL ξ z) (cB ξ z) (yB ξ z) (bL ξ z)))
    (WLg : ∀ ξ z, (𝕎 ξ).D z → (𝐖𝐋𝐊) (fun z => 𝐀𝐋 ξ (𝐘𝐋 ξ z)) (fun _ σ => σ.1) CwL ewL (List.ofFn ((𝕎 ξ).cz z)) (𝕎 ξ).c
      (𝐏𝐟 ξ) z (𝕎 ξ).HoutL (isIslandC closeL) (𝐄𝐋 ξ (List.ofFn ((𝕎 ξ).cz z)) (bL ξ z)))
    (LNP SFP : Program (Input D) (List Bool) (InputBits D) (listBitEncoding BB))
    (tdP : Program (Input D) (FoldDefs (routeFoldR X nP)) (InputBits D) (foldDefsBits (routeFoldR X nP)))
    {eA' : BitEncoding CToken} (toksP : Program 𝔈𝔓 (List CToken) 𝔈𝔓𝔅 (listBitEncoding eA'))
    (tagP : Program (𝔈𝔓 × ℕ) ℕ (prodBitEncoding 𝔈𝔓𝔅 NB) NB)
    (htoksE : ∀ x, toksP.run ((𝔼𝔓).run x) = (𝕎 x).c.tokens)
    (frP : Program (𝔈𝔓 × ℕ) (ℕ × ℕ × Equiv.Perm (ClassVariant D DL DR C) × Equiv.Perm (ClassVariant D DL DR C))
      (prodBitEncoding 𝔈𝔓𝔅 NB) (tokFrameBits (liftBits (Equiv.Perm (ClassVariant D DL DR C)))))
    (trProgram : Program (𝔈𝔓 × ℕ) Bool (prodBitEncoding 𝔈𝔓𝔅 NB) BB) {nE : ℕ} (enc : Fin (nE + 1) → Fin (routeFoldR X nP))
    (ℓP : Program (𝔈𝔓 × (ℕ × (ℕ × ℕ))) ℕ (keyInBits 𝔈𝔓𝔅) NB)
    (okvProgram : Program (𝔈𝔓 × ((ℕ × ℕ × Equiv.Perm (ClassVariant D DL DR C) × Equiv.Perm (ClassVariant D DL DR C)) ×
      (ℕ × ℕ × ℕ))) Bool (okvInBits (liftBits (Equiv.Perm (ClassVariant D DL DR C))) 𝔈𝔓𝔅) BB)
    {δ : Type} {eδ : BitEncoding δ} (descsP : Program 𝔈𝔓 (List δ) 𝔈𝔓𝔅 (listBitEncoding eδ))
    {Ξ : Type} [DecidableEq Ξ] (eΞ : BitEncoding Ξ) (ξS : Ξ)
    (locLP stripLP leafLP : Program ℕ Bool NB BB) (ρ₀S σ₀S : Equiv.Perm (ClassVariant D DL DR C))
    (islCP : Program (𝔈 × ℕ) Bool (prodBitEncoding 𝔈𝔅 NB) BB)
    (turnLP : Program (𝔈 × ℕ) ℕ (prodBitEncoding 𝔈𝔅 NB) NB) (cnt : ℕ)
    (tabUP : Program (((ℕ × Equiv.Perm (ClassVariant D DL DR C) × (ℕ × Bool) × ℕ) × 𝔈𝔓) ×
      (ℕ × Fin (Fintype.card ((routeTDatum X).Perms ⋊[actHom (routeSlotTwistR X).act (routeSlotTwistR X).mul]
        Equiv.Perm (ClassVariant D DL DR C))))) ℕ
      (prodBitEncoding (prodBitEncoding (stripSiteBits (prodBitEncoding NB BB)) 𝔈𝔓𝔅)
        (prodBitEncoding NB (finBitEncoding
          (Fintype.card ((routeTDatum X).Perms ⋊[actHom (routeSlotTwistR X).act (routeSlotTwistR X).mul]
            Equiv.Perm (ClassVariant D DL DR C)))))) NB)
    (ℓUP : Program ((ℕ × Equiv.Perm (ClassVariant D DL DR C) × (ℕ × Bool) × ℕ) × 𝔈𝔓) ℕ
      (prodBitEncoding (stripSiteBits (prodBitEncoding NB BB)) 𝔈𝔓𝔅) NB)
    (startK offK : Program (𝔈𝔓 × ℕ) ℕ (prodBitEncoding 𝔈𝔓𝔅 NB) NB)
    (islK coreK islCK : Program (𝔈𝔓 × ℕ) Bool (prodBitEncoding 𝔈𝔓𝔅 NB) BB)
    (inPtK outPtK : Program (𝔈𝔓 × ℕ) (Equiv.Perm (ClassVariant D DL DR C)) (prodBitEncoding 𝔈𝔓𝔅 NB)
      (liftBits (Equiv.Perm (ClassVariant D DL DR C))))
    (ρ₀K σ₀K : Equiv.Perm (ClassVariant D DL DR C)) (nbK nPK nCK : ℕ)
    (CpK : CoreBlockProgs 𝔈𝔓 𝔈𝔓𝔅 (Equiv.Perm (ClassVariant D DL DR C)) nbK nPK nCK)
    (repBK : Fin nCK → Fin nbK) (dcodeK : Fin nPK → Fin (routeFoldR X nP)) (outLeftBK : Fin nPK → Fin nbK)
    (repOK : Fin nCK → Fin nbK)
    (letterZ : Program (ℕ × Bool) ℕ PB NB) (letterZ_run : ∀ x, letterZ.run x = (𝐗.letterOf x).val)
    (h2Z : 2 ≤ (routeTDatum X).slotWidth)
    (ctZ : Program (Input D) (List CToken × WordProgram) (InputBits D)
      (prodBitEncoding (listBitEncoding ctokenBits) (listBitEncoding wordNodeBits)))
    (sdZ : Program (Input D) (SharedPositions (𝐂₀.datum 𝐟 𝐜) × (DecoProgram × List ((ℕ × ℕ) × ℕ))) (InputBits D)
      (sharedDataBits (𝐂₀.datum 𝐟 𝐜)))
    (labZ : Program (Input D) (DecoProgram × (ℕ × ℕ)) (InputBits D)
      (prodBitEncoding decoProgramBits (prodBitEncoding NB NB)))
    (domP : Program (Input D) (RecordFrameCode (routeTDatum X).slotWidth) (InputBits D)
      (recordFrameCodeBits (routeTDatum X).slotWidth))
    (hdomFor : ∀ x, RecordFrameFor (𝔻 x) (domP.run x)) (fbZ : Fin (routeTDatum X).slotWidth)
    (hctZ : ∀ x, ctZ.run x = ((𝕎 x).c.tokens, (𝕎 x).ws))
    (hmkZ : ∀ x, ∀ m ∈ (sdZ.run x).2.2, ∃ a π,
      (CExpr.liftOffsets (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (𝕎 x).ws (𝕎 x).c)[m.2]? = some (some a, π))
    (hliveZ : ∀ x (Y : List (Fin (textLabelCount (𝐂.datum 𝐟 𝐜))))
      (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (𝐂.datum 𝐟 𝐜).Perms (routeReaders X) (𝕎 x).e₀),
      (𝐂.datum 𝐟 𝐜).LiftConsistentNode (routeTD_laws X (routeTyping X)) (TT).dim (TT).σ
          ((TT).passage (routeTD_laws X (routeTyping X))) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) 𝔞
          (routeReaders X) 1 (𝕎 x).e₀ ℓ →
        Agrees (textLabelCode (𝐂.datum 𝐟 𝐜)) hrL (𝕎 x).e₀ ℓ (𝕎 x).ps Y →
        twRecord (𝐂.datum 𝐟 𝐜) (routeTD_laws X (routeTyping X)) TT (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X))
            (routeReaders X) ((TT).liftedReader (routeReaders X) 𝐡𝐫₀) (𝕎 x).e₀ ℓ ≠ 0 →
          (𝐙𝐏).run (x, Y) = true)
    (hpartsP : ∀ x k (hk : k < (𝐏𝐒).length), PreFacts op ((𝐆).Dz x) ((𝐋𝐀) x) ((𝐅𝐈) x ++ (𝐑𝐒) x)
      (((𝐅𝐈) x).length + (((𝐏𝐒).take k).map fun pr => pr.run ((𝔼𝔓).run x)).flatten.length)
      ((𝐏𝐒)[k].run ((𝔼𝔓).run x)))
    {ΛC : Type} [instΛC : CommGroup ΛC] {valC : ΛC →* (routeLetters X).K.Kˣ}
    (htoks : ∀ x, (toksL.run x).length = (𝕎 x).c.tokens.length)
    (htoksLs : ∀ x, (toksLs.run x).length = (𝕎 x).c.tokens.length)
    (hByE : By = sigWordBound (𝐂₀.datum 𝐟 𝐜).signature + 1) (hKdE : KdL = sigWordBound (𝐂₀.datum 𝐟 𝐜).signature + 1)
    (nPc : ℕ) (trCP : Program (Fin M.blocks × (𝔈𝔓 × (ℕ × ℕ × Equiv.Perm (ClassVariant D DL DR C) ×
      Equiv.Perm (ClassVariant D DL DR C)))) (List (ℕ × ℕ × Fin nPc))
      (prodBitEncoding (finBitEncoding M.blocks) (prodBitEncoding 𝔈𝔓𝔅
        (EvenProg.siteDBits (Equiv.Perm (ClassVariant D DL DR C))))) (listBitEncoding (coreTripleBits nPc)))
    (b₁P b₂P βP : Program (𝔈𝔓 × (ℕ × ℕ × Equiv.Perm (ClassVariant D DL DR C) × Equiv.Perm (ClassVariant D DL DR C))) ℕ
      (prodBitEncoding 𝔈𝔓𝔅 (EvenProg.siteDBits (Equiv.Perm (ClassVariant D DL DR C)))) NB)
    (BtP : Program (Input D) ℕ (InputBits D) NB)
    (tInP tOutP : Program (Input D × ℕ) ℕ (prodBitEncoding (InputBits D) NB) NB)
    (isWP : Program (Input D × ℕ) Bool (prodBitEncoding (InputBits D) NB) BB)
    (hvisW : ∀ x (v : 𝕍ʳ x) t, RowVisitsAt (textLabelCode (𝐂.datum 𝐟 𝐜)) 𝔞 (𝕎 x).inProgram (𝕎 x).outP (𝕎 x).ws (𝔸 x)
      (ℍ x) carries (isIslandC closeL) (ℝ x) v t → IsWordNode v.node → (∃ z, (𝔻 x) z) →
        isWP.run (x, EvenProg.rootAt t v.node) = true)
    (hTIn : ∀ x (v : 𝕍ʳ x) t, RowVisitsAt (textLabelCode (𝐂.datum 𝐟 𝐜)) 𝔞 (𝕎 x).inProgram (𝕎 x).outP (𝕎 x).ws (𝔸 x)
      (ℍ x) carries (isIslandC closeL) (ℝ x) v t → IsWordNode v.node →
      ∀ {E : Σ u v, OExpr (𝐂₀.datum 𝐟 𝐜).signature u v} {qs : List ℕ}, CExpr.expandVars 𝐗 (𝕎 x).ws v.node =
        some (E, qs) → ∀ col K z, (𝔻 x) z → (FoldRel (𝔻 x) (fun _ _ => False) (𝐋𝐀 x) (𝐏𝐑 x)
          (termIdx 𝒱 (BtP.run x) (tInP.run (x, EvenProg.rootAt t v.node)) col K) z ↔ 𝐨𝐤𝐑 v.ρ col = true ∧ (𝔻 x) z ∧
            (M.leftOf ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).selWord (routeReaders X) (routeTD_readerCount_lifted X
              (routeTyping X) _ _ (routePerm X)) (((𝔸 x) z).den (v.σ z)) (leftLift (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X)
                𝐂₀).σ E.1 v.ρ)) col).bind ((𝒱).classOf (leftLift (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).σ E.1 v.ρ)) =
                  some K))
    (hletW : ∀ x (v : 𝕍ʳ x) t, RowVisitsAt (textLabelCode (𝐂.datum 𝐟 𝐜)) 𝔞 (𝕎 x).inProgram (𝕎 x).outP (𝕎 x).ws (𝔸 x)
      (ℍ x) carries (isIslandC closeL) (ℝ x) v t → IsWordNode v.node →
      ∀ {E : Σ u v, OExpr (𝐂₀.datum 𝐟 𝐜).signature u v} {qs : List ℕ}, CExpr.expandVars 𝐗 (𝕎 x).ws v.node =
        some (E, qs) → ∀ z, (𝔻 x) z → TSel.letters (((𝔸 x) z).den (v.σ z)) = E.1)
    (hTOut : ∀ x (v : 𝕍ʳ x) t, RowVisitsAt (textLabelCode (𝐂.datum 𝐟 𝐜)) 𝔞 (𝕎 x).inProgram (𝕎 x).outP (𝕎 x).ws (𝔸 x)
      (ℍ x) carries (isIslandC closeL) (ℝ x) v t → IsWordNode v.node →
      ∀ {E : Σ u v, OExpr (𝐂₀.datum 𝐟 𝐜).signature u v} {qs : List ℕ}, CExpr.expandVars 𝐗 (𝕎 x).ws v.node =
        some (E, qs) → ∀ col K z, (𝔻 x) z → (FoldRel (𝔻 x) (fun _ _ => False) (𝐋𝐀 x) (𝐏𝐑 x)
          (termIdx 𝒱 (BtP.run x) (tOutP.run (x, EvenProg.rootAt t v.node)) col K) z ↔ 𝐨𝐤𝐑 v.ρ col = true ∧ (𝔻 x) z ∧
            (M.leftOf ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).selWord (routeReaders X) (routeTD_readerCount_lifted X
              (routeTyping X) _ _ (routePerm X)) (((𝔸 x) z).den ((ℍ x) z v.node (v.y z) v.off v.ρ (v.σ z)))
                (leftLift (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).σ E.2.1 v.ρ)) col).bind ((𝒱).classOf (leftLift
                  (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).σ E.2.1 v.ρ)) = some K))
    (hTLtIn : ∀ x t, isWP.run (x, t) = true → ∀ col K,
      termIdx 𝒱 (BtP.run x) (tInP.run (x, t)) col K < (𝐏𝐑 x).length)
    (hTLtOut : ∀ x t, isWP.run (x, t) = true → ∀ col K,
      termIdx 𝒱 (BtP.run x) (tOutP.run (x, t)) col K < (𝐏𝐑 x).length)
    (okTL : ∀ x (v₁ : 𝕌 x), Fin M.blocks → Fin (𝐦𝐓 x v₁.node) → Fin nE → Prop)
    (dirv : ∀ x, (𝕌 x) → Fin M.blocks → RouteTuples 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (le_refl _)
      𝐗 (𝕎 x).ws (𝕎 x).hE → Fin (nE + 1))
    (hRuleT : ∀ x (v₁ : 𝕌 x) t, RowVisitsAt (textLabelCode (𝐂.datum 𝐟 𝐜)) 𝔞 (𝕎 x).inProgram (𝕎 x).outP (𝕎 x).ws (𝕎 x).AL (𝕎
      x).HoutL carries (isIslandC closeL) (𝕎 x).root v₁ t → ∀ {pp pp' : ℕ × Bool}, v₁.node = .table trLabel pp pp' → ∀
      col z, v₁.suppAt WL (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (routeReaders X) (routeTD_readerCount_lifted X
      (routeTyping X) _ _ (routePerm X)) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) 𝔞 couponOutL hsize
      (textLabelCode (𝐂.datum 𝐟 𝐜)) hrd hrL 𝐗 (𝕎 x).ws (𝕎 x).wp (SelAlg.explicit (routeTDatum X)) (𝕎 x).O (𝕎 x).AL (𝕎
      x).D col z ↔ (𝕎 x).D z ∧ (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).Reached M v₁.ρ col ∧ ∃ a b, 𝐏𝐯 x v₁ a z ∧ dirv x
      v₁ col z = b.castSucc ∧ okTL x v₁ col a b)
    (htabT : ∀ (u v : Word) (e : OExpr (𝐂₀.datum 𝐟 𝐜).signature (u.map 𝐗.letterOf) (v.map 𝐗.letterOf)),
      𝐗.table trLabel u v = some e → ∃ (Y : Word) (N : ℕ), u = Y ++ [(N, false)])
    (hFO : ∀ x (v₁ : 𝕌 x) t, RowVisitsAt (textLabelCode (𝐂.datum 𝐟 𝐜)) 𝔞 (𝕎 x).inProgram (𝕎 x).outP (𝕎 x).ws (𝕎 x).AL (𝕎
      x).HoutL carries (isIslandC closeL) (𝕎 x).root v₁ t → ∀ {pp pp' : ℕ × Bool}, v₁.node = .table trLabel pp pp' → ∀
      col (a : Fin (routeFoldR X nP)) b z, ((𝐆).Dz x) z → (FoldRel ((𝐆).Dz x) (fun _ _ => False) (𝐋𝐀 x) (𝐏𝐑 x)
          ((fun x t (col :
        Fin M.blocks) (a
      : Fin (routeFoldR X nP)) (b : Fin nE) => 𝐛𝐎 x t + (((col : ℕ) * (routeFoldR X nP) + (a : ℕ)) * nE + (b : ℕ))) x
        (EvenProg.rootAt t v₁.node) col
      a b) z ↔ dirv x v₁ col ((𝕔 x) z) = b.castSucc ∧ ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).Reached M v₁.ρ col ∧ ∃ h :
      a.val < 𝐦𝐓 x v₁.node, okTL x v₁ col ⟨a, h⟩ b)))
    (hdata : ∀ x (v : 𝕍ʳ x) t, RowVisitsAt (textLabelCode (𝐂.datum 𝐟 𝐜)) 𝔞 (𝕎 x).inProgram (𝕎 x).outP (𝕎 x).ws (𝔸 x) (ℍ x)
      carries (isIslandC closeL) (ℝ x) v t → (∃ g h, v.node = .comp g h ∧ (isIslandC closeL) (.comp g h) = true) → ∀ σ
      : Equiv.Perm (ClassVariant D DL DR C), CoreLeafData (R := 𝐂.datum 𝐟 𝐜) (M := M) (hsize := hsize) (Λ := ΛC) (val
      := valC) (n := (𝐂₀.datum 𝐟 𝐜).letters) (S := (𝐂₀.datum 𝐟 𝐜).signature) (H := Equiv.Perm (ClassVariant D DL DR C))
      (readers := (routeReaders X)) (d := textLabelCount (𝐂.datum 𝐟 𝐜)) (mv := (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X)
      𝐂₀).moveSel (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X))) 𝐖𝐒 𝐅𝟑 Kd (fun x =>
      𝔻 x) x (𝐏𝐑 x) (𝒱).classes (fun col z => v.suppAt WL (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (routeReaders X)
      (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X))
      𝔞 couponOutL hsize (textLabelCode (𝐂.datum 𝐟 𝐜)) hrd hrL 𝐗 (𝕎 x).ws (𝕎 x).wp (SelAlg.explicit (routeTDatum X)) (𝕆
      x) (𝔸 x) (𝔻 x) col z) (fun col K z => v.outCls (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (routeReaders X)
      (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (textLabelCode (𝐂.datum 𝐟 𝐜)) 𝔞 (𝕎 x).inProgram (𝕎
      x).outP (𝕎 x).ws (𝔸 x) (ℍ x) 𝒱 (𝔻 x) col K z) (𝐛𝐂 x v.node (EvenProg.rootAt t v.node) v.off v.ρ σ)) (copyL : ℕ)
    (hcopy : ∀ x, CExpr.TablesAll (fun l _ _ => l ≠ copyL) (𝕎 x).root.node)
    (htab : ∀ l u w, (𝐗.table l u w).isSome = true → coreL l = false → l ≠ copyL → l = trLabel)
    (htagE : ∀ x t, tagP.run ((𝔼𝔓).run x, t) = (EvenProg.tagELP Tb LB Gl (𝐂₀.datum 𝐟 𝐜)
      (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X))).run ((𝔼).run x, t))
    (hdd : ∀ ξ, routeDead X (p ξ))
    (hcapOff : ∀ ξ, CExpr.CapsOffRailsC (isIslandC closeL) (𝕎 ξ).ws (routeRail X) (𝕎 ξ).c)
    (hshapeR : ∀ ξ z, (𝕎 ξ).D z → WordNodesFit TT 𝐗 (𝕎 ξ).ws (fun ρ J off => ∀ q, J = .cap q →
      railWord (routeRail X) (portWordAt (𝕎 ξ).ws q) = false →
        OracleShapeT (R₀ := 𝐂₀.datum 𝐟 𝐜) TT 𝐂₀.lo 𝐭𝐥 (𝕎 ξ).ws PTX trLabel (fun _ => false)
          (𝐈𝐁 ξ (List.ofFn ((𝕎 ξ).cz z))) (CExpr.cap (S := (𝐂₀.datum 𝐟 𝐜).signature) q) ρ off
          ((ORX (List.ofFn ((𝕎 ξ).cz z))) off)) 1 (𝕎 ξ).c 0)
    (hinA : ∀ ξ (v₁ : 𝕌 ξ) t, RowVisitsAt (textLabelCode (𝐂.datum 𝐟 𝐜)) 𝔞 (𝕎 ξ).inProgram (𝕎 ξ).outP (𝕎 ξ).ws
      (𝕎 ξ).AL (𝕎 ξ).HoutL carries (isIslandC closeL) (𝕎 ξ).root v₁ t → ∀ {w : ℕ × Bool}, v₁.node = .cap w →
      railWord (routeRail X) (portWordAt (𝕎 ξ).ws w) = false → ∀ z, (𝕎 ξ).D z → 𝐙𝐠 ξ z →
        InputCT (R₀ := 𝐂₀.datum 𝐟 𝐜) PTX (DTX (List.ofFn ((𝕎 ξ).cz z))) trLabel (ORX (List.ofFn ((𝕎 ξ).cz z)))
          (𝐈𝐁 ξ (List.ofFn ((𝕎 ξ).cz z))) (CExpr.cap (S := (𝐂₀.datum 𝐟 𝐜).signature) w) v₁.off 1
          (v₁.σ z).1)
    (hown : ∀ ξ Y, RDXh ξ Y → RouteOwnerOpen X TV[ξ] (routeEx X).letterOf 𝐭𝐥 𝐥𝐨𝐓 (routeSlotTwistR X) PVW[ξ, Y] DS[ξ, Y]
      𝐮𝐧 𝐡𝐜𝐔 KZ[ξ, Y] STR[ξ] (textLabelCode (routeTDatum X)) hrd (EvenProg.inPC (routeTL X) (routeEx X) WR[ξ])
      (EvenProg.outPC (routeTL X) (routeEx X) WR[ξ]) (routeTurnCoords X (p ξ)) (routeLetterCup X) 𝐨𝐋 TC[ξ] TF[ξ] NU[ξ]
      PL[ξ] (p ξ) (Xf ξ) (RouteCoupons.routeSm (routeKeyData X (routeTyping X))) Y) :
    RouteWitnessOpenRest X (st := st) (p := p) (hpos := hpos) (TP := TP) (ss := ss) (rd := rd) (S := S) (hq₀ := hq₀)
      (hrd := hrd) (hrL := hrL) (M := M) (hML := hML) (hcol := hcol) (hrow := hrow) (op := op) (hop := hop) (couponOutL
      := couponOutL) (carries := carries) (closeL := closeL) (leafFlag := leafFlag) (I := I) (couponOut := couponOut)
      (cl := cl) (tr := tr) (trLabel := trLabel) (Bm := Bm) (Tr := Tr) (NT := NT) (states := states) (Dᵢ := Dᵢ) (coreL
      := coreL) (e₀f := e₀f) (psf := psf) (hEf := hEf) (laws₀ := laws₀) (hcount := hcount) (hfam := hfam) (hmal :=
      hmal) (hcoK := hcoK) (hst := hst) (hc := hc) (htm := htm) (hsplit := hsplit) (hlifts := hlifts) (Xf := Xf)
      (hshapes := hshapes) (hcapR := hcapR) (hTin := hTin) (hanc := hanc) (hfree := hfree) (hd' := hd') (hcup := hcup)
      (couponLettersT := couponLettersT) (hcoT := hcoT) (hcoL := hcoL) (hA1 := hA1) (hact := hact) (htabU := htabU)
      (forcedT := forcedT) (lo := lo) (tp := tp) (tin := tin) (tout := tout) (capG := capG) (Q := Q) (natural :=
      natural) (keeps := keeps) (htrans := htrans) (hroot := hroot) (hO := hO) (hQs := hQs) (hcore := hcore) (hsc :=
      hsc) (hnat := hnat) (hunt := hunt) (hleaf := hleaf) (harity := harity) (WL := WL) (hsize := hsize) (lawsE :=
      lawsE) (ME := ME) (hsizeE := hsizeE) (Λ := Λ) (instΛ := instΛ) (val := val) (Tb := Tb) (LB := LB) (Gl := Gl) (dE
      := (textLabelCount (routeTDatum X))) (act_e := act_e) (envInP := envInP) (letterP := letterP) (letter_run :=
      letter_run) (codeE := (textLabelCode (routeTDatum X))) (d₀ := d₀) (code₀ := code₀) (henv := henv) (h₀ := h₀)
      (islandTokProgram := islandTokProgram) (hisl := hisl) (topP := topP) (htop := htop)
      (couponLetters := couponLetters) (couponOutLM := couponOutLM) (hco := hco) (φK := φK) (hφ := hφ) (hexp := hexp)
      (r₀ := routeFoldR X nP) (nzr := routeFoldR_neZero X nP) (hqr := routeFoldR_slotWidth X nP) (dfl := routeFoldDfl X
      nP) (W := 𝐖𝐒) (K := Kd.segment) (Lg := 𝐋𝐆) (Ls := 𝐋𝐒) (Dg := 𝐃𝐆) where
  ps := 𝐏𝐒
  hparts := hpartsP
  G := 𝐆
  blkL := fun x c t off ρ σ => routeLeafBlk M.blocks (𝒱).classes (routeFoldR X nP) nE (isIslandC closeL) 𝐁𝐅 𝐛𝐂 𝐛𝐀 𝐛𝐎
    𝐛𝐎𝐮𝐭 𝐛𝐈𝐧
    𝐛𝐎𝐮𝐭 x c t off ρ σ
  blockLP := routeLeafBlkProgram M.blocks (𝒱).classes (routeFoldR X nP) nE tagP (pairProgProgram (InputBits D) 𝔈𝔅 (EvenProg.islELP
    Tb LB Gl
    (𝐂₀.datum 𝐟 𝐜)
      (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X)) islandTokProgram)) 𝐩𝐅 𝐩𝐂 (slotBaseProgram 𝐒𝐀𝐏
        (routeFoldR X nP))
    (okBaseProgram 𝐎𝐊𝐏 toksP tagP (M.blocks * (routeFoldR X nP) * nE)) 𝐛𝐎𝐮𝐭𝐏 𝐛𝐈𝐧𝐏 𝐛𝐎𝐮𝐭𝐏
  blockL := fun x sl q' w hs hl ρ σ => by
    refine (routeFold_blockL M.blocks (𝒱).classes (routeFoldR X nP) nE (fun x => (𝕎 x).c) (fun x => (𝔼).run x)
      (fun x => by
        obtain ⟨P₀, b, h, -⟩ := henv x
        have he0 := routeWalkEnvProgram_run (Tb := Tb) (LB := LB) (Gl := Gl) (R₀ := 𝐂₀.datum 𝐟 𝐜)
          (H := Equiv.Perm (ClassVariant D DL DR C)) (d := textLabelCount (routeTDatum X))
          (T := TT) (act := act_e) (eI := InputBits D) (envInP := envInP) (X := 𝐗)
          (letterP := letterP) (letter_run := letter_run) (code := textLabelCode (routeTDatum X))
          (code₀ := code₀) x _ P₀ b h
        exact ⟨P₀, b, he0.symm⟩) islandTokProgram (isIslandC closeL) hisl
      carries (fun x c t off ρ σ => 𝐩𝐅.run ((𝔼𝔓).run x, (t, off, ρ, σ))) 𝐛𝐂 𝐛𝐎𝐮𝐭 𝐛𝐈𝐧 𝐛𝐎𝐮𝐭 𝐒𝐀 𝐎𝐊 (routeFoldR X nP) 𝔼𝔓 𝕆𝔓
      toksP tagP (pairProgProgram (InputBits D) 𝔈𝔅 (EvenProg.islELP Tb LB Gl (𝐂₀.datum 𝐟 𝐜)
        (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X)) islandTokProgram)) htagE
      (fun x t => by show _ = _; rw [pairEnvProgram_run, pairProgProgram_run]) 𝐩𝐅 𝐩𝐂 𝐒𝐀𝐏 𝐎𝐊𝐏 𝐛𝐎𝐮𝐭𝐏 𝐛𝐈𝐧𝐏
      𝐛𝐎𝐮𝐭𝐏 (fun _ _ _ _ _ _ _ _ => rfl) (fun x sl _ _ _ _ ρ σ => coreBlkOf_run 𝔼𝔓 𝐩𝐂 x sl _ _ ρ σ) (fun _ => rfl)
        (fun _ => rfl)
      𝐡𝐛𝐊 𝐡𝐛𝐊 𝐡𝐛𝐊 x sl q' w hs hl ρ σ).trans ?_
    refine routeLeafBlk_congr_F M.blocks (𝒱).classes (routeFoldR X nP) nE _ _ _ _ _ x sl _ _ ρ σ hl fun hk => ?_
    obtain ⟨P₀, b, h, -⟩ := henv x
    have he0 := routeWalkEnvProgram_run (Tb := Tb) (LB := LB) (Gl := Gl) (R₀ := 𝐂₀.datum 𝐟 𝐜)
      (H := Equiv.Perm (ClassVariant D DL DR C)) (d := textLabelCount (routeTDatum X))
      (T := TT) (act := act_e) (eI := InputBits D) (envInP := envInP) (X := 𝐗)
      (letterP := letterP) (letter_run := letter_run) (code := textLabelCode (routeTDatum X))
      (code₀ := code₀) x _ P₀ b h
    have hsl : (EvenProg.sliceELP Tb LB Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))
        (textLabelCount (routeTDatum X))).run ((𝔼).run x, EvenProg.rootAt q' sl) = sl.tokens :=
      EvenProg.routeSliceELP_root he0.symm hs
    have hnv : nVars sl ≤ sigWordBound (routeRd X).signature + 1 :=
      nVars_le_of_selBound (selBound_of_subAt (routeFamCf_selBound X p hpos S x) hs) hk
    show 𝐩𝐅.run _ = _
    erw [leafBlockFP_run, pairEnvProgram_run (bits := InputBits D) (eE := 𝔈𝔅) (envProgram := 𝔼) (x := x),
      Program.comp_run, projectFirst_run, pairProgProgram_run (bits := InputBits D) (eE := 𝔈𝔅) (x := x), hsl,
      leafTmplTabProgram_run (hF := hk) (hnv := hnv), ← Nat.mul_assoc]
    <;> rfl
  lenL := fun x c t off ρ σ => length_routeFoldLeafBlk (dS := (routeFoldR X nP)) (Vals := List.finRange (routeFoldR X
    nP)) (W := 𝐖𝐒)
    (Kc := Kd) (By := By) (Kd := KdL) (island := isIslandC closeL) (bA := 𝐛𝐀) (bO := 𝐛𝐎) (baseIn := 𝐛𝐈𝐧)
    (baseOut := 𝐛𝐎𝐮𝐭) (bC := 𝐛𝐂)
    (hC := length_coreBlkOf M.blocks nPc (𝒱).classes 𝔼𝔓 trCP b₁P b₂P βP)
    (x := x) (c := c) (t := t) (off := off) (ρ := ρ) (σ := σ) ..
  unionsL := fun x c t off ρ σ df hdf =>
    routeLeafBlk_unions (nb := M.blocks) (nC := (𝒱).classes) (dS := routeFoldR X nP) (nP := nE)
      (island := isIslandC closeL) (bF := 𝐁𝐅) (bC := 𝐛𝐂) 𝐛𝐀 𝐛𝐎 𝐛𝐎𝐮𝐭 𝐛𝐈𝐧 𝐛𝐎𝐮𝐭
      (fun _ _ _ _ _ _ => placeTemplate_unions _ _ _)
      (coreBlkOf_unions M.blocks nPc (𝒱).classes 𝔼𝔓 trCP b₁P b₂P βP) x c t off ρ σ df hdf
  leaves := fun ξ vv tt hvv hleaf' ss' BB rr hrel hB hblk => by
    refine' routeFoldLeavesGated (lab := 𝐋𝐀) (pre := 𝐏𝐑)
      (idxIn := fun x t => wordKeyAt M.blocks (𝒱).classes (𝐛𝐈𝐧 x t))
      (idxOut := fun x t => wordKeyAt M.blocks (𝒱).classes (𝐛𝐎𝐮𝐭 x t))
      (fA := fun x t (a : Fin (routeFoldR X nP)) => 𝐛𝐀 x t + (a : ℕ))
      (fO := fun x t (col : Fin M.blocks) (a : Fin (routeFoldR X nP)) (b : Fin nE) => 𝐛𝐎 x t + (((col : ℕ) * (routeFoldR
        X nP) + (a : ℕ)) * nE +
        (b : ℕ)))
      (hpos := routeReaders_pos X M) (hcount := hcount) (hτ := routeSlotTwistR X) (hΦall := fun _ => Finset.mem_univ _)
      (hτΦ := fun _ _ => by simp) (couponLetters := couponLetters) (hact1 := hact1)
      (hR := (routeSlotTwistR X).twists_readers)
      (hIn := fun x v t hv hw {_ _} hE col K z hz => by
        refine' routeLeaves_hIn_of_terms (lab := 𝐋𝐀) (pre := 𝐏𝐑)
          (Bt := fun x => BtP.run x) (tIn := fun x t => tInP.run (x, t)) (isW := fun x t => isWP.run (x, t)) (ok := 𝐨𝐤𝐑)
          (hok := reachedB_iff _) (hvisW := hvisW) (hTab := hTIn) (x := x) (v := v) (t := t) (col := col) (K := K)
          (z := z) ..
        all_goals assumption)
      (hOut := fun x v t hv hw {_ _} hE col K z hz => by
        refine' routeLeaves_hOut_of_terms (lab := 𝐋𝐀) (pre := 𝐏𝐑)
          (Bt := fun x => BtP.run x) (tOut := fun x t => tOutP.run (x, t)) (isW := fun x t => isWP.run (x, t))
          (ok := 𝐨𝐤𝐑) (hok := reachedB_iff _) (hvisW := hvisW) (hHm := 𝐡𝐇𝐦) (hTab := hTOut) (x := x) (v := v) (t := t)
          (col := col) (K := K)
          (z := z) ..
        all_goals assumption)
      (hInLt := fun x t col K => wordKeyAt_termKeyBase_lt 𝒱 _ _ _ _ (hTLtIn x t) (𝐡𝐫𝐨𝐰𝟎 x) col K)
      (hOutLt := fun x t col K => wordKeyAt_termKeyBase_lt 𝒱 _ _ _ _ (hTLtOut x t) (𝐡𝐫𝐨𝐰𝟎 x) col K)
      (trLabel := trLabel) (mT := 𝐦𝐓) (dS := (routeFoldR X nP)) (hmT := 𝐡𝐦𝐓)
      (okT := okTL) (Pv := 𝐏𝐯) (dirv := dirv) (isTr := fun x t => 𝐢𝐬𝐓𝐫.run (x, t)) (hRuleT := hRuleT)
      (hFA := fun x v₁ t hv pp pp' hn a z hz => by
        obtain ⟨e', he', -⟩ := (𝕎 x).table (routeReaders_pos X M) hcount (routeSlotTwistR X)
          (fun _ => Finset.mem_univ _)
          (fun _ _ => by simp) couponLetters hact1 v₁ hv hn
        obtain ⟨Y₀, N₀, hp⟩ := htabT _ _ e' he'
        have hl := RouteWalkAt.table_lastLetter (𝕎 x) (routeReaders_pos X M) hcount (routeSlotTwistR X)
          (fun _ => Finset.mem_univ _) (fun _ _ => by simp) couponLetters hact1 v₁ hv hn hp ((𝕔 x) z) hz
        have hxT : 𝐗.letterOf (N₀, false) = tableEndLetter 𝐂₀.lo (𝕎 x).ws v₁.node := by
          exact ((congrArg (tableEndLetter 𝐂₀.lo (𝕎 x).ws) hn).trans
            (tableEndLetter_table 𝐂₀.lo (𝕎 x).ws trLabel hp)).symm
        erw [hxT] at hl
        have ht : EvenProg.rootAt t v₁.node < (toksLs.run x).length := by
          have h₁ : t + v₁.node.tokens.length ≤ (𝕎 x).c.tokens.length := hv.end_le
          have h₂ := EvenProg.tokens_length_pos v₁.node
          rw [htoksLs x, EvenProg.rootAt_f]
          omega
        have key := routeSlotFibre_visit (C := 𝐂) (f := 𝐟) (conj := 𝐜) (s := routePerm X)
          (laws := routeTD_laws X (routeTyping X)) (C₀ := 𝐂₀) (A := routeTwist X (routeTyping X)) (act := 𝔞)
          (readers := routeReaders X) (hreaders := routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X))
          (hq := le_refl _) (code := textLabelCode (routeTDatum X)) (hrd := hrd) (hrL := hrL) (M := M) (τ := 𝔱𝔰)
          (X := 𝐗) (Asel := SelAlg.explicit (routeTDatum X)) (Φ := Finset.univ) (words := []) (op := op) (hop := hop)
          (couponOutL := couponOutL) (carries := carries) (island := isIslandC closeL) (arity := 𝔞𝔯) (RW := 𝕎)
          (harity := harity) (Tb := TbL) (LB := LBL) (Gl := GlL) (un := 𝐮𝐧) (hun := 𝐡𝐮𝐧) (leafRP := leafRP)
          (leafOP := leafOP) (islandColP := islandColP) (islandTokProgram := islandTokPL) (bits := InputBits D)
          (envInP := envInPL) (letterP := letterPL) (letter_run := letter_runL) (code₀ := code₀L) (Cw := CwL)
          (ew := ewL) (r := routeFoldR X nP) (hs := routeFoldR_readers X nP) (dl := routeFoldDfl X nP) (eSl := eSl)
          (codesP := codesP) (hunlo := 𝐡𝐮𝐧𝐥𝐨) (hS := routeActsOnSortsR X) (hτ := routeSlotTwistR X) (W := 𝐖𝐒)
          (K := Kd.segment) (Lg := 𝐋𝐆) (Dg := 𝐃𝐆) (Rt := 𝐑𝐭) 𝐓𝐃𝐅 hcodes toksLs x (𝐑𝐒 x) hv ht
          (tableEndLetter 𝐂₀.lo (𝕎 x).ws v₁.node) a a.2 z hz hl
        show FoldRel _ _ _ _ (𝐒𝐀𝐏.run ((𝔼𝔓).run x) + EvenProg.rootAt t v₁.node * routeFoldR X nP + (a : ℕ)) z ↔ _
        rw [Program.comp_run, pairEnvProgram_run, projectFirst_run, EvenProg.addP_run, valueCountProgram_run]
        exact key)
      (hFO := hFO) (hisTr := fun x v₁ t hv pp pp' hn => by
        show 𝐢𝐬𝐓𝐫.run (x, EvenProg.rootAt t v₁.node) = true
        obtain ⟨vb, hs⟩ := hv.subAt
        rw [hn] at hs
        obtain ⟨P₀, b, h, -⟩ := henv x
        rw [routeFIIsTrProgram_run, hn, routeWalkEnv_tokAt_table x h hs]
        simp)
      (hFALt := fun x t ht a => by
        have h2 : (EvenProg.tokAt ((𝔼).run x).1.1.1 t).1 = 2 := by
          change 𝐢𝐬𝐓𝐫.run (x, t) = true at ht
          rw [routeFIIsTrProgram_run] at ht
          simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
          exact ht.1
        obtain ⟨P₀, b, h, -⟩ := henv x
        have he0 := routeWalkEnvProgram_run (Tb := Tb) (LB := LB) (Gl := Gl) (R₀ := 𝐂₀.datum 𝐟 𝐜)
          (H := Equiv.Perm (ClassVariant D DL DR C)) (d := textLabelCount (routeTDatum X))
          (T := TT) (act := act_e) (eI := InputBits D) (envInP := envInP) (X := 𝐗)
          (letterP := letterP) (letter_run := letter_run) (code := textLabelCode (routeTDatum X))
          (code₀ := code₀) x _ P₀ b h
        have hlt := lt_length_of_tokAt_fst (by decide) h2
        rw [he0, EvenProg.envLP_run] at hlt
        have hm : t < ((legMarkersProgram 1 toksLs).run x).length := by
          rw [length_legMarkersP_run, htoksLs x, Nat.mul_one]
          exact hlt
        have hf := uniformFibre_lt (a := a.val) (legMarkersProgram 1 toksLs)
          (List.finRange (routeFoldR X nP)) (𝐋𝐒).lab (𝐋𝐒).queryP
          (𝐋𝐒).read 𝐖𝐒 Kd.segment 𝐋𝐆 𝐃𝐆 𝐑𝐭 (𝐑𝐒 x) x hm (by rw [List.length_finRange]; exact a.isLt)
        rw [List.length_finRange] at hf
        show 𝐒𝐀𝐏.run ((𝔼𝔓).run x) + t * routeFoldR X nP + (a : ℕ) < _
        rw [Program.comp_run, pairEnvProgram_run, projectFirst_run, EvenProg.addP_run, valueCountProgram_run]
        exact hf)
      (hFOLt := fun x t ht col a b => by
        have h2 : (EvenProg.tokAt ((𝔼).run x).1.1.1 t).1 = 2 := by
          change 𝐢𝐬𝐓𝐫.run (x, t) = true at ht
          rw [routeFIIsTrProgram_run] at ht
          simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
          exact ht.1
        obtain ⟨P₀, bb, h, -⟩ := henv x
        have he0 := routeWalkEnvProgram_run (Tb := Tb) (LB := LB) (Gl := Gl) (R₀ := 𝐂₀.datum 𝐟 𝐜)
          (H := Equiv.Perm (ClassVariant D DL DR C)) (d := textLabelCount (routeTDatum X))
          (T := TT) (act := act_e) (eI := InputBits D) (envInP := envInP) (X := 𝐗)
          (letterP := letterP) (letter_run := letter_run) (code := textLabelCode (routeTDatum X))
          (code₀ := code₀) x _ P₀ bb h
        have hlt := lt_length_of_tokAt_fst (by decide) h2
        rw [he0, EvenProg.envLP_run] at hlt
        have ht' : t < (toksP.run ((𝔼𝔓).run x)).length := by
          rw [htoksE x]
          exact hlt
        have htag : tagP.run ((𝔼𝔓).run x, t) = 2 := by
          rw [htagE x t, EvenProg.tagELP_run]
          exact h2
        have hk := okSeg_fold_lt (liftBits (Equiv.Perm (ClassVariant D DL DR C))) enc toksP tagP M.blocks
          (routeFoldR X nP) _ ℓP frP okvProgram ((labelsFibreLenProgram 𝐖𝐒 Kd.segment 𝐅𝟑).comp (projectFirst (InputBits D) 𝔈𝔅)) 𝐏𝐒
          (by simp) (fun e => (𝐅𝐈) e.1)
          (fun e => by
            simp only [Program.comp_run, projectFirst_run]
            exact (length_fibreDefs_labels _ _ _ _).symm) rfl ((𝔼𝔓).run x) ht' htag col.2 a.2 b.2
        have e1 : ((𝔼𝔓).run x).1 = x := by rw [pairEnvProgram_run]
        rw [e1] at hk
        exact hk)
      (Dz := (𝐆).Dz) (Zg := 𝐙𝐠)
      (hDzZ := fun x z h => 𝐆𝐃𝐳 x z h)
      (hlC := length_coreBlkOf M.blocks nPc (𝒱).classes 𝔼𝔓 trCP b₁P b₂P βP)
      (markersP := legMarkersProgram (By + KdL) toksL) (Vals := List.finRange (routeFoldR X nP))
      (labL := (𝐋𝐆).lab) (queryP := (𝐋𝐆).queryP) (read := (𝐋𝐆).read) (W := 𝐖𝐒) (Ls := 𝐋𝐒) (Dg := 𝐃𝐆) (Rt := 𝐑𝐭)
      (Kc := Kd) (rest := 𝐑𝐒) (baseIn := 𝐛𝐈𝐧) (baseOut := 𝐛𝐎𝐮𝐭) (bA := 𝐛𝐀) (bO := 𝐛𝐎) (hlabE := rfl)
      (hpreE := rfl) (hIdxIn := rfl) (hIdxOut := rfl) (hfA := rfl) (hfO := rfl) (hd := routeFoldR_textLabels X nP)
      (hs := routeFoldR_readers X nP) (By := By) (Kd := KdL) (dl := routeFoldDfl X nP) (hBy := fun x v t hv hF => by
        rw [hByE]; exact routeLeaves_hBy (routeFamCf_selBound X p hpos S x) v t hv hF)
      (hKd := fun x v t hv hF => by
        rw [hKdE]; exact routeLeaves_hKd (routeFamCf_selBound X p hpos S x) v t hv hF)
      (hlegs := fun x _ _ hv _ => routeLegs_le_length (toksP := toksL) (htoks := htoks) (x := x) (hv := hv) ..)
      (hlab := fun x _ _ hv _ j hj z hz => by
        refine' routeLegLab_visit (TD := 𝐓𝐃𝐅) (hcodes := hcodes) (x := x) (hv := hv) (j := j) (z := z) ..
        all_goals assumption)
      (hV := fun _ _ _ _ _ _ _ _ _ => List.mem_finRange _)
      (bC := 𝐛𝐂) (hdata := hdata) (hCup := fun x v₁ t hv w hn E qs hE col z _ => by
        have hE₀ := hE
        rw [hn] at hE₀
        obtain ⟨e, he, hEe⟩ := Option.map_eq_some_iff.mp hE₀
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEe
        obtain rfl := Option.some.inj he
        obtain ⟨-, hy, hlet, hlab, hout⟩ := RouteWalkAt.leaf (𝕎 x) (routeReaders_pos X M) hcount (routeSlotTwistR X)
          (fun _ => Finset.mem_univ _) (fun _ _ => by simp) couponLetters hact1 v₁ hv (by rw [hn]; trivial)
          (by rw [hn]; intro k h; cases h) (by rw [hn]; try rfl) hE rfl
        let W₀ := 𝕎 x
        have hden : ∀ z, W₀.D z → (W₀.AL z).den (v₁.σ z) = [] := fun z hz => List.map_eq_nil_iff.mp (hlet z hz)
        have hO : ∀ z, (v₁.outSel (routeReaders X) (textLabelCode
            (𝐂.datum 𝐟 𝐜)) 𝔞 W₀.inProgram W₀.outP W₀.ws W₀.AL W₀.HoutL z) = (W₀.AL z).den (W₀.HoutL z v₁.node
            (v₁.y z) v₁.off v₁.ρ
            ((W₀.AL z).move 1 (permLift (W₀.inProgram v₁.node) v₁.ρ) (v₁.σ z))) := by
          intro z
          simp only [RowVisit.outSel]
          rw [hn]
          try rfl
        have hletO : ∀ z, W₀.D z → TSel.letters (v₁.outSel (routeReaders X) (textLabelCode (𝐂.datum 𝐟 𝐜)) 𝔞 W₀.inProgram
          W₀.outP W₀.ws W₀.AL W₀.HoutL z) =
            (portWordAt W₀.ws w ++ WordNode.dualWord (portWordAt W₀.ws w)).map 𝐂₀.lo := by
          intro z hz
          obtain ⟨ℓ, h1, h2⟩ := hlab z hz
          have h := hout z hz (permLift (W₀.inProgram v₁.node) v₁.ρ) ℓ h1 h2
          rw [hden z hz] at h
          rw [hO z, h]
          exact (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).letters_outSelL couponLetters v₁.ρ _ ℓ [] rfl
        have hlO := fun z hz => isLine_of_selWord (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (routeReaders X)
          (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) _ _ (leftLift (routeLiftedU 𝐂 𝐟 𝐜 (routePerm
            X) 𝐂₀).σ
            ((portWordAt W₀.ws w ++ WordNode.dualWord (portWordAt W₀.ws w)).map 𝐂₀.lo) v₁.ρ) (hletO z hz)
          (W₀.hleaf v₁ hv.row_visits (by rw [hn]; trivial) hE).2.2
        have key := routeAtCup_suppAt_iff (W := WL) (VC := 𝒱) (ws := W₀.ws) (wp := W₀.wp)
          (Asel := SelAlg.explicit (routeTDatum X)) (O := W₀.O) (AL := W₀.AL)
          (I := routeCouponImage (routeTypedCouponsOf X (routeTyping X)) 𝔪 𝔣₀ 𝔣₁ (RingHom.id _) (fun _ => rfl))
          (code := textLabelCode (routeTDatum X)) (hr := hrd) (hrL := hrL) (hpos := hcount) (hsize := hsize)
          (un := 𝐮𝐧) (hun := 𝐡𝐮𝐧) (readers := routeReaders X)
          (hreaders := routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X))
          (inProgram := W₀.inProgram) (outP := W₀.outP) (HoutL := W₀.HoutL) (Dz := W₀.D)
          (hunlo := 𝐡𝐮𝐧𝐥𝐨) (hcons := fun _ => rfl) (mate := 𝔪) (hrow := hrow) (v := v₁)
          (hn := hn) (hE := hE) (hy := hy) (hlet := hlet)
          (hlab := fun z hz => by
            obtain ⟨ℓ, h1, h2⟩ := hlab z hz
            exact ⟨ℓ, h1, by rw [hn] at h2 ⊢; exact h2⟩)
          (hout := fun z hz ℓ hc hag => by
            have h := hout z hz (permLift (W₀.inProgram v₁.node) v₁.ρ) ℓ hc (by rw [hn] at hag ⊢; exact hag)
            rw [hden z hz] at h
            exact (congrArg (fun co => (TT).outSelL (routeReaders X) (routeTD_readerCount_lifted X
              (routeTyping X) _ _ (routePerm X)) co v₁.ρ _ ℓ []) hcoK.symm).trans
              (h.symm.trans (hO z).symm))
          (hdiag := fun z hz => by
            obtain ⟨ℓ, h1, h2⟩ := hlab z hz
            have hQv := RouteWalkAt.visit_q W₀ hact1 v₁ hv z hz
            rw [hn] at hQv
            have hsh := (hQv.1.1.1.2 True.intro (fun _ hq => by cases hq)).2
            have hOr := hQv.1.2 v₁.off le_rfl (Nat.lt_succ_self v₁.off)
            have h := hout z hz (permLift (W₀.inProgram v₁.node) v₁.ρ) ℓ h1 h2
            rw [hden z hz] at h
            erw [hO z, h]
            refine turnDiag_outSelL_readCup _ _ _ _ couponLetters (textLabelCode (routeTDatum X)) hrL
              _ _ hrd _ _ ℓ ((SelAlg.explicit (routeTDatum X)).den (W₀.O z v₁.off)) ?_ ?_
            · rw [hn] at h2
              exact h2
            · rw [hOr] at hsh
              exact turnDiag_oracle_cup _ _ _ _ _ _ _ _ _ (routeFamD₀_dualStarts X p hpos x _ _ _ _ _) hsh)
          (hl := hlO) (hcls := fun z hz _ hc _ hb => LoopCaps.visibleReached_classOf_isSome
            (hc := reached_leftOf_selWord (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (routeReaders X)
              (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) _ _ v₁.ρ (hletO z hz)
              (hlO z hz) hc hb) ..)
          (col := col) (z := z) ..
        erw [← hcoK] at key
        exact key)
      (hCap := fun x v₁ t hv w hn E qs hE col z hZ => by
        have hE₀ := hE
        rw [hn] at hE₀
        obtain ⟨e, he, hEe⟩ := Option.map_eq_some_iff.mp hE₀
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEe
        obtain rfl := Option.some.inj he
        obtain ⟨-, hy, hlet, hlab, -⟩ := RouteWalkAt.leaf (𝕎 x) (routeReaders_pos X M) hcount (routeSlotTwistR X)
          (fun _ => Finset.mem_univ _) (fun _ _ => by simp) couponLetters hact1 v₁ hv (by rw [hn]; trivial)
          (by rw [hn]; intro k h; cases h) (by rw [hn]; try rfl) hE rfl
        let W₀ := 𝕎 x
        have hlI := fun z hz => isLine_of_selWord (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (routeReaders X)
          (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) _ _ (leftLift (routeLiftedU 𝐂 𝐟 𝐜 (routePerm
            X) 𝐂₀).σ
            ((WordNode.dualWord (portWordAt W₀.ws w) ++ portWordAt W₀.ws w).map 𝐂₀.lo) v₁.ρ) (hlet z hz)
          (W₀.hleaf v₁ hv.row_visits (by rw [hn]; trivial) hE).2.1
        have key := routeAtCap_suppAt_iff (W := WL) (VC := 𝒱) (ws := W₀.ws) (wp := W₀.wp)
          (Asel := SelAlg.explicit (routeTDatum X)) (O := W₀.O) (AL := W₀.AL)
          (I := routeCouponImage (routeTypedCouponsOf X (routeTyping X)) 𝔪 𝔣₀ 𝔣₁ (RingHom.id _) (fun _ => rfl))
          (code := textLabelCode (routeTDatum X)) (hr := hrd) (hrL := hrL) (hpos := hcount) (hsize := hsize)
          (un := 𝐮𝐧) (hun := 𝐡𝐮𝐧) (readers := routeReaders X)
          (hreaders := routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X))
          (Dz := fun z => W₀.D z ∧ 𝐙𝐠 x z) (hunlo := 𝐡𝐮𝐧𝐥𝐨) (hcons := fun _ => rfl)
          (mate := 𝔪) (hrow := hrow) (v := v₁)
          (hn := hn) (hE := hE) (hy := fun z hz => hy z hz.1)
          (hlet := fun z hz => hlet z hz.1)
          (hlab := fun z hz => by
            obtain ⟨ℓ, h1, h2⟩ := hlab z hz.1
            exact ⟨ℓ, h1, by rw [hn] at h2 ⊢; exact h2⟩)
          (hwp := fun hr => (turnCoords_cap_of (letterCup := routeLetterCup X) (ws := W₀.ws)
            (cap_eq_readCap_of (X := routeEx X) (letterCap := letterCapOf 𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)))
              (rail := routeRail X) (fun _ => rfl) hr)).trans (readSlots_readCap_of (readSlots_letterCapOf _ _) _))
          (hsl := fun hr z hz => (slots_input_cap_relift (σ := v₁.σ z) (hin := hinA x v₁ t hv hn hr z hz.1 hz.2)).symm)
          (hdiag := fun z hz => turnDiag_relift_cap_at (hD := routeFamD₀_dualStarts X p hpos x _ _ _ _ _)
            (σ := v₁.σ z)
            (hin := hinA x v₁ t hv hn (rowVisits_cap_railWord hv.row_visits (hcapOff x) hn) z hz.1
              hz.2)
            (hshape := by
              have h := wordNodesFit_rowVisits (T := TT) (X := 𝐗) (ws := W₀.ws) (houtP := fun _ => rfl)
                (h := hv.row_visits) (h₀ := hshapeR x z hz.1)
              rw [hn] at h
              simp only [WordNodesFit] at h
              exact h w rfl (rowVisits_cap_railWord hv.row_visits (hcapOff x) hn))) (hl := fun z hz => hlI z hz.1)
          (hcls := fun z hz _ hc _ hb => LoopCaps.visibleReached_classOf_isSome
            (hc := reached_leftOf_selWord (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (routeReaders X)
              (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) _ _ v₁.ρ (hlet z hz.1)
              (hlI z hz.1) hc hb) ..)
          (col := col) (z := z)
        erw [← hcoK] at key
        simp only [RowVisit.suppAt, RowVisit.supp] at key ⊢
        constructor
        · rintro ⟨h1, h2, h3⟩
          obtain ⟨⟨hD, -⟩, K, hR, -, hc⟩ := key.mp ⟨h1, ⟨h2, hZ⟩, h3⟩
          exact ⟨hD, K, hR, hD, hc⟩
        · rintro ⟨hD, K, hR, -, hc⟩
          obtain ⟨h1, ⟨h2, -⟩, h3⟩ := key.mpr ⟨⟨hD, hZ⟩, K, hR, ⟨hD, hZ⟩, hc⟩
          exact ⟨h1, h2, h3⟩)
      (coreL := coreL) (copyL := copyL) (coreT := CExpr.CoreTablesIn coreL (isIslandC closeL))
      (hcoreC := fun _ _ hi h => ⟨CExpr.CoreTablesIn.comp_left h hi, CExpr.CoreTablesIn.comp_right h hi⟩)
      (hcoreT := fun _ _ h => ⟨CExpr.CoreTablesIn.tensor_left h, CExpr.CoreTablesIn.tensor_right h⟩)
      (hcoreL := fun _ _ _ h => CExpr.CoreTablesIn.table h) (hcore := hcore) (hcopy := hcopy)
      (htab := htab) (x := ξ) (v := vv) (t := tt) (σ := ss') (B := BB) (rel := rr) ..
    all_goals assumption
  hliveA := routeFam_hliveA X p hpos TP ss rd S hrd hrL M hML hst (routeFam_hwf X p S ss rd hst)
    (routeFam_hdead X p hdd) (routeFam_hports X p hdd) (routeFam_hty X p S ss rd hst) e₀f psf hEf 𝐡𝐟𝐢𝐭 𝐡𝐐𝐰 Xf
    (routeCompatOpen_route X p hpos TP ss rd S hrd M hst Xf hshapes hcapR hTin
      (fun ρ k' g tu htu => letters_couponOutLOf _ _ _ _ _ _ _
      (routeUntyped_lo X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
        (routePerm X))
      (typedCouponOut_letters (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routeWalk_readerPos X M)) ρ k' g tu htu) hown)
    (fun ξ Y _ => routeFam_hW X p hpos TP ss rd S hst e₀f psf hEf ξ Y)

end Route

end SymPlGH.Record.Direct
