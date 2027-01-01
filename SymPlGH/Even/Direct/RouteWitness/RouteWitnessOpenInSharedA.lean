module

public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessOpenInRoute
public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessOpenRoute
public import SymPlGH.Even.Direct.Route.RouteWordTabInputs
public import SymPlGH.Even.Direct.Route.RouteEnvMarksMk
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryDataRoute
public import SymPlGH.Even.Direct.Route.RouteCodesCast
public import SymPlGH.Even.Direct.RouteCore.RouteCoreHDataCong
public import SymPlGH.Even.Direct.Route.RouteWordTabsWalk
public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessFIParts
public import SymPlGH.Even.Direct.Route.RouteFITokenProgs
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryLegPrograms
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryWalkOf
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkDomain
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryDomR
public import SymPlGH.Even.Direct.RouteCore.RouteCoreAtWitnessAt
public import SymPlGH.Even.Direct.Route.RouteLocLabelsP
public import SymPlGH.Even.Direct.TD.TDStripProg
public import SymPlGH.Even.Direct.Route.RouteLeafLabels
public import SymPlGH.Even.Direct.RouteStrip.RouteStripReads
public import SymPlGH.Even.Direct.RouteStrip.RouteStripOffsets
public import SymPlGH.Even.Direct.RouteStrip.RouteStripEnc
public import SymPlGH.Evaluation.Odd.Record.Core.CoreStripOffsets
public import SymPlGH.Even.Direct.Route.RouteLeafBounds
public import SymPlGH.Even.Direct.Route.RouteFIDirs
public import SymPlGH.Even.Direct.LiftSelReliftProg
public import SymPlGH.Even.Direct.Route.RouteLeafTablesTD
public import SymPlGH.Even.Direct.Route.RouteOwnerTablesL
public import SymPlGH.Even.Direct.Route.RouteFoldBounds
public import SymPlGH.Even.Direct.RouteCore.RouteCoreCtxOpenFields
public import SymPlGH.Even.Direct.Route.RouteHandleRouteKL
public import SymPlGH.Even.Direct.Route.RouteKeptExpands
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryOpenRoute
public import SymPlGH.Util.InstantiatedTerm
public import SymPlGH.Util.InlineProofsAll

/-!
# The shared data of the open inputs at an entry of the route

See Lemma 14.36.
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
  (typed := (hst ξ).typed) (hlabels := (hst ξ).hlabels) (hLC := (hst ξ).hLC) (hshapes := by kernel_exact (hshapes ξ))
      (hstarts :=
    routeOwnerStarts_route X (hT := (hst ξ).hT) (hprobes := (hst ξ).hprobes) (typed := (hst ξ).typed) (hlabels := (hst
      ξ).hlabels) (hLC := (hst ξ).hLC) (hshapes := by kernel_exact (hshapes ξ)) (letterCup := routeLetterCup X) (hcapR
          := hcapR ξ) (hTin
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
    routeLetterCup X) (st := 𝐬𝐭𝐚 ξ) (code := textLabelCode (routeTDatum X)) (y := 𝐲₀) (htm := by kernel_exact (htm ξ))
        (hsplit := by kernel_exact (hsplit
      ξ)) (hlifts := by kernel_exact (hlifts ξ))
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
          (routeSlotTwistR X) (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐓𝐦𝐟 ξ) (𝐖𝐨𝐟 ξ) (𝐰𝐩𝐟 ξ) Y off))) 1 (𝐜𝐟 ξ) 0 from
            by kernel_exact ((routeStrips_stripPairW_route X (hT := (hst ξ).hT) (hprobes := (hst ξ).hprobes)
    (typed := (hst ξ).typed) (hlabels := (hst ξ).hlabels) (hLC := (hst ξ).hLC) (hs := (hst ξ).hshp) (hcups := (hst
      ξ).hcups) (hpos := hpos) (hS := (hst ξ).hS) (TP := TP ξ) (hss := (hst ξ).hss) (hrd := (hst ξ).hrd) (tl := 𝐭𝐥)
      (hdual := 𝐡𝐝𝐮) (hD := routeFamD₀_dualStarts X p hpos ξ Y
        (fun h => (pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul (𝐖𝐬𝐟 ξ) (liftLeaf (routeLiftedU 𝐂 𝐟 𝐜
          (routePerm X) 𝐂₀) (textLabelCode (routeTDatum X)) (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗
            (eraseDecorated (𝐏𝐟 ξ))) (𝐜𝐟 ξ) Y) h).left) (𝐏𝐟 ξ) 𝔞
        (routeKappaL (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (𝐏𝐟 ξ)) (𝐜𝐟 ξ) (𝐦𝐤𝐟 ξ) (𝐖𝐬𝐟 ξ) (𝐏𝐟 ξ)))
      (val := fun m => (pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul (𝐖𝐨𝐟 ξ) (liftLeaf (routeLiftedU 𝐂 𝐟
        𝐜 (routePerm X) 𝐂₀) (textLabelCode (routeTDatum X)) (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗
          (eraseDecorated (𝐏𝐟 ξ))) (𝐜𝐟 ξ) Y) m).left))))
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
attribute [local instance] routeFoldGFintype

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

private theorem env_pair_of_fst {A B D : Type} (e : ((A × DecoProgram) × B) × D)
    {x : A} {p : DecoProgram} {y : B} (h : e.1 = ((x, p), y)) :
    ∃ (P₀ : DecoProgram) (b : D), e = (((x, P₀), y), b) ∧ eraseDecorated P₀ = eraseDecorated p :=
  ⟨p, e.2, Prod.ext h rfl, rfl⟩

/-- **The turn slots of the subterm rooted at a token at the route** (Lemmas 14.36 and 14.37): `routeTurnLU` at the
coordinates of the word nodes at the shape keys of the compressed programs of the route, on the environment of
the walk at the tables of the ledger `LT`. -/
def routeSharedTurnLP {Γ : Type} [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] {k : ℕ}
    {val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ} (LT : RouteEntryLedgerTables X Γ k val) :
    Program (WEnvL LT.Tb LT.Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X)) ×
      ℕ) ℕ (prodBitEncoding (wenvLBits LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm
      (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X))) NB) NB :=
  routeTurnLU LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))
      (textLabelCount (routeTDatum X)) ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X)
      (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d
      Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).keyK (routeRail
      X)) (uWinLP LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))
      (textLabelCount (routeTDatum X)) routeDecProgram ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one
      (routeML X) (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x =>
      (routeFinal_terminal X d Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp
      finite)).keyK (routeRail X))) ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X)
      (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d
      Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).leafKeysR
      (routeRail X)) ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X)
      (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).locKeysR (routeRail X))
    (coordsOfKeyU (𝐂₀.routeExpansion 𝐟 𝐜 (routeRail X) (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one
      (routeML X) (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x =>
      (routeFinal_terminal X d Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp
      finite)).keptTable) (fun ξ => eraseDecorated (routeFamPf X (fun x => ((routeDesignAt X d Cp finite).replay.run
      x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X
      (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping
      X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X
      d Cp finite) ξ)) (fun ξ => (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X)
      (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d
      Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).routeWP
      (routeRail X) (routeFamPf X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML
      X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf :=
      routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide
      X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) ξ)))

/-- **The readings of the word subdivisions of the visited cores at the word offsets at the route**
(Lemma 14.36): `fiStripOffProgram` at the environment of the entry of the route, the leaf test of
the island cores and their
occurrences, the shape `.closure 1`, the bound `sigWordBound + 2` and the turn slots `routeSharedTurnLP`. -/
def routeSharedStripOffP {Γ : Type} [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] {k : ℕ}
    {val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ} (LT : RouteEntryLedgerTables X Γ k val) {d₀' : ℕ}
    (code₀' : inst% ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).Perms ↪ Fin d₀') :
    Program (Input D) (List (ℕ × ℕ × (CoreShape ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one
      (routeML X) (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x =>
      (routeFinal_terminal X d Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp
      finite)).leafNVR (routeRail X) + ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X)
      (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d
      Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).turnKR (routeRail
        X)) *
      (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
      ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).leafNWR (routeRail X) +
      ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
      ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).turnKR (routeRail X)) + 1)
      ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
      ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).leafKOR (routeRail X)) ×
      Option ℕ))) (InputBits D)
      (listBitEncoding (stripDescBits (finTypeBits (CoreShape ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping
      X)).one (routeML X) (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x =>
      (routeFinal_terminal X d Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp
      finite)).leafNVR (routeRail X) + ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X)
      (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d
      Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).turnKR (routeRail
        X)) *
      (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
      ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).leafNWR (routeRail X) +
      ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
      ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).turnKR (routeRail X)) + 1)
      ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
      ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).leafKOR (routeRail X))))))
      :=
  fiStripOffProgram LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))
      (textLabelCount (routeTDatum X)) TT 𝔞 (InputBits D) (routeEnvIn X d Cp finite LT.env) 𝐗 (routeNTPrograms
      X).readLetter
    (readLetter_run_route X (routeNTPrograms X)) (textLabelCode (routeTDatum X)) code₀' (routeIslandTokP X code₀')
      (routeCarry X) (routeLocLP (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
      (routeStripLP (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) LT.leafFlagP 1 1
    (routeIslOccP LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))
      (textLabelCount (routeTDatum X)) (EvenProg.leafTestTokProgram code₀' (routeLocLP (routeTable X (routeTyping X))
      (routeTable X (routeTyping X)).islandLabel) (routeStripLP (routeTable X (routeTyping X)) (routeTable X
      (routeTyping X)).islandLabel) LT.leafFlagP) (routeCarry X))
    (finTypeBits (CoreShape ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X)
      (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d
      Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).leafNVR
      (routeRail X) + ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X)
      (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).turnKR (routeRail X)) *
      (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
      ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).leafNWR (routeRail X) +
      ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
      ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).turnKR (routeRail X)) + 1)
      ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
      ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).leafKOR (routeRail X))))
      (CoreShape.closure 1) (sigWordBound (𝐂₀.datum 𝐟 𝐜).signature + 2) (routeSharedTurnLP X d Cp finite LT)

/-- **The turns at a word offset computed from the codes at the route** (Lemmas 14.36 and 14.37): `turnOffEP`
at the environment of the entry of the route and the selection bound `sigWordBound + 1`. -/
def routeSharedTurnOffP {Γ : Type} [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] {k : ℕ}
    {val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ} (LT : RouteEntryLedgerTables X Γ k val) {d₀' : ℕ}
    (code₀' : inst% ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).Perms ↪ Fin d₀') :
    Program ((Input D × List (Fin (textLabelCount (routeTDatum X)))) × ℕ) (List (Fin (textLabelCount (routeTDatum X))))
      (prodBitEncoding (prodBitEncoding (InputBits D) (listBitEncoding (finBitEncoding (textLabelCount (routeTDatum
      X))))) NB)
      (listBitEncoding (finBitEncoding (textLabelCount (routeTDatum X)))) :=
  turnOffEP LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))
      (textLabelCount (routeTDatum X)) TT 𝔞 (InputBits D) (routeEnvIn X d Cp finite LT.env) 𝐗 (routeNTPrograms
      X).readLetter
    (readLetter_run_route X (routeNTPrograms X)) (textLabelCode (routeTDatum X)) code₀'
    (readerCount_le_textLabelCount (routeTDatum X)) (sigWordBound (𝐂₀.datum 𝐟 𝐜).signature + 1)

/-- **The shared data of the island cores at an entry of the route** (Lemmas 14.36 and 14.37):
`routeCoreSharedR` at the label programs of the local, strip and leaf labels of the island cores of the route
(`routeLocLP`, `routeStripLP`, the leaf flags of the ledger), the frame widths of the legs of the entry, the
consistency, words, matrices and rows of the lifted letters at the weights of the ledger (the keyed tables of
the probes, as at the entry), the caps `0` of the fold of the probes and of the sites, the block `c₀` of the
entry for the default direction, every lift and block admitted,
the strip values of the probes of the entry at the probe tables of the ledger, the
readings of the word subdivisions of the visited cores at the word offsets
(`routeSharedStripOffP`),
and the labels of the readings at the word offsets as the codes of the turns (`stripOffQ` at
`routeSharedTurnOffP` and `routeStripEnc`). -/
def routeCoreSharedE {Γ : Type} [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] {k : ℕ}
    {val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ} (LT : RouteEntryLedgerTables X Γ k val) {d₀' : ℕ}
    (code₀' : inst% ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).Perms ↪ Fin d₀')
    (O : inst% RouteEntryLedgerOpen X d Cp finite LT.env code₀' Γ k val LT)
    :
    RouteCoreShared (d := textLabelCount (routeTDatum X)) (TDd := routeTD X (routeTyping X)) (fd := rangeSection
      (routeLetters X).K) (cj := starRingEnd
      (routeLetters X).K.K) (sV := routePerm X) (laws := routeTD_laws X (routeTyping X)) (Cd := routeDatumAt X
      (routeTyping X)) (railT := routeRail X) (M := routeML X) (RI := routeIslandCReplayOld X (routeTwist_laws X
      (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
      (fun x => (routeFinal_terminal X d Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite)
      (route_shapes_at X d Cp finite)) (Tb := LT.Tb) (LB := EvenProg.scalarLedgerOps Γ k) (Gl := LT.Gl) (eI := InputBits
      D) (r := (routeFoldR X (routeWitnessNP X d Cp finite LT.Pt))) :=
  routeCoreSharedR X d Cp finite LT (r := (routeFoldR X (routeWitnessNP X d Cp finite LT.Pt))) (locLP := routeLocLP
      (routeTable X (routeTyping X)) (routeTable X
      (routeTyping X)).islandLabel) (stripLP := routeStripLP (routeTable X (routeTyping X)) (routeTable X (routeTyping
      X)).islandLabel) (leafLP := LT.leafFlagP) (K0 := 0) (K1 := 0) (Cw := O.legCw) (ew := O.legEw) (stripVPL :=
      EvenProg.stripVPKL LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))
      (textLabelCount (routeTDatum X)) LT.Pt ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML
      X) (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X
      d Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).keyK (routeRail
      X)) (TT) 𝐮𝐧 𝔞 (EvenProg.slotLBits (𝐂₀.datum 𝐟 𝐜).letters (routeReaders X)) (TT).σ (routeIslandCReplayOld X
      (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp
      finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite x).wellFormed.recipes) (routeFinal_typed X d
      Cp finite) (route_shapes_at X d Cp finite)).far (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one
      (routeML X) (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x =>
      (routeFinal_terminal X d Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp
      finite)).dualL (routeLetterFinProgram 𝐂₀) (EvenProg.capPortTabProgram ((routeIslandCReplayOld X (routeTwist_laws X
      (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
      (fun x => (routeFinal_terminal X d Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite)
      (route_shapes_at X d Cp finite)).keyK (routeRail X)) (nextCapL (routeIslandCReplayOld X (routeTwist_laws X
      (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
      (fun x => (routeFinal_terminal X d Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite)
      (route_shapes_at X d Cp finite)).nextPort ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML
      X) (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X
      d Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).keyK (routeRail
      X)))) (routeLetterMapProgram 𝐂 𝐮𝐧) (slotMapProgram (EvenProg.slotLBits (𝐂₀.datum 𝐟 𝐜).letters (routeReaders X))
      (untypeLetter (R := routeTDatum X) (R₀ := (𝐂₀.datum 𝐟 𝐜))
      (routeReaders X) 𝐮𝐧 𝐡𝐮𝐧)) (slotMapProgram (EvenProg.slotLBits (𝐂₀.datum 𝐟 𝐜).letters (routeReaders X)) (untypeLetter
      (R := routeTDatum X) (R₀ := (𝐂₀.datum 𝐟 𝐜))
      (routeReaders X) 𝐮𝐧 𝐡𝐮𝐧)) (gateTabPL LT.Pt (EvenProg.scalarLedgerOps Γ k) ((routeIslandCReplayOld X
      (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp
      finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite x).wellFormed.recipes) (routeFinal_typed X d
      Cp finite) (route_shapes_at X d Cp finite)).keyK (routeRail X)) (gateHL (laws := (routeTD_laws X (routeTyping X)))
      (R₀ := 𝐂₀.datum 𝐟 𝐜) (TT) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) (routeReaders X)
      (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (routeMLs X) LT.Pt (routeIslandCReplayOld X
      (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp
      finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite x).wellFormed.recipes) (routeFinal_typed X d
      Cp finite) (route_shapes_at X d Cp finite)).far (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one
      (routeML X) (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x =>
      (routeFinal_terminal X d Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp
      finite)).dualL (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X)
      (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).nextPort
      (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
      ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).gate (fun a Q =>
      (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
      ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).gateLabelsL (act := 𝔞)
      (routeReaders
      X) (fun t => copySlotConj_apply_one _ _ t) a Q) ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one
      (routeML X) (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x =>
      (routeFinal_terminal X d Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp
      finite)).keyK (routeRail X)) ((EvenProg.scalarLedgerOps Γ k).wt))) (idTabPL LT.Pt (EvenProg.scalarLedgerOps Γ k)
      (EvenProg.slotLBits (𝐂₀.datum 𝐟 𝐜).letters (routeReaders X)) (idProbeHL (laws := (routeTD_laws X (routeTyping X)))
      (R₀ := 𝐂₀.datum 𝐟 𝐜) (TT) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) (routeReaders X)
      (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (routeMLs X) LT.Pt ((EvenProg.scalarLedgerOps Γ
      k).wt))) (idLTabPL LT.Pt (EvenProg.scalarLedgerOps Γ k) ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping
      X)).one (routeML X) (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x =>
      (routeFinal_terminal X d Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp
      finite)).keyK (routeRail X)) (idLHL (laws := (routeTD_laws X (routeTyping X))) (R₀ := 𝐂₀.datum 𝐟 𝐜) (TT) (routeMat
      𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _
      (routePerm X)) (routeMLs X) LT.Pt ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X)
      (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d
      Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).keyK (routeRail
      X)) ((EvenProg.scalarLedgerOps Γ k).wt))) (gateWBL LT.Pt (EvenProg.scalarLedgerOps Γ k) ((routeIslandCReplayOld X
      (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp
      finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite x).wellFormed.recipes) (routeFinal_typed X d
      Cp finite) (route_shapes_at X d Cp finite)).keyK (routeRail X)) (gateHL (laws := (routeTD_laws X (routeTyping X)))
      (R₀ := 𝐂₀.datum 𝐟 𝐜) (TT) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) (routeReaders X)
      (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (routeMLs X) LT.Pt (routeIslandCReplayOld X
      (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp
      finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite x).wellFormed.recipes) (routeFinal_typed X d
      Cp finite) (route_shapes_at X d Cp finite)).far (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one
      (routeML X) (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x =>
      (routeFinal_terminal X d Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp
      finite)).dualL (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X)
      (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).nextPort
      (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
      ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).gate (fun a Q =>
      (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
      ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).gateLabelsL (act := 𝔞)
      (routeReaders
      X) (fun t => copySlotConj_apply_one _ _ t) a Q) ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one
      (routeML X) (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x =>
      (routeFinal_terminal X d Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp
      finite)).keyK (routeRail X)) ((EvenProg.scalarLedgerOps Γ k).wt))) (idWBL LT.Pt (EvenProg.scalarLedgerOps Γ k)
      (idProbeHL (laws := (routeTD_laws X (routeTyping X))) (R₀ := 𝐂₀.datum 𝐟 𝐜) (TT) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X
      (routeTyping X)) (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (routeMLs X)
      LT.Pt ((EvenProg.scalarLedgerOps Γ k).wt))) (uWinLP LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (𝐂₀.datum 𝐟 𝐜)
      (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X)) routeDecProgram ((routeIslandCReplayOld X
      (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp
      finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite x).wellFormed.recipes) (routeFinal_typed X d
      Cp finite) (route_shapes_at X d Cp finite)).keyK (routeRail X)))) (wt := (EvenProg.scalarLedgerOps Γ k).wt) (Cons :=
      (TT).consTL (routeTD_laws X (routeTyping X))
      (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) 𝔞
      (routeReaders X)) (lift := (TT).σ) (ty := fun w l => (TT).word w l) (lmatL := (TT).lmatTL (routeTD_laws X
      (routeTyping X)) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X))
      (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (routeMLs X)) (prowL :=
      (TT).prowTL (routeTD_laws X (routeTyping X)) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X))
      (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (routeMLs X)) (inLP :=
      EvenProg.routeInFrLP LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (𝐂₀.datum 𝐟 𝐜)
      (Equiv.Perm (ClassVariant D DL DR C))
      (textLabelCount (routeTDatum X))
      (aToksBits (𝐂.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))) (routeSitesLP LT.Tb (EvenProg.scalarLedgerOps Γ k)
      LT.Gl
      (𝐂₀.datum 𝐟 𝐜) (textLabelCount (routeTDatum X)) TT 𝐮𝐧 𝔞 code₀' (routeLocLP (routeTable X (routeTyping X))
      (routeTable X (routeTyping X)).islandLabel) (routeStripLP (routeTable X (routeTyping X)) (routeTable X
      (routeTyping X)).islandLabel) 0)
      (moveRtProgram TT (𝐂₀.datum 𝐟 𝐜).readerCount
        (routeTD_readerCount_lifted X (routeTyping X) 𝐟 𝐜 (routePerm X)) 𝐮𝐧 𝐡𝐮𝐧 𝔞)
      (𝐂₀.datum 𝐟 𝐜).readerCount (fun x : (Σ a : Fin (𝐂.datum 𝐟 𝐜).letters,
      Fin ((𝐂.datum 𝐟 𝐜).readerCount a)) => (⟨𝐮𝐧 x.1, finCongr (𝐡𝐮𝐧 x.1) x.2⟩ : Σ a : Fin (𝐂₀.datum 𝐟 𝐜).letters,
      Fin ((𝐂₀.datum 𝐟 𝐜).readerCount a))) ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X)
      (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d
      Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).leafKOR
      (routeRail X)) (termToksProgram (𝐂.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))))
      (hcap := routeWitnessNP_shapeCap_le X d Cp finite LT.Pt) (dD := (0, 0, O.c₀)) (sP := routeSharedStripOffP X d Cp
      finite LT code₀') (valsS := (Finset.univ : Finset (Option (Fin (textLabelCount (routeTDatum X))))).toList.map
      (routeStripEnc X (routeWitnessNP X d Cp finite LT.Pt)))
      (stripQ := stripOffQ (routeSharedTurnOffP X d Cp finite LT code₀') (sigWordBound (𝐂₀.datum 𝐟 𝐜).signature + 2)
      (routeStripEnc X (routeWitnessNP X d Cp finite LT.Pt))) (hlocL := routeLocLP_run
      (routeTable X
      (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (hstripL := routeStripLP_run (routeTable X
      (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (hleafL := fun l => (O.hleafFL l).trans (congrFun
      (leafOfCore_eq_coreLeafL _) l)) (ok := fun _ _ => True)

/-- The congruence of the segment of the terms of the remaining inputs of the support witness. -/
def RouteWitnessTSgCongAt (st p : Input D → MacroState)
    (hpos : inst% ∀ a, 0 < (routeRd X).readerCount a)
    (TP : inst% Input D → TablePieces LO TS)
    (ss : inst% Input D → List CEnd)
    (rd : inst% Input D → ℕ → ℕ → List (ℕ × ℕ))
    (S : inst% Input D → KeySLP)
    (hq₀ : inst% 0 < (routeTDatum X).slotWidth)
    (hrd : inst% ∀ a, (routeTDatum X).readerCount a ≤ textLabelCount (routeTDatum X))
    (hrL : inst% ∀ a, routeReaders X a ≤ textLabelCount (routeTDatum X))
    (M : inst% MoritaLines (routeTDatum X) (routeTD_laws X (routeTyping X)))
    (hML : inst% M.isLine = EvenDatumCore.nameIsLine (typedNameCarriers (fun n => tablePerm D DL DR C X.fixed
      X.finite (n,
      false)) (routeNameSort X) (routeLabelledName X (routeTyping X))))
    (hcol : inst% ∀ x, M.isLine x → ∀ i c, ∃ b, 0 < M.mult x i b c)
    (hrow : inst% ∀ x, M.isLine x → ∀ i b, ∃ c, 0 < M.mult x i b c)
    (op : inst% Fin (routeTDatum X).slotWidth → Fin (routeTDatum X).slotWidth → Fin (routeTDatum X).slotWidth → Fin
      (routeTDatum X).slotWidth)
    (hop : inst% TwistOperation ((routeTDatum X).sortFrame (le_refl _) Finset.univ) op)
    (couponOutL : inst% Equiv.Perm (ClassVariant D DL DR C) → Fin ((𝐂₀).datum 𝐟 𝐜).signature.coupons → (routeTDatum
      X).Perms
      → TSel (routeReaders X) → TSel (routeReaders X))
    (carries : inst% Fin ((𝐂₀).datum 𝐟 𝐜).signature.coupons → Bool)
    (closeL : inst% ℕ → Bool)
    (leafFlag : inst% ℕ → Bool)
    (I : inst% (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).CouponImage (routeMat 𝐂₀ 𝐟 𝐜))
    (couponOut : inst% Fin (𝐂.datum 𝐟 𝐜).signature.coupons → (𝐂.datum 𝐟 𝐜).Perms → SelWord (𝐂.datum 𝐟 𝐜) → SelWord
      (𝐂.datum
      𝐟 𝐜))
    (cl : inst% ℕ → Fin (𝐂.datum 𝐟 𝐜).letters)
    (tr : inst% Letter → ℕ → ℕ)
    (trLabel : inst% ℕ)
    (Bm : inst% Equiv.Perm (ClassVariant D DL DR C) → Matrix (𝐂.datum 𝐟 𝐜).Reg (𝐂.datum 𝐟 𝐜).Reg (routeLetters X).K.K)
    (Tr : inst% ReplayTable (routeLetters X).K.K)
    (NT : inst% NodeTables (𝐂₀.datum 𝐟 𝐜).signature)
    (states : inst% Set MacroState)
    (Dᵢ : inst% RouteIslandC 𝐂₀ 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) Bm M (routeRail X) (routeTableSide
      X).table Tr NT states)
    (coreL : inst% ℕ → Bool)
    (e₀f : inst% (Input D) → OExpr (𝐂₀.datum 𝐟 𝐜).signature [] [])
    (psf : inst% (Input D) → List ℕ)
    (hEf : inst% ∀ ξ, CExpr.expandVars 𝐗 (eraseDecorated (𝐏𝐟 ξ)) (𝐜𝐟 ξ) = some (⟨[], [], e₀f ξ⟩, psf ξ))
    (laws₀ : inst% ((𝐂₀).datum 𝐟 𝐜).Laws)
    (hcount : inst% ∀ x, 0 < (routeTDatum X).readerCount x)
    (hfam : inst% ∀ m (F : (Fin m → Fin (routeTDatum X).slotWidth) → (routeLetters X).K.K), F ∈ (twPlanarFamily
      (routeCodeLegs X) (routeTwist X (routeTyping X)) 𝔞).functions m → PreservesRelation op (fun a => F a ≠ 0))
    (hmal : inst% IsMalTsev op)
    (hcoK : inst% couponOutL = couponOutLOf (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (routeReaders X)
      (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) 𝐮𝐧 𝐡𝐮𝐧 (routeCouponImage (routeTypedCouponsOf X
      (routeTyping X)) 𝔪 𝔣₀ 𝔣₁ (RingHom.id _) (fun _ => rfl)) (kindCouponOut (routeTDatum X) hcount))
    (hst : inst% ∀ ξ, RouteFamStates X (p ξ) (S ξ) (ss ξ) (rd ξ))
    (hc : inst% ∀ ξ, (routeDecoExpr X (p ξ)).PortsMoved (routeDecoWords X (p ξ)) (eraseDecorated ((𝐏𝐟 ξ))) fun q =>
      (KeyRuns.phiOf PHI[p ξ, S ξ] q.1, q.2))
    (htm : inst% ∀ ξ, TypedMergedL (routeSlotTwistR X) (pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul (CR
      ξ).build.words (liftLeaf (routeTL X) (textLabelCode (routeTDatum X)) (EvenProg.outPC (routeTL X) (routeEx X)
      (eraseDecorated ((𝐏𝐟 ξ)))) ((𝐜𝐟 ξ)) 𝐲₀)) (routeEx X).letterOf (𝐬𝐭𝐚 ξ) ((𝐏𝐟 ξ)) (routeRail X) (compactTurns (CR
      ξ).build (PCW[p ξ, S ξ]).length) (fun o => ((moveOrigins PHI[p ξ, S ξ] (routeOriginTable X (p ξ) hpos)).lookup
      o).getD []) (slotLiftsC (routeTL X) (routeEx X) (eraseDecorated ((𝐏𝐟 ξ))) (turnCoords (routeEx X)
      (routeLetterCup X) (eraseDecorated ((𝐏𝐟 ξ)))) (EvenProg.outPC (routeTL X) (routeEx X) (eraseDecorated ((𝐏𝐟 ξ))))
      1 ((𝐜𝐟 ξ))) ((𝐜𝐟 ξ)))
    (hsplit : inst% ∀ ξ, WordNodesFit (routeTL X) (routeEx X) (eraseDecorated ((𝐏𝐟 ξ))) (fun _ J off => ((wordKinds
      (routeStripL X) (routeTable X (routeTyping X)).transportLabel J).getD 0 0 ≠ 0 → PathTerm ((((routeFamMerged X p
      hpos TP ss rd S ξ)).1.lookup off).getD (.lit []))) ∧ ((wordKinds (routeStripL X) (routeTable X (routeTyping
      X)).transportLabel J).getD 0 0 = 1 ∨ (wordKinds (routeStripL X) (routeTable X (routeTyping X)).transportLabel
      J).getD 0 0 = 2 → 2 * ((((((routeFamMerged X p hpos TP ss rd S ξ)).1.lookup off).getD (.lit [])).refs.take
      (midRefs ((𝐏𝐟 ξ)).len ((((routeFamMerged X p hpos TP ss rd S ξ)).1.lookup off).getD (.lit [])))).map fun r =>
      ((𝐏𝐟 ξ)).len r.1).sum = (((((routeFamMerged X p hpos TP ss rd S ξ)).1.lookup off).getD (.lit [])).refs.map fun r
      => ((𝐏𝐟 ξ)).len r.1).sum)) 1 ((𝐜𝐟 ξ)) 0)
    (hlifts : inst% ∀ ξ, WordNodesFit (routeTL X) (routeEx X) (eraseDecorated ((𝐏𝐟 ξ))) (fun ρ J off => ∀ q, J = .cup
      q ∨ J
      = .cap q → (nodeSlotLifts (routeTL X) (routeEx X) (eraseDecorated ((𝐏𝐟 ξ))) (turnCoords (routeEx X)
      (routeLetterCup X) (eraseDecorated ((𝐏𝐟 ξ)))) ρ J).take (decoSelLetters (routeEx X).letterOf ((𝐏𝐟 ξ)) (normAt
      ((𝐏𝐟 ξ)).len ((wordKinds (routeStripL X) (routeTable X (routeTyping X)).transportLabel ((𝐜𝐟 ξ))).getD off 0)
      ((((routeFamMerged X p hpos TP ss rd S ξ)).1.lookup off).getD (.lit [])))).length = runLifts (leftLift (routeTL
      X).σ (outLettersC (routeEx X) (eraseDecorated ((𝐏𝐟 ξ))) J) ρ) ((decoSelLetters (routeEx X).letterOf ((𝐏𝐟 ξ))
      (normAt ((𝐏𝐟 ξ)).len ((wordKinds (routeStripL X) (routeTable X (routeTyping X)).transportLabel ((𝐜𝐟 ξ))).getD
      off 0) ((((routeFamMerged X p hpos TP ss rd S ξ)).1.lookup off).getD (.lit [])))).map (routeTL X).σ)) 1 ((𝐜𝐟 ξ))
      0)
    (Xf : inst% Input D → (routeTable X (routeTyping X)).FoldedExtraction)
    (hshapes : inst% ∀ ξ, RouteOwnerShapes (routeTable X (routeTyping X)) (Xf ξ) (routeTableSide X).NT.listOne
      (routeTableSide X).NT.decoder (letterSrcAt (routeTable X (routeTyping X)).transportLabel (routeCoreOf
      (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (routeRail X) (routeTable X
      (routeTyping X)).transportLabel (p ξ))
    (hcapR : inst% ∀ ξ, ∀ v ∈ (respellState (p ξ)).1.2.2, ∀ r, v.1 = .inr r → RecipeCapsRead ((routeDeco X (p ξ)).words
      (respellState (p ξ))) ((routeDeco X (p ξ)).raOf (respellState (p ξ))) (routeRail X) (routeEx X) (routeLetterCup
      X) r)
    (hTin : inst% ∀ ξ, ∀ v ∈ (respellState (p ξ)).1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r, (routeTableSide
      X).NT.listOne c.1 = true → ∀ j s, ((routeDeco X (p ξ)).segsAt (respellState (p ξ)) ((routeDeco X (p ξ)).raOf
      (respellState (p ξ)) c.2.1))[j]? = some s → segInFresh (routeTableSide X).NT ((routeDeco X (p ξ)).segsAt
      (respellState (p ξ))) c.1 ((routeDeco X (p ξ)).raOf (respellState (p ξ)) c.2.1) ((routeDeco X (p ξ)).raOf
      (respellState (p ξ)) c.2.2) j = true → s.2.2.1 = false → ∀ leaf fr : ℕ → (routeRd X).Perms, ((routeDeco X (p
      ξ)).memOf (respellState (p ξ)) v s).eval leaf fr = 1)
    (hanc : inst% ∀ {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {p₁ : MacroState}
      {lab : ℕ
      → List LabelSeg} {r : Recipe}, r.addresses.Nodup → r.TablesOnce p₁.1.1 listOne tsrc → r.Typed p₁.1.1 →
      r.LabelTyped lab p₁.1.1 listOne tsrc → Expr.TablesContinue p₁.1.1 listOne tsrc r → (∀ a, rail (dualLetter a) =
      rail a) → ∀ {e : (ℕ × ℕ) × Bool}, e.1 ∈ Expr.positions p₁.1.1 r → rail (Expr.letterOf p₁.1.1 e.1) = false →
      Expr.CutFree p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1 listOne tsrc rail r) r (Expr.anchorOf p₁.1.1 listOne tsrc
      (Expr.ownerCut p₁.1.1 listOne tsrc rail r) lab r e) ∧ Expr.CutLinked p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1
      listOne tsrc rail r) r (Expr.anchorOf p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1 listOne tsrc rail r) lab r e) e
      ∧ (Expr.anchorOf p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1 listOne tsrc rail r) lab r e).1 ∈ Expr.positions
      p₁.1.1 r ∧ ((Expr.anchorOf p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1 listOne tsrc rail r) lab r e ∈ Expr.tgtEnds
      p₁.1.1 r ∧ Expr.endOut lab (Expr.anchorOf p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1 listOne tsrc rail r) lab r
      e) = false) ∨ Expr.FreeEnd p₁.1.1 listOne tsrc lab r (Expr.anchorOf p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1
      listOne tsrc rail r) lab r e) ∨ ∃ x ∈ Expr.circleCutsOf p₁.1.1 listOne tsrc rail r, Expr.anchorOf p₁.1.1 listOne
      tsrc (Expr.ownerCut p₁.1.1 listOne tsrc rail r) lab r e = (x, false)))
    (hfree : inst% ∀ {p₁ : MacroState}, TerminalState (routeTable X (routeTyping X)) p₁ → p₁.RouteTyped (routeTable X
      (routeTyping X)) (routeTyping X) → ∀ {v : MacroVertex}, v ∈ (respellState p₁).1.2.2 → ∀ {r : Recipe}, v.1 = .inr
      r → ∀ {ws : WordProgram} {ra : ℕ → ℕ} {cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)} {segs : ℕ → List (ℕ × Bool × Bool ×
      ℕ)} {cw cv : ℕ → List AccTerm} {P : DecoProgram} {Xc : CompressedExpansion ((routeDatumAt X (routeTyping
      X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)).signature} {letterCup : ∀ a :
      Letter, OExpr ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd
      (routeLetters X).K.K)).signature [] [Xc.letterOf a, Xc.letterOf (dualLetter a)]} {carries : Fin ((routeDatumAt X
      (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)).signature.coupons →
      Bool} {tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc} {tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc ×
      PosSrc)} {tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel ((routeDatumAt X (routeTyping
      X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)) AccTerm)} {TableOK : ℕ → ℕ → ℕ →
      List AccTerm → List AccTerm → Option (DecoSel ((routeDatumAt X (routeTyping X)).datum (rangeSection
      (routeLetters X).K) (starRingEnd (routeLetters X).K.K)) AccTerm) → Prop} {chartL : ℕ → Bool} {lab : ℕ → List
      LabelSeg}, OwnerStartFacts (routeTableSide X).NT ws ra cutsAt segs cw cv P Xc letterCup carries tabOrig tabSteps
      tabV (routeRail X) TableOK (respellState p₁).1.1 (routeTableSide X).NT.listOne (routeTable X (routeTyping
      X)).transportLabel (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
      chartL lab r → r.OccEmpty (respellState p₁).1.1 (routeTableSide X).NT.listOne → ∀ {s : (ℕ × ℕ) × Bool},
      Expr.FreeEnd (respellState p₁).1.1 (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping
      X)).transportLabel (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) lab
      r s → routeRail X (Expr.letterOf (respellState p₁).1.1 s.1) = false → Expr.AnchorEnd (respellState p₁).1.1
      (routeTableSide X).NT.listOne (routeTable X (routeTyping X)).transportLabel r s)
    (hd' : inst% ∀ a, 𝐥𝐨𝐓 (dualLetter a) = (𝐂.datum 𝐟 𝐜).dual (𝐥𝐨𝐓 a))
    (hcup : inst% ∀ ρ a, I.coupon ρ (datumCup (𝐂₀.datum 𝐟 𝐜) (𝐂₀.lo a)) = datumCup (𝐂.datum 𝐟 𝐜) (𝐥𝐨𝐓 (𝐭𝐥 a ρ)))
    (couponLettersT : inst% ∀ k g (su : SelWord (𝐂.datum 𝐟 𝐜)), su.letters = (𝐂.datum 𝐟 𝐜).signature.input k →
      (couponOut k
      g su).letters = (𝐂.datum 𝐟 𝐜).signature.output k)
    (hcoT : inst% ∀ ρ k g (tu : TSel (routeReaders X)), TSel.letters tu = (𝐂₀.datum 𝐟 𝐜).signature.input k → couponOut
      (I.coupon ρ k) g ((TT).selWord (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X))
      tu (leftLift (TT).σ ((𝐂₀.datum 𝐟 𝐜).signature.input k) ρ)) = (TT).selWord (routeReaders X)
      (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (couponOutL ρ k g tu) (leftLift (TT).σ
      ((𝐂₀.datum 𝐟 𝐜).signature.output k) ρ))
    (hcoL : inst% ∀ ρ k g (tu : TSel (routeReaders X)), TSel.letters tu = (𝐂₀.datum 𝐟 𝐜).signature.input k →
      TSel.letters
      (couponOutL ρ k g tu) = (𝐂₀.datum 𝐟 𝐜).signature.output k)
    (hA1 : inst% (routeTwist X (routeTyping X)) 1 = 1)
    (hact : inst% ∀ g, 𝔞 1 g = g)
    (htabU : inst% ∀ l u v e, (routeTableSide X).table l u v = some e → Expr.Untwisted (TT).σ e)
    (forcedT : inst% ∀ l, l ≠ trLabel → ∀ (u v : Word) (e : OExpr (𝐂₀.datum 𝐟 𝐜).signature (u.map 𝐂₀.lo) (v.map 𝐂₀.lo)),
      (routeTableSide X).table l u v = some e → ∀ (ρ : Equiv.Perm (ClassVariant D DL DR C)) (hU : Expr.Untwisted
      (TT).σ e), ForcedR (𝐂.datum 𝐟 𝐜) (routeTD_laws X (routeTyping X)) (LiftedLetters.typedImage I ρ e hU))
    (lo : inst% ℕ → Letter → Fin (𝐂.datum 𝐟 𝐜).letters)
    (tp : inst% Letter → ℕ → Fin (𝐂.datum 𝐟 𝐜).signature.coupons)
    (tin : inst% ∀ x N, (𝐂.datum 𝐟 𝐜).signature.input (tp x N) = [lo N x, cl N])
    (tout : inst% ∀ x N, (𝐂.datum 𝐟 𝐜).signature.output (tp x N) = [cl (tr x N), lo N x])
    (capG : inst% ∀ (N : ℕ) (y : Letter), OExpr (𝐂.datum 𝐟 𝐜).signature [lo N y, lo (tr y N) (dualLetter y)] [])
    (Q : inst% Letter → Prop)
    (natural : inst% ∀ x, Q x → ∀ N, (𝐂.datum 𝐟 𝐜).NaturalCoupon (routeTD_laws X (routeTyping X)) (tp x N))
    (keeps : inst% TransportKeepsS couponOut lo cl tp)
    (htrans : inst% ∀ ξ, ∀ (a b : ℕ × Bool) (e : OExpr (𝐂₀.datum 𝐟 𝐜).signature ((portWordAt (eraseDecorated (𝐏𝐟 ξ))
      a).map
      𝐂₀.lo) ((portWordAt (eraseDecorated (𝐏𝐟 ξ)) b).map 𝐂₀.lo)), (routeTableSide X).table trLabel (portWordAt
      (eraseDecorated (𝐏𝐟 ξ)) a) (portWordAt (eraseDecorated (𝐏𝐟 ξ)) b) = some e → ∀ (ρ : Equiv.Perm (ClassVariant D
      DL DR C)) (hU : Expr.Untwisted (TT).σ e) (i : ℕ) (fb : Bool), pw (eraseDecorated PTX) i (!fb) = typedWordAt TT
      𝐂₀.lo 𝐭𝐥 (portWordAt (eraseDecorated (𝐏𝐟 ξ)) a) (leftLift (TT).σ ((portWordAt (eraseDecorated (𝐏𝐟 ξ)) a).map
      𝐂₀.lo) ρ) → TransportNodeT 𝐥𝐨𝐓 hd' PTX lo cl tr tp tin tout capG Q i (!fb) ⟨_, _, LiftedLetters.typedImage I ρ e
      hU⟩)
    (hroot : inst% ∀ ξ, ∀ Y, (RDX Y) → ∃ (e₀ : OExpr (𝐂₀.datum 𝐟 𝐜).signature [] []) (ps : List ℕ), CExpr.expandVars XE
      (eraseDecorated (𝐏𝐟 ξ)) (𝐜𝐟 ξ) = some (⟨[], [], e₀⟩, ps) ∧ ∃ ℓ : Expr.Labels (𝐂.datum 𝐟 𝐜).Perms (routeReaders
      X) e₀, (𝐂.datum 𝐟 𝐜).LiftConsistentNode (routeTD_laws X (routeTyping X)) (TT).dim (TT).σ ((TT).passage
      (routeTD_laws X (routeTyping X))) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) 𝔞 (routeReaders X) 1 e₀ ℓ ∧
      Agrees (textLabelCode (routeTDatum X)) hrL e₀ ℓ ps Y ∧ Agrees (textLabelCode (routeTDatum X)) hrL e₀ ℓ
      (wordCoords (eraseDecorated (𝐏𝐟 ξ)) XE (𝐰𝐩𝐟 ξ) (𝐜𝐟 ξ)) (oracleTurns hrd (decoAlg PTX (DTX Y)) (ORX Y) (𝐜𝐟 ξ) 0))
    (hO : inst% ∀ ξ, ∀ Y, (RDX Y) → RouteOracleTyped (R₀ := 𝐂₀.datum 𝐟 𝐜) TT PTX (DTX Y) 𝐂₀.lo (𝐂₀.lo_dual_datum (f
      := 𝐟)
      (conj := 𝐜)) (routeRail X) (routeTableSide X).table (eraseDecorated (𝐏𝐟 ξ)) trLabel 𝐥𝐨𝐓 𝐭𝐥 (ORX Y) ((𝐈𝐫 ξ) Y) 1
      (𝐜𝐟 ξ) 0)
    (hQs : inst% ∀ ξ, ∀ Y, (RDX Y) → RouteStripFits Dᵢ (eraseDecorated (𝐏𝐟 ξ)) trLabel PTX (DTX Y) (ORX Y)
      (𝐂₀.lo_dual_datum
      (f := 𝐟) (conj := 𝐜)) (𝐜𝐟 ξ))
    (hcore : inst% ∀ ξ, CExpr.CoreTablesIn coreL (isIslandC closeL) (𝐜𝐟 ξ))
    (hsc : inst% ∀ l, Dᵢ.stripL l = true → coreL l = true)
    (hnat : inst% ∀ ξ, ∀ g : CExpr (𝐂₀.datum 𝐟 𝐜).signature, IsLeafC g → (∀ k, g ≠ .occ k) → ∀ {E : Σ u v, OExpr
      (𝐂₀.datum 𝐟
      𝐜).signature u v} {ps' : List ℕ}, CExpr.expandVars XE (eraseDecorated (𝐏𝐟 ξ)) g = some (E, ps') → CouponsAll
      (NaturalAll TT (routeTwist X (routeTyping X)) (routeTD_laws X (routeTyping X)) (routeMat 𝐂₀ 𝐟 𝐜)) E.2.2)
    (hunt : inst% ∀ ξ, ∀ g : CExpr (𝐂₀.datum 𝐟 𝐜).signature, IsLeafC g → (∀ k, g ≠ .occ k) → ∀ {E : Σ u v, OExpr
      (𝐂₀.datum 𝐟
      𝐜).signature u v} {ps' : List ℕ}, CExpr.expandVars XE (eraseDecorated (𝐏𝐟 ξ)) g = some (E, ps') → Expr.Untwisted
      (TT).σ E.2.2)
    (hleaf : inst% ∀ ξ, ∀ g : CExpr (𝐂₀.datum 𝐟 𝐜).signature, RouteWalkNode carries (isIslandC closeL) (𝐜𝐟 ξ) g →
      IsEvalLeaf
      carries (isIslandC closeL) g → ∀ {E : Σ u v, OExpr (𝐂₀.datum 𝐟 𝐜).signature u v} {qs : List ℕ}, CExpr.expandVars
      XE (eraseDecorated (𝐏𝐟 ξ)) g = some (E, qs) → (TT).KeepsSelL (routeReaders X) (routeTD_readerCount_lifted X
      (routeTyping X) _ _ (routePerm X)) couponOutL (routeTD_laws X (routeTyping X)) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X
      (routeTyping X)) 𝔞 E.2.2 ∧ (∀ a ∈ E.1, ∀ l, M.isLine ((TT).lo l a)) ∧ ∀ a ∈ E.2.1, ∀ l, M.isLine ((TT).lo l a))
    (harity : inst% ∀ x, textBlockArity 𝐂 (routePerm X) 𝐂₀ (routeTD_laws X (routeTyping X)) (routeCodeLegs X) 𝐗
      (EvenDatumCore.routeWordsC (routeCutsOf X)) 𝐞 (st x) = ∑ j, LiftedLetters.textWidth (routeLiftedU 𝐂 𝐟 𝐜
      (routePerm X) 𝐂₀) (routeTD_laws X (routeTyping X)) (le_refl _) (𝕎 x).e₀ (CExpr.selectOf 𝐗 (𝕎 x).ws (𝕎 x).hE) j)
    (WL : inst% WordLines M)
    (hsize : inst% ∀ b, 0 < M.size b)
    (lawsE : inst% (𝐂.datum 𝐟 𝐜).Laws)
    (ME : inst% MoritaLines (𝐂.datum 𝐟 𝐜) lawsE)
    (hsizeE : inst% ∀ b, 0 < ME.size b)
    (Λ : inst% Type)
    (instΛ : inst% CommGroup Λ)
    (val : inst% Λ →* (routeLetters X).K.Kˣ)
    (Tb : inst% EvenTables ME hsizeE Λ val)
    (LB : inst% LedgerOps Λ)
    (Gl : inst% List ℕ)
    (dE : inst% ℕ)
    (act_e : inst% Equiv.Perm (ClassVariant D DL DR C) → (𝐂.datum 𝐟 𝐜).Perms → (𝐂.datum 𝐟 𝐜).Perms)
    (envInP : inst% Program ((Input D) × List (Fin dE)) (((CExpr (𝐂₀.datum 𝐟 𝐜).signature × DecoProgram) × List (Fin
      dE)) ×
      EvenProg.TDBase Tb Gl) (prodBitEncoding (InputBits D) (listBitEncoding (finBitEncoding dE)))
      (EvenProg.envLInBits Tb LB Gl (R₀ := 𝐂₀.datum 𝐟 𝐜) (d := dE)))
    (letterP : inst% Program (ℕ × Bool) ℕ PB NB)
    (letter_run : inst% ∀ x, letterP.run x = (𝐗.letterOf x).val)
    (codeE : inst% (𝐂.datum 𝐟 𝐜).Perms ↪ Fin dE)
    (d₀ : inst% ℕ)
    (code₀ : inst% (𝐂₀.datum 𝐟 𝐜).Perms ↪ Fin d₀)
    (henv : inst% RouteEnvWalks 𝕎 envInP)
    (h₀ : inst% ∀ x, (𝕎 x).off₀ = 0)
    (islandTokProgram : inst% Program (List CToken) Bool (listBitEncoding ctokenBits) BB)
    (hisl : inst% ∀ t : CExpr (𝐂₀.datum 𝐟 𝐜).signature, islandTokProgram.run t.tokens = (isIslandC closeL) t)
    (topP : inst% Program ((Input D) × List (Fin (routeTDatum X).slotWidth)) (𝐂.datum 𝐟 𝐜).Perms (prodBitEncoding
      (InputBits
      D) (listBitEncoding (finBitEncoding (routeTDatum X).slotWidth))) permsBits)
    (htop : inst% ∀ x (a : Fin (𝔞𝔯 x) → Fin (routeTDatum X).slotWidth), topP.run (x, List.ofFn a) = 𝕥 x a)
    (frameP : inst% Program (Input D) (RecordFrameCode (routeTDatum X).slotWidth) (InputBits D) (recordFrameCodeBits
      (routeTDatum X).slotWidth))
    (domFor : inst% ∀ x, RecordFrameFor (𝔻 x) (frameP.run x))
    (couponLetters : inst% ∀ ρ k g (tu : TSel (routeReaders X)), tu.letters = ((𝐂₀).datum 𝐟 𝐜).signature.input k →
      (couponOutL ρ k g tu).letters = ((𝐂₀).datum 𝐟 𝐜).signature.output k)
    (couponOutLM : inst% Equiv.Perm (ClassVariant D DL DR C) → Fin (routeSignatureM 𝐂₀ 𝐟 𝐜).coupons → (routeTDatum
      X).Perms
      → TSel (routeReaders X) → TSel (routeReaders X))
    (hco : inst% ∀ ρ k g tu, couponOutLM ρ (((𝐂₀).datum 𝐟 𝐜).embedIdx k) g tu = couponOutL ρ k g tu)
    (φK : inst% (routeLetters X).K.K →+* (routeLetters X).K.K)
    (hφ : inst% ∀ x, (routeLetters X).K.complexEmbedding (φK x) = (routeLetters X).K.complexEmbedding x)
    (hexp : inst% ∀ x, CExpr.expandVars 𝐗 (EvenDatumCore.routeWordsC (routeCutsOf X) (st x)) (𝐞 (st x)) =
      CExpr.expandVars 𝐗
      (𝕎 x).ws (𝕎 x).c)
    (nP : inst% ℕ)
    (stP : inst% Program (Input D) MacroState (InputBits D) macroStateBits)
    (cutsP : inst% Program (Input D) (List (ℕ × ℕ)) (InputBits D) (listBitEncoding (prodBitEncoding NB NB)))
    {b : ℕ}
    (NTP : inst% CompileProg.NodeTablePrograms (routeTableSide X).NT b)
    (SP : inst% Input D → SharedPositions (𝐂₀.datum 𝐟 𝐜))
    (mk : inst% Input D → StartMarks)
    (letterCup : inst% ∀ a : Letter, OExpr (𝐂₀.datum 𝐟 𝐜).signature [] [(𝐗).letterOf a, (𝐗).letterOf (dualLetter a)])
    (PP : inst% Program (Input D) DecoProgram (InputBits D) decoProgramBits)
    (MKP : inst% Program (Input D) (List ((ℕ × ℕ) × ℕ)) (InputBits D)
      (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)))
    (WP : inst% Program (Input D) (List GroupWordNode) (InputBits D) (listBitEncoding EvenProg.gwBits))
    (hpos₀ : inst% ∀ a, 0 < (𝐂₀.datum 𝐟 𝐜).readerCount a)
    (hMK : inst% ∀ x, MKP.run x = (mk x).1)
    (hWP : inst% ∀ x, WP.run x = (SP x).words)
    (KDP : inst% Program (Input D) (List (Fin ((routeTDatum X).letters + 1))) (InputBits D)
      (kindListBits (routeTDatum X).letters))
    (hstP : inst% ∀ x, stP.run x = st x)
    (hcutsP : inst% ∀ x, cutsP.run x = routeCutsOf X (st x))
    (hb : inst% 1 ≤ b)
    {ΛL : Type}
    [CommGroup ΛL]
    {valL : ΛL →* (routeLetters X).K.Kˣ}
    {lawsTL : (𝐂.datum 𝐟 𝐜).Laws}
    {MTL : MoritaLines (𝐂.datum 𝐟 𝐜) lawsTL}
    {hsizeTL : ∀ b, 0 < MTL.size b}
    (TbL : inst% EvenTables MTL hsizeTL ΛL valL)
    (LBL : inst% LedgerOps ΛL)
    (GlL : inst% List ℕ)
    (islandTokPL : inst% Program (List CToken) Bool (listBitEncoding ctokenBits) BB)
    (envInPL : inst% Program (Input D × List (Fin (textLabelCount (routeTDatum X))))
      (((CExpr (𝐂₀.datum 𝐟 𝐜).signature × DecoProgram) × List (Fin (textLabelCount (routeTDatum X)))) ×
        EvenProg.TDBase TbL GlL)
      (prodBitEncoding (InputBits D) (listBitEncoding (finBitEncoding (textLabelCount (routeTDatum X)))))
      (EvenProg.envLInBits TbL LBL GlL (R₀ := 𝐂₀.datum 𝐟 𝐜) (d := textLabelCount (routeTDatum X))))
    (letterPL : inst% Program (ℕ × Bool) ℕ PB NB)
    (letter_runL : inst% ∀ x, letterPL.run x = (𝐗.letterOf x).val)
    {d₀L : ℕ}
    (code₀L : inst% (𝐂₀.datum 𝐟 𝐜).Perms ↪ Fin d₀L)
    (eSl : inst% BitEncoding (Σ a : Fin (𝐂₀.datum 𝐟 𝐜).letters, Fin (routeReaders X a)))
    (hact1 : inst% ∀ t, 𝔞 t 1 = 1)
    (hcodes : inst% ∀ x a, (𝔻 x) a → (routeWordCodesProgram X KDP).run (x, List.ofFn a) = List.ofFn ((𝕎 x).cz ((𝕔 x) a)))
    (bL : inst% ∀ ξ, (𝐓𝐔 ξ) → EvenProg.TDBase TbL GlL)
    (henvL : inst% ∀ ξ z, envInPL.run (ξ, List.ofFn ((𝕎 ξ).cz z)) =
      ((((𝕎 ξ).c, 𝐏𝐟 ξ), List.ofFn ((𝕎 ξ).cz z)), bL ξ z))
    (yB : inst% ∀ ξ, (𝐓𝐔 ξ) → List (Fin (textLabelCount (routeTDatum X))))
    (cB : inst% ∀ ξ, (𝐓𝐔 ξ) → CExpr (𝐂.datum 𝐟 𝐜).signature)
    (PBL : inst% ∀ ξ, (𝐓𝐔 ξ) → DecoProgram)
    (KB : inst% ∀ ξ, (𝐓𝐔 ξ) → ℕ)
    (lensL : inst% ∀ ξ, (𝐓𝐔 ξ) → List ℕ)
    (valsL : inst% ∀ ξ, (𝐓𝐔 ξ) → List (𝐂.datum 𝐟 𝐜).Perms)
    (hEB : inst% ∀ ξ z, (𝕎 ξ).D z → EvenProg.EnvBase TbL GlL (textLabelCode (routeTDatum X)) (yB ξ z) (cB ξ z) (𝐏𝐓𝐋 ξ)
      (tdReading (𝐃₀𝐟 ξ (𝐘𝐋 ξ z)) 𝐥𝐨𝐓 𝐮𝐧 𝐡𝐜𝐔 (𝐕𝐋 ξ (𝐘𝐋 ξ z)) (𝐏𝐟 ξ) 𝔞 (𝐊𝐋 ξ)) (lensL ξ z) (valsL ξ z) (KB ξ z)
      (EvenProg.tdEnv TbL GlL (textLabelCode (routeTDatum X)) (PBL ξ z) (cB ξ z) (yB ξ z) (bL ξ z)))
    (leafRP leafOP : inst% Program (WEnvL TbL GlL (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))
        (textLabelCount (routeTDatum X)) ×
      WFrame (LiftSt (Equiv.Perm (ClassVariant D DL DR C)) (𝐂.datum 𝐟 𝐜).Perms)
        (List (Tok (𝐂.datum 𝐟 𝐜) × (Equiv.Perm (ClassVariant D DL DR C) × Equiv.Perm (ClassVariant D DL DR C)))))
      (WRes (Fin MTL.blocks → TbL.Entry)
        (List (Tok (𝐂.datum 𝐟 𝐜) × (Equiv.Perm (ClassVariant D DL DR C) × Equiv.Perm (ClassVariant D DL DR C)))))
      (prodBitEncoding (wenvLBits TbL LBL GlL (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))
          (textLabelCount (routeTDatum X)))
        (wgFrBits (liftStBits (𝐂.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C)))
          (aToksBits (𝐂.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C)))))
      (wgRsBits (aToksBits (𝐂.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))) TbL LBL))
    (islandColP : inst% Program (WEnvL TbL GlL (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))
        (textLabelCount (routeTDatum X)) ×
      (WFrame (LiftSt (Equiv.Perm (ClassVariant D DL DR C)) (𝐂.datum 𝐟 𝐜).Perms)
        (List (Tok (𝐂.datum 𝐟 𝐜) × (Equiv.Perm (ClassVariant D DL DR C) × Equiv.Perm (ClassVariant D DL DR C)))) ×
      List (Tok (𝐂.datum 𝐟 𝐜) × (Equiv.Perm (ClassVariant D DL DR C) × Equiv.Perm (ClassVariant D DL DR C)))))
      (Fin MTL.blocks → TbL.Entry)
      (prodBitEncoding (wenvLBits TbL LBL GlL (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))
          (textLabelCount (routeTDatum X)))
        (prodBitEncoding (wgFrBits (liftStBits (𝐂.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C)))
          (aToksBits (𝐂.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))))
          (aToksBits (𝐂.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))))) (colBits TbL LBL))
    (CwL ewL By KdL : inst% ℕ)
    (Wt : inst% ∀ ξ z, (𝕎 ξ).D z → (𝐖𝐋𝐊) (fun _ : Unit => 𝐀𝐋 ξ (𝐘𝐋 ξ z)) (fun _ σ => σ.1) CwL ewL (List.ofFn ((𝕎
      ξ).cz z))
      (𝕎 ξ).c (𝐏𝐟 ξ) () (fun _ : Unit => (𝕎 ξ).HoutL z) (isIslandC closeL) (𝐄𝐋 ξ (List.ofFn ((𝕎 ξ).cz z)) (bL ξ z)))
    (TSg : inst% LabelSegment (InputBits D) (routeTDatum X).slotWidth (routeFoldR X nP) 𝔞𝔯) : Prop :=
  TSg.Congruent op fun x => 𝔻 x

/-- The type of the rest of the remaining inputs of the support witness at the labels `Kd`, the segment `TSg` and
the directions `dirP`. -/
def RouteWitnessOpenRestAt (st p : Input D → MacroState)
    (hpos : inst% ∀ a, 0 < (routeRd X).readerCount a)
    (TP : inst% Input D → TablePieces LO TS)
    (ss : inst% Input D → List CEnd)
    (rd : inst% Input D → ℕ → ℕ → List (ℕ × ℕ))
    (S : inst% Input D → KeySLP)
    (hq₀ : inst% 0 < (routeTDatum X).slotWidth)
    (hrd : inst% ∀ a, (routeTDatum X).readerCount a ≤ textLabelCount (routeTDatum X))
    (hrL : inst% ∀ a, routeReaders X a ≤ textLabelCount (routeTDatum X))
    (M : inst% MoritaLines (routeTDatum X) (routeTD_laws X (routeTyping X)))
    (hML : inst% M.isLine = EvenDatumCore.nameIsLine (typedNameCarriers (fun n => tablePerm D DL DR C X.fixed
      X.finite (n,
      false)) (routeNameSort X) (routeLabelledName X (routeTyping X))))
    (hcol : inst% ∀ x, M.isLine x → ∀ i c, ∃ b, 0 < M.mult x i b c)
    (hrow : inst% ∀ x, M.isLine x → ∀ i b, ∃ c, 0 < M.mult x i b c)
    (op : inst% Fin (routeTDatum X).slotWidth → Fin (routeTDatum X).slotWidth → Fin (routeTDatum X).slotWidth → Fin
      (routeTDatum X).slotWidth)
    (hop : inst% TwistOperation ((routeTDatum X).sortFrame (le_refl _) Finset.univ) op)
    (couponOutL : inst% Equiv.Perm (ClassVariant D DL DR C) → Fin ((𝐂₀).datum 𝐟 𝐜).signature.coupons → (routeTDatum
      X).Perms
      → TSel (routeReaders X) → TSel (routeReaders X))
    (carries : inst% Fin ((𝐂₀).datum 𝐟 𝐜).signature.coupons → Bool)
    (closeL : inst% ℕ → Bool)
    (leafFlag : inst% ℕ → Bool)
    (I : inst% (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).CouponImage (routeMat 𝐂₀ 𝐟 𝐜))
    (couponOut : inst% Fin (𝐂.datum 𝐟 𝐜).signature.coupons → (𝐂.datum 𝐟 𝐜).Perms → SelWord (𝐂.datum 𝐟 𝐜) → SelWord
      (𝐂.datum
      𝐟 𝐜))
    (cl : inst% ℕ → Fin (𝐂.datum 𝐟 𝐜).letters)
    (tr : inst% Letter → ℕ → ℕ)
    (trLabel : inst% ℕ)
    (Bm : inst% Equiv.Perm (ClassVariant D DL DR C) → Matrix (𝐂.datum 𝐟 𝐜).Reg (𝐂.datum 𝐟 𝐜).Reg (routeLetters X).K.K)
    (Tr : inst% ReplayTable (routeLetters X).K.K)
    (NT : inst% NodeTables (𝐂₀.datum 𝐟 𝐜).signature)
    (states : inst% Set MacroState)
    (Dᵢ : inst% RouteIslandC 𝐂₀ 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) Bm M (routeRail X) (routeTableSide
      X).table Tr NT states)
    (coreL : inst% ℕ → Bool)
    (e₀f : inst% (Input D) → OExpr (𝐂₀.datum 𝐟 𝐜).signature [] [])
    (psf : inst% (Input D) → List ℕ)
    (hEf : inst% ∀ ξ, CExpr.expandVars 𝐗 (eraseDecorated (𝐏𝐟 ξ)) (𝐜𝐟 ξ) = some (⟨[], [], e₀f ξ⟩, psf ξ))
    (laws₀ : inst% ((𝐂₀).datum 𝐟 𝐜).Laws)
    (hcount : inst% ∀ x, 0 < (routeTDatum X).readerCount x)
    (hfam : inst% ∀ m (F : (Fin m → Fin (routeTDatum X).slotWidth) → (routeLetters X).K.K), F ∈ (twPlanarFamily
      (routeCodeLegs X) (routeTwist X (routeTyping X)) 𝔞).functions m → PreservesRelation op (fun a => F a ≠ 0))
    (hmal : inst% IsMalTsev op)
    (hcoK : inst% couponOutL = couponOutLOf (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (routeReaders X)
      (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) 𝐮𝐧 𝐡𝐮𝐧 (routeCouponImage (routeTypedCouponsOf X
      (routeTyping X)) 𝔪 𝔣₀ 𝔣₁ (RingHom.id _) (fun _ => rfl)) (kindCouponOut (routeTDatum X) hcount))
    (hst : inst% ∀ ξ, RouteFamStates X (p ξ) (S ξ) (ss ξ) (rd ξ))
    (hc : inst% ∀ ξ, (routeDecoExpr X (p ξ)).PortsMoved (routeDecoWords X (p ξ)) (eraseDecorated ((𝐏𝐟 ξ))) fun q =>
      (KeyRuns.phiOf PHI[p ξ, S ξ] q.1, q.2))
    (htm : inst% ∀ ξ, TypedMergedL (routeSlotTwistR X) (pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul (CR
      ξ).build.words (liftLeaf (routeTL X) (textLabelCode (routeTDatum X)) (EvenProg.outPC (routeTL X) (routeEx X)
      (eraseDecorated ((𝐏𝐟 ξ)))) ((𝐜𝐟 ξ)) 𝐲₀)) (routeEx X).letterOf (𝐬𝐭𝐚 ξ) ((𝐏𝐟 ξ)) (routeRail X) (compactTurns (CR
      ξ).build (PCW[p ξ, S ξ]).length) (fun o => ((moveOrigins PHI[p ξ, S ξ] (routeOriginTable X (p ξ) hpos)).lookup
      o).getD []) (slotLiftsC (routeTL X) (routeEx X) (eraseDecorated ((𝐏𝐟 ξ))) (turnCoords (routeEx X)
      (routeLetterCup X) (eraseDecorated ((𝐏𝐟 ξ)))) (EvenProg.outPC (routeTL X) (routeEx X) (eraseDecorated ((𝐏𝐟 ξ))))
      1 ((𝐜𝐟 ξ))) ((𝐜𝐟 ξ)))
    (hsplit : inst% ∀ ξ, WordNodesFit (routeTL X) (routeEx X) (eraseDecorated ((𝐏𝐟 ξ))) (fun _ J off => ((wordKinds
      (routeStripL X) (routeTable X (routeTyping X)).transportLabel J).getD 0 0 ≠ 0 → PathTerm ((((routeFamMerged X p
      hpos TP ss rd S ξ)).1.lookup off).getD (.lit []))) ∧ ((wordKinds (routeStripL X) (routeTable X (routeTyping
      X)).transportLabel J).getD 0 0 = 1 ∨ (wordKinds (routeStripL X) (routeTable X (routeTyping X)).transportLabel
      J).getD 0 0 = 2 → 2 * ((((((routeFamMerged X p hpos TP ss rd S ξ)).1.lookup off).getD (.lit [])).refs.take
      (midRefs ((𝐏𝐟 ξ)).len ((((routeFamMerged X p hpos TP ss rd S ξ)).1.lookup off).getD (.lit [])))).map fun r =>
      ((𝐏𝐟 ξ)).len r.1).sum = (((((routeFamMerged X p hpos TP ss rd S ξ)).1.lookup off).getD (.lit [])).refs.map fun r
      => ((𝐏𝐟 ξ)).len r.1).sum)) 1 ((𝐜𝐟 ξ)) 0)
    (hlifts : inst% ∀ ξ, WordNodesFit (routeTL X) (routeEx X) (eraseDecorated ((𝐏𝐟 ξ))) (fun ρ J off => ∀ q, J = .cup
      q ∨ J
      = .cap q → (nodeSlotLifts (routeTL X) (routeEx X) (eraseDecorated ((𝐏𝐟 ξ))) (turnCoords (routeEx X)
      (routeLetterCup X) (eraseDecorated ((𝐏𝐟 ξ)))) ρ J).take (decoSelLetters (routeEx X).letterOf ((𝐏𝐟 ξ)) (normAt
      ((𝐏𝐟 ξ)).len ((wordKinds (routeStripL X) (routeTable X (routeTyping X)).transportLabel ((𝐜𝐟 ξ))).getD off 0)
      ((((routeFamMerged X p hpos TP ss rd S ξ)).1.lookup off).getD (.lit [])))).length = runLifts (leftLift (routeTL
      X).σ (outLettersC (routeEx X) (eraseDecorated ((𝐏𝐟 ξ))) J) ρ) ((decoSelLetters (routeEx X).letterOf ((𝐏𝐟 ξ))
      (normAt ((𝐏𝐟 ξ)).len ((wordKinds (routeStripL X) (routeTable X (routeTyping X)).transportLabel ((𝐜𝐟 ξ))).getD
      off 0) ((((routeFamMerged X p hpos TP ss rd S ξ)).1.lookup off).getD (.lit [])))).map (routeTL X).σ)) 1 ((𝐜𝐟 ξ))
      0)
    (Xf : inst% Input D → (routeTable X (routeTyping X)).FoldedExtraction)
    (hshapes : inst% ∀ ξ, RouteOwnerShapes (routeTable X (routeTyping X)) (Xf ξ) (routeTableSide X).NT.listOne
      (routeTableSide X).NT.decoder (letterSrcAt (routeTable X (routeTyping X)).transportLabel (routeCoreOf
      (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (routeRail X) (routeTable X
      (routeTyping X)).transportLabel (p ξ))
    (hcapR : inst% ∀ ξ, ∀ v ∈ (respellState (p ξ)).1.2.2, ∀ r, v.1 = .inr r → RecipeCapsRead ((routeDeco X (p ξ)).words
      (respellState (p ξ))) ((routeDeco X (p ξ)).raOf (respellState (p ξ))) (routeRail X) (routeEx X) (routeLetterCup
      X) r)
    (hTin : inst% ∀ ξ, ∀ v ∈ (respellState (p ξ)).1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r, (routeTableSide
      X).NT.listOne c.1 = true → ∀ j s, ((routeDeco X (p ξ)).segsAt (respellState (p ξ)) ((routeDeco X (p ξ)).raOf
      (respellState (p ξ)) c.2.1))[j]? = some s → segInFresh (routeTableSide X).NT ((routeDeco X (p ξ)).segsAt
      (respellState (p ξ))) c.1 ((routeDeco X (p ξ)).raOf (respellState (p ξ)) c.2.1) ((routeDeco X (p ξ)).raOf
      (respellState (p ξ)) c.2.2) j = true → s.2.2.1 = false → ∀ leaf fr : ℕ → (routeRd X).Perms, ((routeDeco X (p
      ξ)).memOf (respellState (p ξ)) v s).eval leaf fr = 1)
    (hanc : inst% ∀ {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {p₁ : MacroState}
      {lab : ℕ
      → List LabelSeg} {r : Recipe}, r.addresses.Nodup → r.TablesOnce p₁.1.1 listOne tsrc → r.Typed p₁.1.1 →
      r.LabelTyped lab p₁.1.1 listOne tsrc → Expr.TablesContinue p₁.1.1 listOne tsrc r → (∀ a, rail (dualLetter a) =
      rail a) → ∀ {e : (ℕ × ℕ) × Bool}, e.1 ∈ Expr.positions p₁.1.1 r → rail (Expr.letterOf p₁.1.1 e.1) = false →
      Expr.CutFree p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1 listOne tsrc rail r) r (Expr.anchorOf p₁.1.1 listOne tsrc
      (Expr.ownerCut p₁.1.1 listOne tsrc rail r) lab r e) ∧ Expr.CutLinked p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1
      listOne tsrc rail r) r (Expr.anchorOf p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1 listOne tsrc rail r) lab r e) e
      ∧ (Expr.anchorOf p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1 listOne tsrc rail r) lab r e).1 ∈ Expr.positions
      p₁.1.1 r ∧ ((Expr.anchorOf p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1 listOne tsrc rail r) lab r e ∈ Expr.tgtEnds
      p₁.1.1 r ∧ Expr.endOut lab (Expr.anchorOf p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1 listOne tsrc rail r) lab r
      e) = false) ∨ Expr.FreeEnd p₁.1.1 listOne tsrc lab r (Expr.anchorOf p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1
      listOne tsrc rail r) lab r e) ∨ ∃ x ∈ Expr.circleCutsOf p₁.1.1 listOne tsrc rail r, Expr.anchorOf p₁.1.1 listOne
      tsrc (Expr.ownerCut p₁.1.1 listOne tsrc rail r) lab r e = (x, false)))
    (hfree : inst% ∀ {p₁ : MacroState}, TerminalState (routeTable X (routeTyping X)) p₁ → p₁.RouteTyped (routeTable X
      (routeTyping X)) (routeTyping X) → ∀ {v : MacroVertex}, v ∈ (respellState p₁).1.2.2 → ∀ {r : Recipe}, v.1 = .inr
      r → ∀ {ws : WordProgram} {ra : ℕ → ℕ} {cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)} {segs : ℕ → List (ℕ × Bool × Bool ×
      ℕ)} {cw cv : ℕ → List AccTerm} {P : DecoProgram} {Xc : CompressedExpansion ((routeDatumAt X (routeTyping
      X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)).signature} {letterCup : ∀ a :
      Letter, OExpr ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd
      (routeLetters X).K.K)).signature [] [Xc.letterOf a, Xc.letterOf (dualLetter a)]} {carries : Fin ((routeDatumAt X
      (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)).signature.coupons →
      Bool} {tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc} {tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc ×
      PosSrc)} {tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel ((routeDatumAt X (routeTyping
      X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)) AccTerm)} {TableOK : ℕ → ℕ → ℕ →
      List AccTerm → List AccTerm → Option (DecoSel ((routeDatumAt X (routeTyping X)).datum (rangeSection
      (routeLetters X).K) (starRingEnd (routeLetters X).K.K)) AccTerm) → Prop} {chartL : ℕ → Bool} {lab : ℕ → List
      LabelSeg}, OwnerStartFacts (routeTableSide X).NT ws ra cutsAt segs cw cv P Xc letterCup carries tabOrig tabSteps
      tabV (routeRail X) TableOK (respellState p₁).1.1 (routeTableSide X).NT.listOne (routeTable X (routeTyping
      X)).transportLabel (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
      chartL lab r → r.OccEmpty (respellState p₁).1.1 (routeTableSide X).NT.listOne → ∀ {s : (ℕ × ℕ) × Bool},
      Expr.FreeEnd (respellState p₁).1.1 (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping
      X)).transportLabel (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) lab
      r s → routeRail X (Expr.letterOf (respellState p₁).1.1 s.1) = false → Expr.AnchorEnd (respellState p₁).1.1
      (routeTableSide X).NT.listOne (routeTable X (routeTyping X)).transportLabel r s)
    (hd' : inst% ∀ a, 𝐥𝐨𝐓 (dualLetter a) = (𝐂.datum 𝐟 𝐜).dual (𝐥𝐨𝐓 a))
    (hcup : inst% ∀ ρ a, I.coupon ρ (datumCup (𝐂₀.datum 𝐟 𝐜) (𝐂₀.lo a)) = datumCup (𝐂.datum 𝐟 𝐜) (𝐥𝐨𝐓 (𝐭𝐥 a ρ)))
    (couponLettersT : inst% ∀ k g (su : SelWord (𝐂.datum 𝐟 𝐜)), su.letters = (𝐂.datum 𝐟 𝐜).signature.input k →
      (couponOut k
      g su).letters = (𝐂.datum 𝐟 𝐜).signature.output k)
    (hcoT : inst% ∀ ρ k g (tu : TSel (routeReaders X)), TSel.letters tu = (𝐂₀.datum 𝐟 𝐜).signature.input k → couponOut
      (I.coupon ρ k) g ((TT).selWord (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X))
      tu (leftLift (TT).σ ((𝐂₀.datum 𝐟 𝐜).signature.input k) ρ)) = (TT).selWord (routeReaders X)
      (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (couponOutL ρ k g tu) (leftLift (TT).σ
      ((𝐂₀.datum 𝐟 𝐜).signature.output k) ρ))
    (hcoL : inst% ∀ ρ k g (tu : TSel (routeReaders X)), TSel.letters tu = (𝐂₀.datum 𝐟 𝐜).signature.input k →
      TSel.letters
      (couponOutL ρ k g tu) = (𝐂₀.datum 𝐟 𝐜).signature.output k)
    (hA1 : inst% (routeTwist X (routeTyping X)) 1 = 1)
    (hact : inst% ∀ g, 𝔞 1 g = g)
    (htabU : inst% ∀ l u v e, (routeTableSide X).table l u v = some e → Expr.Untwisted (TT).σ e)
    (forcedT : inst% ∀ l, l ≠ trLabel → ∀ (u v : Word) (e : OExpr (𝐂₀.datum 𝐟 𝐜).signature (u.map 𝐂₀.lo) (v.map 𝐂₀.lo)),
      (routeTableSide X).table l u v = some e → ∀ (ρ : Equiv.Perm (ClassVariant D DL DR C)) (hU : Expr.Untwisted
      (TT).σ e), ForcedR (𝐂.datum 𝐟 𝐜) (routeTD_laws X (routeTyping X)) (LiftedLetters.typedImage I ρ e hU))
    (lo : inst% ℕ → Letter → Fin (𝐂.datum 𝐟 𝐜).letters)
    (tp : inst% Letter → ℕ → Fin (𝐂.datum 𝐟 𝐜).signature.coupons)
    (tin : inst% ∀ x N, (𝐂.datum 𝐟 𝐜).signature.input (tp x N) = [lo N x, cl N])
    (tout : inst% ∀ x N, (𝐂.datum 𝐟 𝐜).signature.output (tp x N) = [cl (tr x N), lo N x])
    (capG : inst% ∀ (N : ℕ) (y : Letter), OExpr (𝐂.datum 𝐟 𝐜).signature [lo N y, lo (tr y N) (dualLetter y)] [])
    (Q : inst% Letter → Prop)
    (natural : inst% ∀ x, Q x → ∀ N, (𝐂.datum 𝐟 𝐜).NaturalCoupon (routeTD_laws X (routeTyping X)) (tp x N))
    (keeps : inst% TransportKeepsS couponOut lo cl tp)
    (htrans : inst% ∀ ξ, ∀ (a b : ℕ × Bool) (e : OExpr (𝐂₀.datum 𝐟 𝐜).signature ((portWordAt (eraseDecorated (𝐏𝐟 ξ))
      a).map
      𝐂₀.lo) ((portWordAt (eraseDecorated (𝐏𝐟 ξ)) b).map 𝐂₀.lo)), (routeTableSide X).table trLabel (portWordAt
      (eraseDecorated (𝐏𝐟 ξ)) a) (portWordAt (eraseDecorated (𝐏𝐟 ξ)) b) = some e → ∀ (ρ : Equiv.Perm (ClassVariant D
      DL DR C)) (hU : Expr.Untwisted (TT).σ e) (i : ℕ) (fb : Bool), pw (eraseDecorated PTX) i (!fb) = typedWordAt TT
      𝐂₀.lo 𝐭𝐥 (portWordAt (eraseDecorated (𝐏𝐟 ξ)) a) (leftLift (TT).σ ((portWordAt (eraseDecorated (𝐏𝐟 ξ)) a).map
      𝐂₀.lo) ρ) → TransportNodeT 𝐥𝐨𝐓 hd' PTX lo cl tr tp tin tout capG Q i (!fb) ⟨_, _, LiftedLetters.typedImage I ρ e
      hU⟩)
    (hroot : inst% ∀ ξ, ∀ Y, (RDX Y) → ∃ (e₀ : OExpr (𝐂₀.datum 𝐟 𝐜).signature [] []) (ps : List ℕ), CExpr.expandVars XE
      (eraseDecorated (𝐏𝐟 ξ)) (𝐜𝐟 ξ) = some (⟨[], [], e₀⟩, ps) ∧ ∃ ℓ : Expr.Labels (𝐂.datum 𝐟 𝐜).Perms (routeReaders
      X) e₀, (𝐂.datum 𝐟 𝐜).LiftConsistentNode (routeTD_laws X (routeTyping X)) (TT).dim (TT).σ ((TT).passage
      (routeTD_laws X (routeTyping X))) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) 𝔞 (routeReaders X) 1 e₀ ℓ ∧
      Agrees (textLabelCode (routeTDatum X)) hrL e₀ ℓ ps Y ∧ Agrees (textLabelCode (routeTDatum X)) hrL e₀ ℓ
      (wordCoords (eraseDecorated (𝐏𝐟 ξ)) XE (𝐰𝐩𝐟 ξ) (𝐜𝐟 ξ)) (oracleTurns hrd (decoAlg PTX (DTX Y)) (ORX Y) (𝐜𝐟 ξ) 0))
    (hO : inst% ∀ ξ, ∀ Y, (RDX Y) → RouteOracleTyped (R₀ := 𝐂₀.datum 𝐟 𝐜) TT PTX (DTX Y) 𝐂₀.lo (𝐂₀.lo_dual_datum (f
      := 𝐟)
      (conj := 𝐜)) (routeRail X) (routeTableSide X).table (eraseDecorated (𝐏𝐟 ξ)) trLabel 𝐥𝐨𝐓 𝐭𝐥 (ORX Y) ((𝐈𝐫 ξ) Y) 1
      (𝐜𝐟 ξ) 0)
    (hQs : inst% ∀ ξ, ∀ Y, (RDX Y) → RouteStripFits Dᵢ (eraseDecorated (𝐏𝐟 ξ)) trLabel PTX (DTX Y) (ORX Y)
      (𝐂₀.lo_dual_datum
      (f := 𝐟) (conj := 𝐜)) (𝐜𝐟 ξ))
    (hcore : inst% ∀ ξ, CExpr.CoreTablesIn coreL (isIslandC closeL) (𝐜𝐟 ξ))
    (hsc : inst% ∀ l, Dᵢ.stripL l = true → coreL l = true)
    (hnat : inst% ∀ ξ, ∀ g : CExpr (𝐂₀.datum 𝐟 𝐜).signature, IsLeafC g → (∀ k, g ≠ .occ k) → ∀ {E : Σ u v, OExpr
      (𝐂₀.datum 𝐟
      𝐜).signature u v} {ps' : List ℕ}, CExpr.expandVars XE (eraseDecorated (𝐏𝐟 ξ)) g = some (E, ps') → CouponsAll
      (NaturalAll TT (routeTwist X (routeTyping X)) (routeTD_laws X (routeTyping X)) (routeMat 𝐂₀ 𝐟 𝐜)) E.2.2)
    (hunt : inst% ∀ ξ, ∀ g : CExpr (𝐂₀.datum 𝐟 𝐜).signature, IsLeafC g → (∀ k, g ≠ .occ k) → ∀ {E : Σ u v, OExpr
      (𝐂₀.datum 𝐟
      𝐜).signature u v} {ps' : List ℕ}, CExpr.expandVars XE (eraseDecorated (𝐏𝐟 ξ)) g = some (E, ps') → Expr.Untwisted
      (TT).σ E.2.2)
    (hleaf : inst% ∀ ξ, ∀ g : CExpr (𝐂₀.datum 𝐟 𝐜).signature, RouteWalkNode carries (isIslandC closeL) (𝐜𝐟 ξ) g →
      IsEvalLeaf
      carries (isIslandC closeL) g → ∀ {E : Σ u v, OExpr (𝐂₀.datum 𝐟 𝐜).signature u v} {qs : List ℕ}, CExpr.expandVars
      XE (eraseDecorated (𝐏𝐟 ξ)) g = some (E, qs) → (TT).KeepsSelL (routeReaders X) (routeTD_readerCount_lifted X
      (routeTyping X) _ _ (routePerm X)) couponOutL (routeTD_laws X (routeTyping X)) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X
      (routeTyping X)) 𝔞 E.2.2 ∧ (∀ a ∈ E.1, ∀ l, M.isLine ((TT).lo l a)) ∧ ∀ a ∈ E.2.1, ∀ l, M.isLine ((TT).lo l a))
    (harity : inst% ∀ x, textBlockArity 𝐂 (routePerm X) 𝐂₀ (routeTD_laws X (routeTyping X)) (routeCodeLegs X) 𝐗
      (EvenDatumCore.routeWordsC (routeCutsOf X)) 𝐞 (st x) = ∑ j, LiftedLetters.textWidth (routeLiftedU 𝐂 𝐟 𝐜
      (routePerm X) 𝐂₀) (routeTD_laws X (routeTyping X)) (le_refl _) (𝕎 x).e₀ (CExpr.selectOf 𝐗 (𝕎 x).ws (𝕎 x).hE) j)
    (WL : inst% WordLines M)
    (hsize : inst% ∀ b, 0 < M.size b)
    (lawsE : inst% (𝐂.datum 𝐟 𝐜).Laws)
    (ME : inst% MoritaLines (𝐂.datum 𝐟 𝐜) lawsE)
    (hsizeE : inst% ∀ b, 0 < ME.size b)
    (Λ : inst% Type)
    (instΛ : inst% CommGroup Λ)
    (val : inst% Λ →* (routeLetters X).K.Kˣ)
    (Tb : inst% EvenTables ME hsizeE Λ val)
    (LB : inst% LedgerOps Λ)
    (Gl : inst% List ℕ)
    (dE : inst% ℕ)
    (act_e : inst% Equiv.Perm (ClassVariant D DL DR C) → (𝐂.datum 𝐟 𝐜).Perms → (𝐂.datum 𝐟 𝐜).Perms)
    (envInP : inst% Program ((Input D) × List (Fin dE)) (((CExpr (𝐂₀.datum 𝐟 𝐜).signature × DecoProgram) × List (Fin
      dE)) ×
      EvenProg.TDBase Tb Gl) (prodBitEncoding (InputBits D) (listBitEncoding (finBitEncoding dE)))
      (EvenProg.envLInBits Tb LB Gl (R₀ := 𝐂₀.datum 𝐟 𝐜) (d := dE)))
    (letterP : inst% Program (ℕ × Bool) ℕ PB NB)
    (letter_run : inst% ∀ x, letterP.run x = (𝐗.letterOf x).val)
    (codeE : inst% (𝐂.datum 𝐟 𝐜).Perms ↪ Fin dE)
    (d₀ : inst% ℕ)
    (code₀ : inst% (𝐂₀.datum 𝐟 𝐜).Perms ↪ Fin d₀)
    (henv : inst% RouteEnvWalks 𝕎 envInP)
    (h₀ : inst% ∀ x, (𝕎 x).off₀ = 0)
    (islandTokProgram : inst% Program (List CToken) Bool (listBitEncoding ctokenBits) BB)
    (hisl : inst% ∀ t : CExpr (𝐂₀.datum 𝐟 𝐜).signature, islandTokProgram.run t.tokens = (isIslandC closeL) t)
    (topP : inst% Program ((Input D) × List (Fin (routeTDatum X).slotWidth)) (𝐂.datum 𝐟 𝐜).Perms (prodBitEncoding
      (InputBits
      D) (listBitEncoding (finBitEncoding (routeTDatum X).slotWidth))) permsBits)
    (htop : inst% ∀ x (a : Fin (𝔞𝔯 x) → Fin (routeTDatum X).slotWidth), topP.run (x, List.ofFn a) = 𝕥 x a)
    (frameP : inst% Program (Input D) (RecordFrameCode (routeTDatum X).slotWidth) (InputBits D) (recordFrameCodeBits
      (routeTDatum X).slotWidth))
    (domFor : inst% ∀ x, RecordFrameFor (𝔻 x) (frameP.run x))
    (couponLetters : inst% ∀ ρ k g (tu : TSel (routeReaders X)), tu.letters = ((𝐂₀).datum 𝐟 𝐜).signature.input k →
      (couponOutL ρ k g tu).letters = ((𝐂₀).datum 𝐟 𝐜).signature.output k)
    (couponOutLM : inst% Equiv.Perm (ClassVariant D DL DR C) → Fin (routeSignatureM 𝐂₀ 𝐟 𝐜).coupons → (routeTDatum
      X).Perms
      → TSel (routeReaders X) → TSel (routeReaders X))
    (hco : inst% ∀ ρ k g tu, couponOutLM ρ (((𝐂₀).datum 𝐟 𝐜).embedIdx k) g tu = couponOutL ρ k g tu)
    (φK : inst% (routeLetters X).K.K →+* (routeLetters X).K.K)
    (hφ : inst% ∀ x, (routeLetters X).K.complexEmbedding (φK x) = (routeLetters X).K.complexEmbedding x)
    (hexp : inst% ∀ x, CExpr.expandVars 𝐗 (EvenDatumCore.routeWordsC (routeCutsOf X) (st x)) (𝐞 (st x)) =
      CExpr.expandVars 𝐗
      (𝕎 x).ws (𝕎 x).c)
    (nP : inst% ℕ)
    (stP : inst% Program (Input D) MacroState (InputBits D) macroStateBits)
    (cutsP : inst% Program (Input D) (List (ℕ × ℕ)) (InputBits D) (listBitEncoding (prodBitEncoding NB NB)))
    {b : ℕ}
    (NTP : inst% CompileProg.NodeTablePrograms (routeTableSide X).NT b)
    (SP : inst% Input D → SharedPositions (𝐂₀.datum 𝐟 𝐜))
    (mk : inst% Input D → StartMarks)
    (letterCup : inst% ∀ a : Letter, OExpr (𝐂₀.datum 𝐟 𝐜).signature [] [(𝐗).letterOf a, (𝐗).letterOf (dualLetter a)])
    (PP : inst% Program (Input D) DecoProgram (InputBits D) decoProgramBits)
    (MKP : inst% Program (Input D) (List ((ℕ × ℕ) × ℕ)) (InputBits D)
      (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)))
    (WP : inst% Program (Input D) (List GroupWordNode) (InputBits D) (listBitEncoding EvenProg.gwBits))
    (hpos₀ : inst% ∀ a, 0 < (𝐂₀.datum 𝐟 𝐜).readerCount a)
    (hMK : inst% ∀ x, MKP.run x = (mk x).1)
    (hWP : inst% ∀ x, WP.run x = (SP x).words)
    (KDP : inst% Program (Input D) (List (Fin ((routeTDatum X).letters + 1))) (InputBits D)
      (kindListBits (routeTDatum X).letters))
    (hstP : inst% ∀ x, stP.run x = st x)
    (hcutsP : inst% ∀ x, cutsP.run x = routeCutsOf X (st x))
    (hb : inst% 1 ≤ b)
    {ΛL : Type}
    [CommGroup ΛL]
    {valL : ΛL →* (routeLetters X).K.Kˣ}
    {lawsTL : (𝐂.datum 𝐟 𝐜).Laws}
    {MTL : MoritaLines (𝐂.datum 𝐟 𝐜) lawsTL}
    {hsizeTL : ∀ b, 0 < MTL.size b}
    (TbL : inst% EvenTables MTL hsizeTL ΛL valL)
    (LBL : inst% LedgerOps ΛL)
    (GlL : inst% List ℕ)
    (islandTokPL : inst% Program (List CToken) Bool (listBitEncoding ctokenBits) BB)
    (envInPL : inst% Program (Input D × List (Fin (textLabelCount (routeTDatum X))))
      (((CExpr (𝐂₀.datum 𝐟 𝐜).signature × DecoProgram) × List (Fin (textLabelCount (routeTDatum X)))) ×
        EvenProg.TDBase TbL GlL)
      (prodBitEncoding (InputBits D) (listBitEncoding (finBitEncoding (textLabelCount (routeTDatum X)))))
      (EvenProg.envLInBits TbL LBL GlL (R₀ := 𝐂₀.datum 𝐟 𝐜) (d := textLabelCount (routeTDatum X))))
    (letterPL : inst% Program (ℕ × Bool) ℕ PB NB)
    (letter_runL : inst% ∀ x, letterPL.run x = (𝐗.letterOf x).val)
    {d₀L : ℕ}
    (code₀L : inst% (𝐂₀.datum 𝐟 𝐜).Perms ↪ Fin d₀L)
    (eSl : inst% BitEncoding (Σ a : Fin (𝐂₀.datum 𝐟 𝐜).letters, Fin (routeReaders X a)))
    (hact1 : inst% ∀ t, 𝔞 t 1 = 1)
    (hcodes : inst% ∀ x a, (𝔻 x) a → (routeWordCodesProgram X KDP).run (x, List.ofFn a) = List.ofFn ((𝕎 x).cz ((𝕔 x) a)))
    (bL : inst% ∀ ξ, (𝐓𝐔 ξ) → EvenProg.TDBase TbL GlL)
    (henvL : inst% ∀ ξ z, envInPL.run (ξ, List.ofFn ((𝕎 ξ).cz z)) =
      ((((𝕎 ξ).c, 𝐏𝐟 ξ), List.ofFn ((𝕎 ξ).cz z)), bL ξ z))
    (yB : inst% ∀ ξ, (𝐓𝐔 ξ) → List (Fin (textLabelCount (routeTDatum X))))
    (cB : inst% ∀ ξ, (𝐓𝐔 ξ) → CExpr (𝐂.datum 𝐟 𝐜).signature)
    (PBL : inst% ∀ ξ, (𝐓𝐔 ξ) → DecoProgram)
    (KB : inst% ∀ ξ, (𝐓𝐔 ξ) → ℕ)
    (lensL : inst% ∀ ξ, (𝐓𝐔 ξ) → List ℕ)
    (valsL : inst% ∀ ξ, (𝐓𝐔 ξ) → List (𝐂.datum 𝐟 𝐜).Perms)
    (hEB : inst% ∀ ξ z, (𝕎 ξ).D z → EvenProg.EnvBase TbL GlL (textLabelCode (routeTDatum X)) (yB ξ z) (cB ξ z) (𝐏𝐓𝐋 ξ)
      (tdReading (𝐃₀𝐟 ξ (𝐘𝐋 ξ z)) 𝐥𝐨𝐓 𝐮𝐧 𝐡𝐜𝐔 (𝐕𝐋 ξ (𝐘𝐋 ξ z)) (𝐏𝐟 ξ) 𝔞 (𝐊𝐋 ξ)) (lensL ξ z) (valsL ξ z) (KB ξ z)
      (EvenProg.tdEnv TbL GlL (textLabelCode (routeTDatum X)) (PBL ξ z) (cB ξ z) (yB ξ z) (bL ξ z)))
    (leafRP leafOP : inst% Program (WEnvL TbL GlL (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))
        (textLabelCount (routeTDatum X)) ×
      WFrame (LiftSt (Equiv.Perm (ClassVariant D DL DR C)) (𝐂.datum 𝐟 𝐜).Perms)
        (List (Tok (𝐂.datum 𝐟 𝐜) × (Equiv.Perm (ClassVariant D DL DR C) × Equiv.Perm (ClassVariant D DL DR C)))))
      (WRes (Fin MTL.blocks → TbL.Entry)
        (List (Tok (𝐂.datum 𝐟 𝐜) × (Equiv.Perm (ClassVariant D DL DR C) × Equiv.Perm (ClassVariant D DL DR C)))))
      (prodBitEncoding (wenvLBits TbL LBL GlL (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))
          (textLabelCount (routeTDatum X)))
        (wgFrBits (liftStBits (𝐂.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C)))
          (aToksBits (𝐂.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C)))))
      (wgRsBits (aToksBits (𝐂.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))) TbL LBL))
    (islandColP : inst% Program (WEnvL TbL GlL (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))
        (textLabelCount (routeTDatum X)) ×
      (WFrame (LiftSt (Equiv.Perm (ClassVariant D DL DR C)) (𝐂.datum 𝐟 𝐜).Perms)
        (List (Tok (𝐂.datum 𝐟 𝐜) × (Equiv.Perm (ClassVariant D DL DR C) × Equiv.Perm (ClassVariant D DL DR C)))) ×
      List (Tok (𝐂.datum 𝐟 𝐜) × (Equiv.Perm (ClassVariant D DL DR C) × Equiv.Perm (ClassVariant D DL DR C)))))
      (Fin MTL.blocks → TbL.Entry)
      (prodBitEncoding (wenvLBits TbL LBL GlL (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))
          (textLabelCount (routeTDatum X)))
        (prodBitEncoding (wgFrBits (liftStBits (𝐂.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C)))
          (aToksBits (𝐂.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))))
          (aToksBits (𝐂.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))))) (colBits TbL LBL))
    (CwL ewL By KdL : inst% ℕ)
    (Wt : inst% ∀ ξ z, (𝕎 ξ).D z → (𝐖𝐋𝐊) (fun _ : Unit => 𝐀𝐋 ξ (𝐘𝐋 ξ z)) (fun _ σ => σ.1) CwL ewL (List.ofFn ((𝕎
      ξ).cz z))
      (𝕎 ξ).c (𝐏𝐟 ξ) () (fun _ : Unit => (𝕎 ξ).HoutL z) (isIslandC closeL) (𝐄𝐋 ξ (List.ofFn ((𝕎 ξ).cz z)) (bL ξ z)))
    (Kd : inst% DescLabels (InputBits D) (routeTDatum X).slotWidth (routeFoldR X nP) 𝔞𝔯 (stripDescBits (finTypeBits
      (CoreShape (Dᵢ.leafNVR (routeRail X) + Dᵢ.turnKR (routeRail X) * Dᵢ.leafNWR (routeRail X) + Dᵢ.turnKR
      (routeRail X) + 1) (Dᵢ.leafKOR (routeRail X)))))
      (dirDescBits M.blocks))
    (TSg : inst% LabelSegment (InputBits D) (routeTDatum X).slotWidth (routeFoldR X nP) 𝔞𝔯)
    (dirP : inst% Fin M.blocks → Program ((Input D × ℕ) × List (Fin (routeTDatum X).slotWidth)) (Fin (routeFoldR X nP))
      (labelQueryBits (InputBits D) (routeTDatum X).slotWidth) (finBitEncoding (routeFoldR X nP))) : Type 1 :=
  RouteWitnessOpenRest X (st := st) (p := p) (hpos := hpos) (TP := TP) (ss := ss) (rd := rd) (S := S) (hq₀ :=
      hq₀) (hrd := hrd) (hrL := hrL) (M := M) (hML := hML) (hcol := hcol) (hrow := hrow) (op := op) (hop := hop)
      (couponOutL := couponOutL) (carries := carries) (closeL := closeL) (leafFlag := leafFlag) (I := I) (couponOut :=
      couponOut) (cl := cl) (tr := tr) (trLabel := trLabel) (Bm := Bm) (Tr := Tr) (NT := NT) (states := states) (Dᵢ :=
      Dᵢ) (coreL := coreL) (e₀f := e₀f) (psf := psf) (hEf := hEf) (laws₀ := laws₀) (hcount := hcount) (hfam := hfam)
      (hmal := hmal) (hcoK := hcoK) (hst := hst) (hc := hc) (htm := htm) (hsplit := hsplit) (hlifts := hlifts) (Xf :=
      Xf) (hshapes := hshapes) (hcapR := hcapR) (hTin := hTin) (hanc := hanc) (hfree := hfree) (hd' := hd') (hcup :=
      hcup) (couponLettersT := couponLettersT) (hcoT := hcoT) (hcoL := hcoL) (hA1 := hA1) (hact := hact) (htabU :=
      htabU) (forcedT := forcedT) (lo := lo) (tp := tp) (tin := tin) (tout := tout) (capG := capG) (Q := Q) (natural
      := natural) (keeps := keeps) (htrans := htrans) (hroot := hroot) (hO := hO) (hQs := hQs) (hcore := hcore) (hsc
      := hsc) (hnat := hnat) (hunt := hunt) (hleaf := hleaf) (harity := harity) (WL := WL) (hsize := hsize) (lawsE :=
      lawsE) (ME := ME) (hsizeE := hsizeE) (Λ := Λ) (instΛ := instΛ) (val := val) (Tb := Tb) (LB := LB) (Gl := Gl) (dE
      := dE) (act_e := act_e) (envInP := envInP) (letterP := letterP) (letter_run := letter_run) (codeE := codeE) (d₀ :=
      d₀) (code₀ := code₀) (henv := henv) (h₀ := h₀) (islandTokProgram := islandTokProgram) (hisl := hisl) (topP := topP) (htop :=
      htop) (couponLetters := couponLetters) (couponOutLM := couponOutLM) (hco
      := hco) (φK := φK) (hφ := hφ) (hexp := hexp) (r₀ := routeFoldR X nP) (nzr := routeFoldR_neZero X nP) (hqr :=
      routeFoldR_slotWidth X nP) (dfl := routeFoldDfl X nP) (W := 𝐖𝐒) (K := Kd.segment) (Lg := 𝐋𝐆) (Ls := 𝐋𝐒) (Dg :=
      𝐃𝐆)

/-- **The labels of the read descriptors of the island cores with the readings at the word offsets at an entry
of the route** (Lemma 14.36): `routeCoreKdR` at the shared data of the entry (`routeCoreSharedE`),
the arity `0` of the labels at the codes, the turns at the word offsets computed from the codes
(`routeSharedTurnOffP`, `sigWordBound + 2` slots), their codes `routeStripEnc` among the labels of the fold and
the codes of the tuples `routeWordCodesProgram`. -/
def routeSharedKd {Γ : Type} [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] {k : ℕ}
    {val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ} (LT : RouteEntryLedgerTables X Γ k val) {d₀' : ℕ}
    (code₀' : inst% ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).Perms ↪ Fin d₀')
    (O : inst% RouteEntryLedgerOpen X d Cp finite LT.env code₀' Γ k val LT) :=
  routeCoreKdR X d Cp finite LT code₀' O.legLeafRP O.legLeafOP O.legIslandColProgram (routeIslandTokP X code₀') code₀'
    (tablePerm_dual D DL DR C X.fixed X.finite) (EvenProg.sliceELP LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl
    (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X))) (routeCoreSharedE X d Cp
    finite LT code₀' O) 0 (routeSharedTurnOffP X d Cp finite LT code₀') (sigWordBound (𝐂₀.datum 𝐟 𝐜).signature + 2)
    (routeStripEnc X (routeWitnessNP X d Cp finite LT.Pt)) (routeWordCodesProgram X ((liftKindsProgram (routeLiftedU
    (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X)
    (routeDatumAt X (routeTyping X))) ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters
    X).K) (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) ((routeNTPrograms X).readLetter)
    (readLetter_run_route X (routeNTPrograms X))).comp (envTokensWordsProgram (routeEnvIn X d Cp finite LT.env))))

/-- The segment of the terms of the remaining inputs at an entry of the route. -/
abbrev RouteWitnessTSgR {Γ : Type} [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] {k : ℕ}
    {val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ} (LT : RouteEntryLedgerTables X Γ k val) {d₀' : ℕ}
    (code₀' : inst% ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).Perms ↪ Fin d₀')
    (O : inst% RouteEntryLedgerOpen X d Cp finite LT.env code₀' Γ k val LT) : Type :=
  LabelSegment (InputBits D) (routeTDatum X).slotWidth (routeFoldR X (routeWitnessNP X d Cp finite LT.Pt)) (fun x =>
    textBlockArity (routeTD X (routeTyping X)) (routePerm X) (routeDatumAt X (routeTyping X)) (routeTD_laws X
    (routeTyping X)) (RecordCodeLegs.ofSlots (routeTDatum X) (le_refl _) (routeTD_laws X (routeTyping X)))
    ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
    X).K.K) (routeRail X) (routeTableSide X).table) (EvenDatumCore.routeWordsC (routeCutsOf X)) ((routeDatumAt X
    (routeTyping X)).routeCC (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routeTable X
    (routeTyping X)) (routeRail X) (routeTableSide X).table (routeTableSide X).NT (routeCutsOf X)) (respellState
    ((routeDesignAt X d Cp finite).replay.run x).1))

end Route

end SymPlGH.Record.Direct
