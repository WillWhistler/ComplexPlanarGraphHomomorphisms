module

public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessPartsRoute
public import SymPlGH.Even.Direct.Route.RouteBaseOracles
public import SymPlGH.Even.Direct.Route.RouteBaseIrRefs
public import SymPlGH.Even.Direct.Route.RouteFamTurnInputs
public import SymPlGH.Even.Direct.Route.RouteFamKinds
public import SymPlGH.Even.Direct.Route.RouteStripsRoute
public import SymPlGH.Even.Direct.StripDualStarts
public import SymPlGH.Even.Direct.MarksReadingDual
public import SymPlGH.Even.Direct.Route.RouteLiveSplit
public import SymPlGH.Even.Direct.Route.RouteStartsRoute
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkLeafParts
public import SymPlGH.Even.Direct.Route.RouteFoldInputsTok
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.InstantiatedTerm

/-!
# The parts of the support witness at the letters of the route and the inputs of the turn tuples

See Lemmas 14.34, 14.32, 14.36 and 14.37, read in the labelled
frame of Lemmas 13.19, 13.25, 13.27, 14.36 and 14.37.

The walks of the route run at the typed letters of the route (`routeTypedLetter`, `routeUntyped`, with
`routeWord_hlo`, `routeWord_hdual`, `routeWord_hmate`, `routeWord_hsd`, `routeUntyped_lo`,
`routeUntyped_readerCount`, `routeTD_readerCount_lifted`). At the final states of the walks with their facts
(`RouteFamStates`) the inputs of the turn tuples are those of the family of contexts: the group words
(`routeFam_hext`, `routeFam_hdec`, `routeFam_hbase`), the starts (`routeFam_hzero`, `routeFam_hunm`,
`routeFam_hstart`), the typing of the split table (`routeFam_htyped`), the kinds (`routeFam_hkind`) and the strip
condition (`routeStrips_stripPairW_route`, at the dual starts of the reading, `marksReading_start_dualAt`):
`RouteWitnessParts.ofRouteData`.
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
open SymPlGH.Record.Direct.CompileProg (NB BB PB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (permsBits LedgerOps WEnvL wenvLBits SubAt)

attribute [local instance] SymPlGH.Statement.Presentation.numberField
  PlanarCounting.Statement.ExactFieldPresentation.numberField

without_info_trees
local notation "Recipe" => SymPlGH.Record.Direct.Expr

section Route

open SymPlGH.Source SymPlGH.Record.Direct.CoreProg
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Decision.Even.Exist
open SymPlGH.Algorithm.Bands SymPlGH.Record.Direct.KeyRuns SymPlGH.Record.Direct.CutGraph

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

without_info_trees
set_option hygiene false in
/-- The typed core of the route. -/
local notation "𝐂" => (routeTD X (routeTyping X))
without_info_trees
set_option hygiene false in
/-- The untyped core of the route. -/
local notation "𝐂₀" => (routeDatumAt X (routeTyping X))
without_info_trees
set_option hygiene false in
/-- The section of the field of the letters of the route. -/
local notation "𝐟" => (rangeSection (routeLetters X).K)
without_info_trees
set_option hygiene false in
/-- The conjugation of the field of the letters of the route. -/
local notation "𝐜" => (starRingEnd (routeLetters X).K.K)
without_info_trees
set_option hygiene false in
/-- The expansion of the route. -/
local notation "𝐗" => (routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table
without_info_trees
set_option hygiene false in
/-- The compressed expressions of the route with the readers at the cuts. -/
local notation "𝐞" => (routeDatumAt X (routeTyping X)).routeCC (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeTable X (routeTyping X)) (routeRail X) (routeTableSide X).table
  (routeTableSide X).NT (routeCutsOf X)

without_info_trees
set_option hygiene false in
/-- The action of the twists on the slot permutations of the route. -/
local notation "𝔞" => (copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X)))
without_info_trees
set_option hygiene false in
/-- The reorders of the slots of the copies of the route. -/
local notation "𝔱𝔰" => (copySigma (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X)))
without_info_trees
set_option hygiene false in
/-- The twist laws of the route. -/
local notation "𝔥𝔄" => (routeTwist_laws X (routeTyping X))
without_info_trees
set_option hygiene false in
/-- The twists of the letters of the route. -/
local notation "𝔥𝔗" => (routeTD_twistsLetters X (routeTyping X) (routePerm X) (fun _ => rfl)
  (tablePerm_dual D DL DR C X.fixed X.finite) (routeTD_laws X (routeTyping X)))
without_info_trees
set_option hygiene false in
/-- The duals of the letter permutations of the route. -/
local notation "𝔪" => (tablePerm_dual D DL DR C X.fixed X.finite)
without_info_trees
set_option hygiene false in
/-- The twist of the identity of the route. -/
local notation "𝔥𝔄₁" => (routeTwist_laws X (routeTyping X)).one
without_info_trees
set_option hygiene false in
/-- The entries of the untyped core of the route in the range of the section. -/
local notation "𝔣₀" => (routeDatum_rangeSection X (routeTyping X))
without_info_trees
set_option hygiene false in
/-- The entries of the typed core of the route in the range of the section. -/
local notation "𝔣₁" => (routeTD_rangeSection X (routeTyping X))


set_option quotPrecheck false
set_option hygiene false

without_info_trees
/-- The rows of the table side of the route. -/
local notation "LO" => (routeTableSide X).NT.listOne
without_info_trees
/-- The letters of the transport at the core of the route. -/
local notation "TS" => (letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
without_info_trees
/-- The cut reads of the cut graph at an input. -/
local notation "CR" ξ:max => (cutReadsOf (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
  (routeDeco X (p ξ)) hpos (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
  (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
  (respellState (p ξ)) (TP ξ) (ss ξ) (rd ξ))
without_info_trees
/-- The programs of the walks. -/
local notation "𝐏𝐟" => (routeFamPf X p hpos TP ss rd S)
without_info_trees
/-- The expressions of the walks. -/
local notation "𝐜𝐟" => (routeFamCf X p hpos S)
without_info_trees
/-- The start marks of the walks. -/
local notation "𝐦𝐤𝐟" => (routeFamMk X p)
without_info_trees
/-- The merged tables of the walks split by kinds. -/
local notation "𝐓𝐦𝐟" => (routeFamTm X p hpos TP ss rd S)
without_info_trees
/-- The shared words of the walks. -/
local notation "𝐖𝐬𝐟" => (routeFamWs X p hpos TP ss rd)
without_info_trees
/-- The group words of the walks. -/
local notation "𝐖𝐨𝐟" => (routeFamWo X p hpos TP ss rd S)
without_info_trees
/-- The word coordinates of the walks. -/
local notation "𝐰𝐩𝐟" => (routeFamWp X p hpos TP ss rd S)
without_info_trees
/-- The readings of the decorations of the walks. -/
local notation "𝐃₀𝐟" => (routeFamD₀ X p hpos)
without_info_trees
/-- The references off the rails of the walks. -/
local notation "𝐫𝐎𝐟𝐟" => fun ξ => routeFamRefOff X (p ξ) (CR ξ) (S ξ)
without_info_trees
/-- The compact decorated words of the cut graph at a state. -/
local notation "PCW[" p ", " S "]" =>
  compactDecoW (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts
without_info_trees
/-- The tables of the phi keys of the cut graph at a state. -/
local notation "PHI[" p ", " S "]" =>
  phiTableW (fun _ => routeRecipeDatum X p) (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts
without_info_trees
/-- The typed letters of the route. -/
local notation "𝐭𝐥" => (routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X))
without_info_trees
/-- The typed datum letters of the route. -/
local notation "𝐥𝐨𝐓" => (routeTD X (routeTyping X)).lo
without_info_trees
/-- The untyped letters of the route. -/
local notation "𝐮𝐧" => (routeUntyped X (routeTyping X))
without_info_trees
/-- A typed letter has the readers of its untyped letter. -/
local notation "𝐡𝐮𝐧" => fun b => (routeUntyped_readerCount X (routeTyping X) 𝐟 𝐜 b).symm
without_info_trees
/-- The untyped letter of a lift of a letter is the letter. -/
local notation "𝐡𝐮𝐧𝐥𝐨" => (routeUntyped_lo X (routeTyping X) 𝐟 𝐜 (routePerm X))
without_info_trees
/-- An untyped letter has the readers of its typed letter. -/
local notation "𝐡𝐜𝐔" => (routeUntyped_readerCount X (routeTyping X) 𝐟 𝐜)
without_info_trees
/-- The lifts of a letter have its readers. -/
local notation "𝐡𝐫₀" => (routeTD_readerCount_lifted X (routeTyping X) 𝐟 𝐜 (routePerm X))
without_info_trees
/-- The datum letter of a typed letter is the lift of its letter. -/
local notation "𝐡𝐥𝐨" => (routeWord_hlo X)
without_info_trees
/-- The typed letter of a dual is the dual of the typed letter. -/
local notation "𝐡𝐝𝐮" => (routeWord_hdual X)
without_info_trees
/-- A dual letter permutes the lifts by the inverse. -/
local notation "𝐡𝐦𝐚" => (routeWord_hmate X)
without_info_trees
/-- The start lifts of the walks. -/
local notation "𝐬𝐭𝐚" ξ:max => (routeStart (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (𝐏𝐟 ξ)) (𝐜𝐟 ξ)
  (𝐦𝐤𝐟 ξ) (labelDefault 𝐗 (𝐏𝐟 ξ)))
without_info_trees
/-- The tuple at which the merged tables are typed. -/
local notation "𝐲₀" => ([] : List (Fin (textLabelCount (routeTDatum X))))
without_info_trees
/-- The strip condition of the word programs of the walks. -/
local notation "𝐐𝐰" => fun ξ => StripPairW (eraseDecorated (𝐏𝐟 ξ)) (routeStripL X)

/-! ### The facts of the walks from the family of contexts -/

without_info_trees
/-- The turns of the cut graphs read letters of nodes of the decorated programs. -/
local notation "𝐡𝐫𝐮𝐧" => fun ξ => buildTurns_letterNodes _ _ _ _ _ _ hpos _ _ _ _ _ _ _ (baseFacts_route X (hst ξ).hT
  (hst ξ).hprobes (hst ξ).typed (hst ξ).hlabels (hst ξ).hLC) (cutGraphCorrect_route X (hst ξ).hT (hst ξ).hprobes (hst
    ξ).typed (hst ξ).hlabels (hst ξ).hLC hpos) (partnersClosed_route X (hst ξ).hT (hst ξ).hprobes (hst ξ).typed (hst
      ξ).hlabels (hst ξ).hLC) (startsFacts_route X (hst ξ).hT (hst ξ).hprobes (hst ξ).typed (hst ξ).hlabels (hst
        ξ).hLC).ports (startsFacts_route X (hst ξ).hT (hst ξ).hprobes (hst ξ).typed (hst ξ).hlabels (hst ξ).hLC).rails
          (startsFacts_route X (hst ξ).hT (hst ξ).hprobes (hst ξ).typed (hst ξ).hlabels (hst ξ).hLC).off (fun _ _ _ hr
            _ ha => (recipeWords_route X (hst ξ).hT (hst ξ).hprobes (hst ξ).typed (hst ξ).hlabels (hst ξ).hLC hr ha).1)
              (TP ξ) (hst ξ).hss (hst ξ).hrd
without_info_trees
/-- The pieces of the origins of the keys are words of owners or ports. -/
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
without_info_trees
/-- The reference data of the split merged oracles read live letters. -/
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
without_info_trees
/-- The letters of the words of the owners off the rails carry labels of starts. -/
local notation "𝐡𝐫𝐞𝐜𝐢𝐩𝐞" => fun ξ => routeRecipeLetters_started X (hT := (hst ξ).hT) (hprobes := (hst ξ).hprobes)
  (typed := (hst ξ).typed) (hlabels := (hst ξ).hlabels) (hLC := (hst ξ).hLC) (hshapes := hshapes ξ) (hstarts :=
    routeOwnerStarts_route X (hT := (hst ξ).hT) (hprobes := (hst ξ).hprobes) (typed := (hst ξ).typed) (hlabels := (hst
      ξ).hlabels) (hLC := (hst ξ).hLC) (hshapes := hshapes ξ) (letterCup := routeLetterCup X) (hcapR := hcapR ξ) (hTin
        := hTin ξ)) (hanc := hanc) (hfree := hfree)
without_info_trees
/-- The group words of the merged tables extend the shared words. -/
local notation "𝐡𝐞𝐱𝐭" => fun ξ => routeFam_hext X (p := p ξ) (cr := CR ξ) (S := S ξ) (origs := routeOriginTable X (p ξ)
  hpos)
without_info_trees
/-- The decorations of the compact programs are addresses of the shared words. -/
local notation "𝐡𝐝𝐞𝐜" => fun ξ => routeFam_hdec X (p := p ξ) (cr := CR ξ) (S := S ξ)
without_info_trees
/-- The group words of the merged tables start with the unit word. -/
local notation "𝐡𝐛𝐚𝐬𝐞" => fun ξ => routeFam_hbase X (p := p ξ) (cr := CR ξ) (S := S ξ) (origs := routeOriginTable X (p
  ξ) hpos)
without_info_trees
/-- A label without a start mark starts at the slot `0`. -/
local notation "𝐡𝐳𝐞𝐫𝐨" => fun ξ => routeFam_hzero X (p := p ξ) (hpos := hpos)
without_info_trees
/-- The kinds of the walks fit at their word nodes. -/
local notation "𝐡𝐟𝐢𝐭" => fun ξ => routeFam_hkind X (hT := (hst ξ).hT) (hprobes := (hst ξ).hprobes) (typed := (hst
  ξ).typed) (hlabels := (hst ξ).hlabels) (hLC := (hst ξ).hLC) (hcaps := (hst ξ).hcaps) (hcups := (hst ξ).hcups) (hpos
    := hpos) (hS := (hst ξ).hS) (TP := TP ξ) (hss := (hst ξ).hss) (hrd := (hst ξ).hrd) (tl := 𝐭𝐥) (loT := 𝐥𝐨𝐓)
      (hreaders₀ := 𝐡𝐫₀) (hdual := 𝐡𝐝𝐮) (hlo := 𝐡𝐥𝐨) (hE := hEf ξ)
without_info_trees
/-- A reference datum off the rails has a label without a start mark. -/
local notation "𝐡𝐮𝐧𝐦" => fun ξ => routeFam_hunm X (p := p ξ) (cr := CR ξ) (S := S ξ) (hpos := hpos) (origs :=
  routeOriginTable X (p ξ) hpos) (hT := (hst ξ).hT) (hprobes := (hst ξ).hprobes) (typed := (hst ξ).typed) (hlabels :=
    (hst ξ).hlabels) (hLC := (hst ξ).hLC) (hshp := (hst ξ).hshp) (hPcT := routeFam_hPcT X (p := p ξ) (cr := CR ξ) (S :=
      S ξ) (hpos := hpos) (origs := routeOriginTable X (p ξ) hpos) (hT := (hst ξ).hT) (hprobes := (hst ξ).hprobes)
        (typed := (hst ξ).typed) (hlabels := (hst ξ).hlabels) (hLC := (hst ξ).hLC) (hS := (hst ξ).hS) (hrun := 𝐡𝐫𝐮𝐧 ξ)
          (horig := 𝐡𝐨𝐫𝐢𝐠 ξ)) (Tl := routeTL X) (tl := 𝐭𝐥) (hreaders₀ := 𝐡𝐫₀) (hdual := 𝐡𝐝𝐮) (wp := 𝐰𝐩𝐟 ξ)
without_info_trees
/-- The starts of the reference slots on the rails are read at their start variables. -/
local notation "𝐡𝐬𝐭𝐚𝐫𝐭" => fun ξ Y hY => routeFam_hstart X (p := p ξ) (cr := CR ξ) (S := S ξ) (hpos := hpos) (origs :=
  routeOriginTable X (p ξ) hpos) (hT := (hst ξ).hT) (hprobes := (hst ξ).hprobes) (typed := (hst ξ).typed) (hlabels :=
    (hst ξ).hlabels) (hLC := (hst ξ).hLC) (hshp := (hst ξ).hshp) (letterCup := routeLetterCup X) (Tl := routeTL X) (tl
      := 𝐭𝐥) (hreaders₀ := 𝐡𝐫₀) (hdual := 𝐡𝐝𝐮) (hreaders := routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm
        X)) (hlo := 𝐡𝐥𝐨) (untyped := 𝐮𝐧) (hcount := 𝐡𝐜𝐔) (hPcT := routeFam_hPcT X (p := p ξ) (cr := CR ξ) (S := S ξ)
          (hpos := hpos) (origs := routeOriginTable X (p ξ) hpos) (hT := (hst ξ).hT) (hprobes := (hst ξ).hprobes)
            (typed := (hst ξ).typed) (hlabels := (hst ξ).hlabels) (hLC := (hst ξ).hLC) (hS := (hst ξ).hS) (hrun := 𝐡𝐫𝐮𝐧
              ξ) (horig := 𝐡𝐨𝐫𝐢𝐠 ξ)) (hc := hc ξ) (hEf := hEf ξ) (hlive := 𝐡𝐥𝐢𝐯𝐞 ξ) (hrecipe := 𝐡𝐫𝐞𝐜𝐢𝐩𝐞 ξ) (code :=
                textLabelCode (routeTDatum X)) (natural := _) (outP := _) (y := Y) (hy := hY)
without_info_trees
/-- The split merged tables are typed at the lifts of the turn coordinates. -/
local notation "𝐡𝐭𝐲𝐩𝐞𝐝" => fun ξ => routeFam_htyped X (p := p ξ) (cr := CR ξ) (S := S ξ) (hpos := hpos) (origs :=
  routeOriginTable X (p ξ) hpos) (Tl := routeTL X) (hτ := routeSlotTwistR X) (hmate := 𝐡𝐦𝐚) (letterCup :=
    routeLetterCup X) (st := 𝐬𝐭𝐚 ξ) (code := textLabelCode (routeTDatum X)) (y := 𝐲₀) (htm := htm ξ) (hsplit := hsplit
      ξ) (hlifts := hlifts ξ)
without_info_trees
/-- Dual typed letters have one sort. -/
local notation "𝐡𝐬𝐝" => (routeWord_hsd X)
without_info_trees
/-- The strip condition holds at the word nodes of the walks. -/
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

without_info_trees
/-- A part of the walk at the leaves of a text of the route. -/
local notation "XE" => (datumExpansionAt (R := 𝐂₀.datum 𝐟 𝐜) 𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X)
  (routeTableSide X).table)
without_info_trees
/-- A part of the walk at the leaves of a text of the route. -/
local notation "TT" => (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀)
without_info_trees
/-- A part of the walk at the leaves of a text of the route. -/
local notation "PTX" => (typedDecoProgram (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀)
  (datumExpansionAt (R := 𝐂₀.datum 𝐟 𝐜) 𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) (routeTableSide
    X).table).letterOf 𝐭𝐥 (𝐏𝐟 ξ))
without_info_trees
/-- A part of the walk at the leaves of a text of the route. -/
local notation "DTX" Y => (rwDT 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
  (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) (datumExpansionAt (R
    := 𝐂₀.datum 𝐟 𝐜)
  𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) (routeTableSide X).table) 𝐥𝐨𝐓 𝐮𝐧
  𝐡𝐜𝐔 (routeSlotTwistR X) (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐦𝐤𝐟 ξ) (𝐖𝐬𝐟 ξ) (𝐃₀𝐟 ξ) Y)
without_info_trees
/-- A part of the walk at the leaves of a text of the route. -/
local notation "RDX" Y => (RouteDom (routeReaders X) (textLabelCode (routeTDatum X)) (fun k ρ => (𝐂.datum 𝐟
  𝐜).LiftNatural (routeTD_laws X (routeTyping X))
  (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).dim (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).σ ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X)
    𝐂₀).passage (routeTD_laws X (routeTyping X)))
  (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) ρ k) (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀)
    (datumExpansionAt (R := 𝐂₀.datum 𝐟 𝐜)
    𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) (routeTableSide X).table)
  (eraseDecorated (𝐏𝐟 ξ))) (𝐜𝐟 ξ) Y)
without_info_trees
/-- A part of the walk at the leaves of a text of the route. -/
local notation "ORX" Y => (rwOr 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
  (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) (datumExpansionAt (R
    := 𝐂₀.datum 𝐟 𝐜)
  𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) (routeTableSide X).table)
  𝐡𝐫₀ (routeSlotTwistR X) (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐓𝐦𝐟 ξ) (𝐖𝐨𝐟 ξ) (𝐰𝐩𝐟 ξ) Y)

without_info_trees
/-- A part of the walk at the leaves of a text of the route. -/
local notation "HCX" Y => (rw_hc 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
  (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) (datumExpansionAt (R
    := 𝐂₀.datum 𝐟 𝐜)
  𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) (routeTableSide X).table) 𝐭𝐥 𝐥𝐨𝐓
  𝐮𝐧 𝐡𝐮𝐧𝐥𝐨 𝐡𝐜𝐔 (routeSlotTwistR X) (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐦𝐤𝐟 ξ) (𝐖𝐬𝐟 ξ) (𝐃₀𝐟 ξ) 𝐡𝐥𝐨 𝐡𝐝𝐮 𝐡𝐦𝐚 Y)
without_info_trees
/-- A part of the walk at the leaves of a text of the route. -/
local notation "HRX" Y => (rw_hr 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
  (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) (datumExpansionAt (R
    := 𝐂₀.datum 𝐟 𝐜)
  𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) (routeTableSide X).table) 𝐭𝐥 𝐥𝐨𝐓
  𝐮𝐧 𝐡𝐮𝐧 𝐡𝐮𝐧𝐥𝐨 𝐡𝐜𝐔 (routeSlotTwistR X) (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐦𝐤𝐟 ξ) (𝐖𝐬𝐟 ξ) (𝐃₀𝐟 ξ) 𝐡𝐥𝐨 𝐡𝐝𝐮 Y)
without_info_trees
/-- The input oracle of the base of the walk at an input and a tuple of codes (`routeBaseIr`). -/
local notation "𝐈𝐁" ξ:max Y:max => (routeBaseIr X (𝐏𝐟 ξ) (𝐜𝐟 ξ) (routeFamInputMerged X (p ξ) hpos (CR ξ) (S ξ)) Y)
without_info_trees
/-- A part of the walk at the leaves of a text of the route. -/
local notation "HOX" Y => (tdHoutLR (R₀ := 𝐂₀.datum 𝐟 𝐜) (routeTD_laws X (routeTyping X)) (routeLiftedU 𝐂 𝐟 𝐜 (routePerm
  X) 𝐂₀) (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) 𝐮𝐧 𝐡𝐮𝐧
  𝔞 _ _ 𝐡𝐮𝐧𝐥𝐨 (routeActsOnSortsR X) (HCX Y) I 𝐂₀.lo (routeTableSide X).table (eraseDecorated (𝐏𝐟 ξ)) couponOut cl tr
    trLabel hrd couponOutL (textLabelCode (routeTDatum X))
  (datumExpansionAt (R := 𝐂₀.datum 𝐟 𝐜) 𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) (routeTableSide
    X).table).letterOf (𝐏𝐟 ξ) Dᵢ.stripL
  (routeBaseOr X (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐓𝐦𝐟 ξ) (𝐖𝐨𝐟 ξ) leafFlag Y) (𝐈𝐁 ξ Y))
without_info_trees
/-- A part of the walk at the leaves of a text of the route. -/
local notation "ALX" Y => (rwAL 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
  (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) (datumExpansionAt (R
    := 𝐂₀.datum 𝐟 𝐜)
  𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) (routeTableSide X).table) 𝐭𝐥 𝐥𝐨𝐓
  𝐮𝐧 𝐡𝐮𝐧 𝐡𝐮𝐧𝐥𝐨 (routeActsOnSortsR X) 𝐡𝐜𝐔 (routeSlotTwistR X) (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐦𝐤𝐟 ξ) (𝐖𝐬𝐟 ξ) (𝐃₀𝐟 ξ) 𝐡𝐥𝐨 𝐡𝐝𝐮 𝐡𝐦𝐚 Y)
without_info_trees
/-- A part of the walk at the leaves of a text of the route. -/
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


without_info_trees
/-- The typed input values of the walks. -/
local notation "𝐈𝐫" ξ:max => (routeFamIr X (p ξ) hpos (CR ξ) (S ξ) 𝐡𝐫₀)
without_info_trees
/-- The output handles of the walks at the lifts of the nodes. -/
local notation "𝐇𝐨𝐮𝐭" => fun ξ Y => fun t y off ρ σ => (HOX Y) t y off ρ σ


without_info_trees
/-- The coupons of the expressions of the walks transport bank currents. -/
local notation "𝐨𝐜𝐜" => fun ξ k hk => routeFam_hocc X (p ξ) hpos _ _ k hk
without_info_trees
/-- The turn tuples of the walks at the values of the group words. -/
local notation "𝐭𝐯𝐘" => (routeFam_htvY X (hrd := hrd) (M := M) (tl := 𝐭𝐥) (loT := 𝐥𝐨𝐓) (un := 𝐮𝐧) (hcount := 𝐡𝐜𝐔)
  (hreaders₀ := 𝐡𝐫₀) (Pf := 𝐏𝐟) (cf := 𝐜𝐟) (mkf := 𝐦𝐤𝐟) (Tmf := 𝐓𝐦𝐟) (Wsf := 𝐖𝐬𝐟) (Wof := 𝐖𝐨𝐟) (wpf := 𝐰𝐩𝐟) (D₀f
    := 𝐃₀𝐟) (refOff := 𝐫𝐎𝐟𝐟) (hext := 𝐡𝐞𝐱𝐭) (hdec := 𝐡𝐝𝐞𝐜) (hbase := 𝐡𝐛𝐚𝐬𝐞) (hsd := 𝐡𝐬𝐝) (htyped := 𝐡𝐭𝐲𝐩𝐞𝐝) (hfit :=
      𝐡𝐟𝐢𝐭) (hstart := 𝐡𝐬𝐭𝐚𝐫𝐭) (hEf := hEf) (hlo := 𝐡𝐥𝐨) (hdual := 𝐡𝐝𝐮))
without_info_trees
/-- The rails of the turn tuples of the walks. -/
local notation "𝐫𝐚𝐢𝐥𝐘" => (routeFam_hrailY X (hrd := hrd) (M := M) (tl := 𝐭𝐥) (loT := 𝐥𝐨𝐓) (un := 𝐮𝐧) (hcount :=
  𝐡𝐜𝐔) (hreaders₀ := 𝐡𝐫₀) (Pf := 𝐏𝐟) (cf := 𝐜𝐟) (mkf := 𝐦𝐤𝐟) (Tmf := 𝐓𝐦𝐟) (Wsf := 𝐖𝐬𝐟) (Wof := 𝐖𝐨𝐟) (wpf :=
    𝐰𝐩𝐟) (D₀f := 𝐃₀𝐟) (refOff := 𝐫𝐎𝐟𝐟) (hext := 𝐡𝐞𝐱𝐭) (hdec := 𝐡𝐝𝐞𝐜) (hbase := 𝐡𝐛𝐚𝐬𝐞) (hsd := 𝐡𝐬𝐝) (htyped := 𝐡𝐭𝐲𝐩𝐞𝐝)
      (hfit := 𝐡𝐟𝐢𝐭) (hunm := 𝐡𝐮𝐧𝐦) (hzero := 𝐡𝐳𝐞𝐫𝐨) (hEf := hEf) (hlo := 𝐡𝐥𝐨) (hdual := 𝐡𝐝𝐮))
without_info_trees
/-- The oracles of the walks fit under the strip condition. -/
local notation "𝐟𝐢𝐭𝐘" => fun ξ => rwOracleFits_strip (C := 𝐂) (f := 𝐟) (conj := 𝐜) (s := routePerm X) (C₀ := 𝐂₀) (A :=
  routeTwist X (routeTyping X)) (act := 𝔞) (readers := routeReaders X) (hreaders := routeTD_readerCount_lifted X
    (routeTyping X) _ _ (routePerm X)) (code := textLabelCode (routeTDatum X)) (X := 𝐗) (tl := 𝐭𝐥) (loT := 𝐥𝐨𝐓) (un :=
      𝐮𝐧) (hcount := 𝐡𝐜𝐔) (hreaders₀ := 𝐡𝐫₀) (hτ := routeSlotTwistR X) (P := 𝐏𝐟 ξ) (c := 𝐜𝐟 ξ) (mk := 𝐦𝐤𝐟 ξ)
        (Tm := 𝐓𝐦𝐟 ξ) (Ws := 𝐖𝐬𝐟 ξ) (Wo := 𝐖𝐨𝐟 ξ) (wp := 𝐰𝐩𝐟 ξ) (D₀ := 𝐃₀𝐟 ξ) (stripL := routeStripL X) (hE := hEf ξ)
          (hfit := 𝐡𝐟𝐢𝐭 ξ) (Dom := fun Y => RDX Y) (hQw := 𝐡𝐐𝐰 ξ)

without_info_trees
set_option hygiene false in
/-- The default slots of the reader variables of the texts: the first slots of their letters. -/
local notation "𝔡𝔣" => (routeFamDflt X
    (Pf := 𝐏𝐟) (cf := 𝐜𝐟) (hEf := hEf) (hpos := hcount))

without_info_trees
set_option hygiene false in
/-- The layouts of the texts are closed under the operation. -/
local notation "𝔥𝔠𝔩" => (routeFam_hclosed X (hrd := hrd) (M := M) (hop := hop)
    (Pf := 𝐏𝐟) (cf := 𝐜𝐟) (hEf := hEf) (laws₀ := laws₀) (hML := hML) (hcol := hcol)
    (hmal := hmal) (hfam := hfam))

without_info_trees
set_option hygiene false in
/-- The domains of the texts are preserved by the operation. -/
local notation "𝔥𝔡" => (routeFam_hD X (hrd := hrd) (M := M)
    (Pf := 𝐏𝐟) (cf := 𝐜𝐟) (hEf := hEf) (laws₀ := laws₀) (hML := hML) (hcol := hcol)
    (hmal := hmal) (hfam := hfam))

without_info_trees
set_option hygiene false in
/-- The codes of the points of the domains of the texts lie in the domains of the entries. -/
local notation "𝔥𝔯𝔡" => (routeFam_hRD X (hrd := hrd) (M := M)
    (Pf := 𝐏𝐟) (cf := 𝐜𝐟) (hEf := hEf))

without_info_trees
set_option hygiene false in
/-- The word coordinates of the route are labels of the expansions of the word nodes. -/
local notation "𝔥𝔴𝔟" => (routeFam_hwb X (Pf := 𝐏𝐟) (wpf := 𝐰𝐩𝐟) (hwp := (fun _ => rfl)))

without_info_trees
set_option hygiene false in
/-- The word coordinates of the route at a node are distinct. -/
local notation "𝔥𝔴𝔫" => (routeFam_hwn X (Pf := 𝐏𝐟) (wpf := 𝐰𝐩𝐟) (hwp := (fun _ => rfl)))

without_info_trees
set_option hygiene false in
/-- Every coordinate of the closed expansion of a text is covered. -/
local notation "𝔥𝔠₀" => (routeFam_hcover₀ X (M := M)
    (Pf := 𝐏𝐟) (cf := 𝐜𝐟) (hEf := hEf) (wpf := 𝐰𝐩𝐟) (hwp := (fun _ => rfl)) (hML := hML))

without_info_trees
set_option hygiene false in
/-- Every coordinate of an expansion of a node of a text is covered at every lift. -/
local notation "𝔥𝔠𝔳" => (routeFam_hcover X (M := M) (Pf := 𝐏𝐟) (wpf := 𝐰𝐩𝐟) (hwp := (fun _ => rfl)) (hML :=
  hML))

without_info_trees
set_option hygiene false in
/-- The coupons of the lifts of the texts output by kind carry positions. -/
local notation "𝔥𝔠𝔭" => (routeFam_hcoup X (M := M) (un := 𝐮𝐧) (hun := 𝐡𝐮𝐧) (hunlo := 𝐡𝐮𝐧𝐥𝐨)
    (Pf := 𝐏𝐟) (cf := 𝐜𝐟) (hEf := hEf)
    (dflt := 𝔡𝔣) (hpos := hcount) (hco := hcoK) (hocc := 𝐨𝐜𝐜))

without_info_trees
/-- The facts of the walks at the leaves of the texts of the route. -/
local notation "𝐁" => (routeWitnessLeafFacts X p hpos TP ss rd S hrd hrL M couponOutL carries closeL leafFlag I
  couponOut cl tr trLabel Bm Tr NT states Dᵢ coreL e₀f psf hEf hst hd' hcup couponLettersT hcoT hcoL hA1 hact htabU
  forcedT lo tp tin tout capG Q natural keeps htrans hroot hO hQs hcore hsc hnat hunt hleaf)

without_info_trees
set_option hygiene false in
/-- The walks of the route at the inputs. -/
local notation "𝕎" => (routeWitnessWalks X p hpos TP ss rd S hrd hrL M hML hcol op hop couponOutL carries closeL
  leafFlag I couponOut cl tr trLabel Bm Tr NT states Dᵢ coreL e₀f psf hEf laws₀ hcount hfam hmal hcoK hst hc htm
  hsplit hlifts Xf hshapes hcapR hTin hanc hfree hd' hcup couponLettersT hcoT hcoL hA1 hact htabU forcedT lo tp tin
  tout capG Q natural keeps htrans hroot hO hQs hcore hsc hnat hunt hleaf)





without_info_trees
/-- The arity of the record of the text at a context. -/
local notation "𝔞𝔯" => fun x => textBlockArity 𝐂 (routePerm X) 𝐂₀ (routeTD_laws X (routeTyping X))
  (RecordCodeLegs.ofSlots (𝐂.datum 𝐟 𝐜) (le_refl _) (routeTD_laws X (routeTyping X))) 𝐗 (EvenDatumCore.routeWordsC
    (routeCutsOf X)) 𝐞
  (st x)
without_info_trees
/-- The cast of a context. -/
local notation "𝕔" x => (routeCast 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping
  X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _) (textLabelCode
    (𝐂.datum 𝐟 𝐜)) hrd hrL
  M 𝔱𝔰 𝐗 (SelAlg.explicit (routeTDatum X)) Finset.univ [] op hop couponOutL carries (isIslandC closeL) 𝔞𝔯 𝕎 harity x)
without_info_trees
/-- The selection algebras at the cast tuples of a context. -/
local notation "𝔸" x => (routeAL 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping X))
  𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _) (textLabelCode
    (𝐂.datum 𝐟 𝐜)) hrd hrL
  M 𝔱𝔰 𝐗 (SelAlg.explicit (routeTDatum X)) Finset.univ [] op hop couponOutL carries (isIslandC closeL) 𝔞𝔯 𝕎 harity x)
without_info_trees
/-- The output handles at the cast tuples of a context. -/
local notation "ℍ" x => (routeHoutL 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping
  X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _) (textLabelCode
    (𝐂.datum 𝐟 𝐜)) hrd hrL
  M 𝔱𝔰 𝐗 (SelAlg.explicit (routeTDatum X)) Finset.univ [] op hop couponOutL carries (isIslandC closeL) 𝔞𝔯 𝕎 harity x)
without_info_trees
/-- The oracle at the cast tuples of a context. -/
local notation "𝕆" x => (routeO 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞
  (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _) (textLabelCode (𝐂.datum
    𝐟 𝐜)) hrd hrL
  M 𝔱𝔰 𝐗 (SelAlg.explicit (routeTDatum X)) Finset.univ [] op hop couponOutL carries (isIslandC closeL) 𝔞𝔯 𝕎 harity x)
without_info_trees
/-- The domain at the cast tuples of a context. -/
local notation "𝔻" x => (RouteD 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞
  (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _) (textLabelCode (𝐂.datum
    𝐟 𝐜)) hrd hrL
  M 𝔱𝔰 𝐗 (SelAlg.explicit (routeTDatum X)) Finset.univ [] op hop couponOutL carries (isIslandC closeL) 𝔞𝔯 𝕎 harity x)

without_info_trees
set_option hygiene false in
/-- The domain of the fold of the support at the route, with its frame. -/
local notation "𝐆𝐓" => (RouteFoldDom (C := 𝐂) (f := 𝐟) (conj := 𝐜) (s := routePerm X)
  (laws := routeTD_laws X (routeTyping X)) (C₀ := 𝐂₀) (A := routeTwist X (routeTyping X)) (act := 𝔞)
  (readers := routeReaders X) (hreaders := routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X))
  (hq := le_refl _) (hrd := hrd) (hrL := hrL) (M := M) (τ := 𝔱𝔰) (X := 𝐗) (Asel := SelAlg.explicit (routeTDatum X))
  (Φ := Finset.univ) (words := []) (op := op) (hop := hop) (couponOutL := couponOutL) (carries := carries)
  (island := isIslandC closeL) (wsOf := EvenDatumCore.routeWordsC (routeCutsOf X)) (cOf := 𝐞) (st := st) (RW := 𝕎)
  (harity := harity) (bits := InputBits D))
without_info_trees
/-- The root at the cast tuples of a context. -/
local notation "ℝ" x => (routeWalkRoot 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X
  (routeTyping X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _)
    (textLabelCode (𝐂.datum 𝐟 𝐜)) hrd
  hrL M 𝔱𝔰 𝐗 (SelAlg.explicit (routeTDatum X)) Finset.univ [] op hop couponOutL carries (isIslandC closeL) 𝔞𝔯 𝕎 harity
      x)
without_info_trees
/-- The visible classes of the reached pairs of the route. -/
local notation "𝒱" => (routeLoopCaps 𝐂 𝐂₀ 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) (routeTwist X (routeTyping
  X)) 𝔪 𝔥𝔄₁ 𝔣₀ 𝔣₁).visibleReached (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) M
    𝔥𝔄 𝔥𝔗 (routeWordTotalLines X M hML hcol hrow)
without_info_trees
/-- The top label of the root at a tuple of the record. -/
local notation "𝕥" => fun x a => topCL (textLabelCode (𝐂.datum 𝐟 𝐜)) 𝔞 (𝕎 x).inProgram (𝕎 x).outP (𝕎 x).c
  (List.ofFn ((𝕎 x).cz ((𝕔 x) a))) 1
without_info_trees
/-- The third segment of the labels: the legs, the last letters and the directions. -/
local notation "𝔽" => (Lg.append (Ls.append Dg))

without_info_trees
/-- The labels of the three segments with the root. -/
local notation "𝕃𝔸𝔹" => fun x => labelsLab W K ((𝔽).append (rootSegment (le_refl _) hqr topP 𝕥 htop dfl)) x

without_info_trees
/-- The fibres of the readings of the labels of the three segments with the root. -/
local notation "𝔽𝕀𝔹" => fun x => fibreDefs id (labelsRds W K ((𝔽).append (rootSegment (le_refl _) hqr topP 𝕥 htop dfl))
  x)

without_info_trees
/-- The environment of the fold at a context, as a program. -/
local notation "𝔼" => (routeWalkEnvP Tb LB Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C)) dE (routeLiftedU 𝐂 𝐟
  𝐜 (routePerm X) 𝐂₀) act_e
  (InputBits D) envInP 𝐗 letterP letter_run codeE code₀)

without_info_trees
/-- The environments of the fold. -/
local notation "𝔈" => (WEnvL Tb Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C)) dE)

without_info_trees
/-- The encoding of the environments of the fold. -/
local notation "𝔈𝔅" => (wenvLBits Tb LB Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C)) dE)

without_info_trees
/-- The offsets of the word nodes at the tokens. -/
local notation "𝕆𝔽" => (EvenProg.envOffProgram Tb LB Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C)) dE)

without_info_trees
/-- The environment of the fold at a context paired with the context. -/
local notation "𝔼𝔓" => (pairEnvProgram (InputBits D) 𝔈𝔅 𝔼)

without_info_trees
/-- The paired environments of the fold. -/
local notation "𝔈𝔓" => (Input D) × 𝔈

without_info_trees
/-- The encoding of the paired environments of the fold. -/
local notation "𝔈𝔓𝔅" => (prodBitEncoding (InputBits D) 𝔈𝔅)

without_info_trees
/-- The offsets of the word nodes read on the paired environment. -/
local notation "𝕆𝔓" => (pairProgProgram (InputBits D) 𝔈𝔅 𝕆𝔽)


/-- **The facts of the final state of a walk of the route** (Lemmas 14.23, 14.34 and 14.37): terminal, with its probes
within its program, typed, with the owner labels and the label components of its table pieces, its shapes, pure caps
and cups off the rails, a straight-line program of its keys, and its starts and reads lists. -/
structure RouteFamStates (p : MacroState) (S : KeySLP) (ss : List CEnd) (rd : ℕ → ℕ → List (ℕ × ℕ)) : Prop where
  hT : TerminalState (routeTable X (routeTyping X)) p
  hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length
  typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X)
  hlabels : OwnerLabels LO TS p
  hLC : LabelComponents (routeTable X (routeTyping X)) LO TS p
  hshp : routeShapes X p
  hcaps : PureCapsAt (routeRail X) p
  hcups : CupsOffAt (routeRail X) p
  hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S
  hss : StartsList (routeTableSide X).NT (routeDeco X p) (routeRail X) LO TS (respellState p) ss
  hrd : ReadsList (routeTableSide X).NT (routeDeco X p) (respellState p) rd

/-- **The reading of the decorations of a walk of the route keeps its starts at dual letters** (the diagonal rule
after Lemma 12.1; `dualStarts_tdReading` at the reading of the start marks, `marksReading_start_dualAt`). -/
theorem routeFamD₀_dualStarts (p : Input D → MacroState) (hpos : ∀ a, 0 < (routeRd X).readerCount a) (ξ : Input D)
    (Y : List (Fin (textLabelCount (routeTDatum X)))) (vals : ℕ → (routeTDatum X).Perms) (Pd : DecoProgram)
    (act : Equiv.Perm (ClassVariant D DL DR C) → (routeTDatum X).Perms → (routeTDatum X).Perms)
    (κ : ℕ → Equiv.Perm (ClassVariant D DL DR C)) :
    DualStarts (tdReading (routeFamD₀ X p hpos ξ Y) (routeTD X (routeTyping X)).lo (routeUntyped X (routeTyping X))
      (routeUntyped_readerCount X (routeTyping X) 𝐟 𝐜) vals Pd act κ) :=
  dualStarts_tdReading _ _ _ _ vals Pd act κ dualAt dualAt (fun y => (routeTD X (routeTyping X)).lo_dual y)
    (fun y => by rw [(routeTD X (routeTyping X)).lo_dual y]; exact ((routeTD X (routeTyping X)).letterSort_dual _).symm)
    (routeUntyped_dualAt X (routeTyping X))
    (marksReading_start_dualAt _ _ (routeFamSlot0_val X hpos) _ _ _ dualAt
      fun a => ((routeDatumAt X (routeTyping X)).letterSort_dual a).symm)

/-- **The facts of the walks at the leaves of the texts of the route** (`routeWalkLeafFacts` at the walk of every
input, the handle read at the oracle of the base, the strip condition at the word program of the walk). -/
def routeWitnessLeafFacts
    (p : Input D → MacroState)
    (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (TP : Input D → TablePieces LO TS)
    (ss : Input D → List CEnd)
    (rd : Input D → ℕ → ℕ → List (ℕ × ℕ))
    (S : Input D → KeySLP)
    (hrd : ∀ a, (routeTDatum X).readerCount a ≤ textLabelCount (routeTDatum X))
    (hrL : ∀ a, routeReaders X a ≤ textLabelCount (routeTDatum X))
    (M : MoritaLines (routeTDatum X) (routeTD_laws X (routeTyping X)))
    (couponOutL : Equiv.Perm (ClassVariant D DL DR C) → Fin ((𝐂₀).datum 𝐟 𝐜).signature.coupons →
      (routeTDatum X).Perms → TSel (routeReaders X) → TSel (routeReaders X))
    (carries : Fin ((𝐂₀).datum 𝐟 𝐜).signature.coupons → Bool)
    (closeL : ℕ → Bool)
    (leafFlag : ℕ → Bool)
    (I : (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).CouponImage (routeMat 𝐂₀ 𝐟 𝐜))
    (couponOut : Fin (𝐂.datum 𝐟 𝐜).signature.coupons → (𝐂.datum 𝐟 𝐜).Perms → SelWord (𝐂.datum 𝐟 𝐜) →
    SelWord (𝐂.datum 𝐟 𝐜))
    (cl : ℕ → Fin (𝐂.datum 𝐟 𝐜).letters)
    (tr : Letter → ℕ → ℕ)
    (trLabel : ℕ)
    (Bm : Equiv.Perm (ClassVariant D DL DR C) → Matrix (𝐂.datum 𝐟 𝐜).Reg (𝐂.datum 𝐟 𝐜).Reg (routeLetters X).K.K)
    (Tr : ReplayTable (routeLetters X).K.K)
    (NT : NodeTables (𝐂₀.datum 𝐟 𝐜).signature)
    (states : Set MacroState)
    (Dᵢ : RouteIslandC 𝐂₀ 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) Bm M (routeRail X) (routeTableSide
      X).table Tr NT states)
    (coreL : ℕ → Bool)
    (e₀f : (Input D) → OExpr (𝐂₀.datum 𝐟 𝐜).signature [] [])
    (psf : (Input D) → List ℕ)
    (hEf : ∀ ξ, CExpr.expandVars 𝐗 (eraseDecorated (𝐏𝐟 ξ)) (𝐜𝐟 ξ) = some (⟨[], [], e₀f ξ⟩, psf ξ))
    (hst : ∀ ξ, RouteFamStates X (p ξ) (S ξ) (ss ξ) (rd ξ))
    (hd' : ∀ a, 𝐥𝐨𝐓 (dualLetter a) = (𝐂.datum 𝐟 𝐜).dual (𝐥𝐨𝐓 a))
    (hcup : ∀ ρ a, I.coupon ρ (datumCup (𝐂₀.datum 𝐟 𝐜) (𝐂₀.lo a)) = datumCup (𝐂.datum 𝐟 𝐜) (𝐥𝐨𝐓 (𝐭𝐥 a ρ)))
    (couponLettersT : ∀ k g (su : SelWord (𝐂.datum 𝐟 𝐜)), su.letters = (𝐂.datum 𝐟 𝐜).signature.input k →
      (couponOut k g su).letters = (𝐂.datum 𝐟 𝐜).signature.output k)
    (hcoT : ∀ ρ k g (tu : TSel (routeReaders X)), TSel.letters tu = (𝐂₀.datum 𝐟 𝐜).signature.input k →
      couponOut (I.coupon ρ k) g
          ((TT).selWord (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) tu (leftLift
            (TT).σ ((𝐂₀.datum 𝐟 𝐜).signature.input k) ρ)) =
        (TT).selWord (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (couponOutL ρ k
          g tu) (leftLift (TT).σ ((𝐂₀.datum 𝐟 𝐜).signature.output k) ρ))
    (hcoL : ∀ ρ k g (tu : TSel (routeReaders X)), TSel.letters tu = (𝐂₀.datum 𝐟 𝐜).signature.input k →
      TSel.letters (couponOutL ρ k g tu) = (𝐂₀.datum 𝐟 𝐜).signature.output k)
    (hA1 : (routeTwist X (routeTyping X)) 1 = 1)
    (hact : ∀ g, 𝔞 1 g = g)
    (htabU : ∀ l u v e, (routeTableSide X).table l u v = some e → Expr.Untwisted (TT).σ e)
    (forcedT : ∀ l, l ≠ trLabel → ∀ (u v : Word) (e : OExpr (𝐂₀.datum 𝐟 𝐜).signature (u.map 𝐂₀.lo) (v.map 𝐂₀.lo)),
      (routeTableSide X).table l u v = some e → ∀ (ρ : Equiv.Perm (ClassVariant D DL DR C)) (hU : Expr.Untwisted (TT).σ
        e),
        ForcedR (𝐂.datum 𝐟 𝐜) (routeTD_laws X (routeTyping X)) (LiftedLetters.typedImage I ρ e hU))
    (lo : ℕ → Letter → Fin (𝐂.datum 𝐟 𝐜).letters)
    (tp : Letter → ℕ → Fin (𝐂.datum 𝐟 𝐜).signature.coupons)
    (tin : ∀ x N, (𝐂.datum 𝐟 𝐜).signature.input (tp x N) = [lo N x, cl N])
    (tout : ∀ x N, (𝐂.datum 𝐟 𝐜).signature.output (tp x N) = [cl (tr x N), lo N x])
    (capG : ∀ (N : ℕ) (y : Letter), OExpr (𝐂.datum 𝐟 𝐜).signature [lo N y, lo (tr y N) (dualLetter y)] [])
    (Q : Letter → Prop)
    (natural : ∀ x, Q x → ∀ N, (𝐂.datum 𝐟 𝐜).NaturalCoupon (routeTD_laws X (routeTyping X)) (tp x N))
    (keeps : TransportKeepsS couponOut lo cl tp)
    (htrans : ∀ ξ, ∀ (a b : ℕ × Bool)
      (e : OExpr (𝐂₀.datum 𝐟 𝐜).signature ((portWordAt (eraseDecorated (𝐏𝐟 ξ)) a).map 𝐂₀.lo)
        ((portWordAt (eraseDecorated (𝐏𝐟 ξ)) b).map 𝐂₀.lo)),
      (routeTableSide X).table trLabel (portWordAt (eraseDecorated (𝐏𝐟 ξ)) a) (portWordAt (eraseDecorated (𝐏𝐟 ξ)) b) =
        some e →
      ∀ (ρ : Equiv.Perm (ClassVariant D DL DR C)) (hU : Expr.Untwisted (TT).σ e) (i : ℕ) (fb : Bool),
        pw (eraseDecorated PTX) i (!fb) =
          typedWordAt TT 𝐂₀.lo 𝐭𝐥 (portWordAt (eraseDecorated (𝐏𝐟 ξ)) a)
            (leftLift (TT).σ ((portWordAt (eraseDecorated (𝐏𝐟 ξ)) a).map 𝐂₀.lo) ρ) →
        TransportNodeT (R := 𝐂.datum 𝐟 𝐜) 𝐥𝐨𝐓 hd' PTX lo cl tr tp tin tout capG Q i (!fb)
          ⟨_, _, LiftedLetters.typedImage I ρ e hU⟩)
    (hroot : ∀ ξ, ∀ Y, (RDX Y) → ∃ (e₀ : OExpr (𝐂₀.datum 𝐟 𝐜).signature [] []) (ps : List ℕ),
      CExpr.expandVars XE (eraseDecorated (𝐏𝐟 ξ)) (𝐜𝐟 ξ) = some (⟨[], [], e₀⟩, ps) ∧
      ∃ ℓ : Expr.Labels (𝐂.datum 𝐟 𝐜).Perms (routeReaders X) e₀,
        (𝐂.datum 𝐟 𝐜).LiftConsistentNode (routeTD_laws X (routeTyping X)) (TT).dim (TT).σ ((TT).passage (routeTD_laws X
          (routeTyping X))) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
          1 e₀ ℓ ∧ Agrees (textLabelCode (routeTDatum X)) hrL e₀ ℓ ps Y ∧
        Agrees (textLabelCode (routeTDatum X)) hrL e₀ ℓ (wordCoords (eraseDecorated (𝐏𝐟 ξ)) XE (𝐰𝐩𝐟 ξ) (𝐜𝐟 ξ))
          (oracleTurns hrd (decoAlg PTX (DTX Y)) (ORX Y) (𝐜𝐟 ξ) 0))
    (hO : ∀ ξ, ∀ Y, (RDX Y) → RouteOracleTyped (R₀ := 𝐂₀.datum 𝐟 𝐜) TT PTX (DTX Y) 𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟)
      (conj := 𝐜)) (routeRail X) (routeTableSide X).table
      (eraseDecorated (𝐏𝐟 ξ)) trLabel 𝐥𝐨𝐓 𝐭𝐥 (ORX Y) ((𝐈𝐫 ξ) Y) 1 (𝐜𝐟 ξ) 0)
    (hQs : ∀ ξ, ∀ Y, (RDX Y) → RouteStripFits Dᵢ (eraseDecorated (𝐏𝐟 ξ)) trLabel PTX (DTX Y) (ORX Y) (𝐂₀.lo_dual_datum
      (f := 𝐟) (conj := 𝐜)) (𝐜𝐟 ξ))
    (hcore : ∀ ξ, CExpr.CoreTablesIn coreL (isIslandC closeL) (𝐜𝐟 ξ))
    (hsc : ∀ l, Dᵢ.stripL l = true → coreL l = true)
    (hnat : ∀ ξ, ∀ g : CExpr (𝐂₀.datum 𝐟 𝐜).signature, IsLeafC g → (∀ k, g ≠ .occ k) →
      ∀ {E : Σ u v, OExpr (𝐂₀.datum 𝐟 𝐜).signature u v} {ps' : List ℕ},
      CExpr.expandVars XE (eraseDecorated (𝐏𝐟 ξ)) g = some (E, ps') →
        CouponsAll (NaturalAll TT (routeTwist X (routeTyping X)) (routeTD_laws X (routeTyping X)) (routeMat 𝐂₀ 𝐟 𝐜))
          E.2.2)
    (hunt : ∀ ξ, ∀ g : CExpr (𝐂₀.datum 𝐟 𝐜).signature, IsLeafC g → (∀ k, g ≠ .occ k) →
      ∀ {E : Σ u v, OExpr (𝐂₀.datum 𝐟 𝐜).signature u v} {ps' : List ℕ},
      CExpr.expandVars XE (eraseDecorated (𝐏𝐟 ξ)) g = some (E, ps') → Expr.Untwisted (TT).σ E.2.2)
    (hleaf : ∀ ξ, ∀ g : CExpr (𝐂₀.datum 𝐟 𝐜).signature, RouteWalkNode carries (isIslandC closeL) (𝐜𝐟 ξ) g →
      IsEvalLeaf carries (isIslandC closeL) g → ∀ {E : Σ u v, OExpr (𝐂₀.datum 𝐟 𝐜).signature u v} {qs : List ℕ},
      CExpr.expandVars XE (eraseDecorated (𝐏𝐟 ξ)) g = some (E, qs) →
        (TT).KeepsSelL (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) couponOutL
          (routeTD_laws X (routeTyping X)) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) 𝔞 E.2.2 ∧
          (∀ a ∈ E.1, ∀ l, M.isLine ((TT).lo l a)) ∧ ∀ a ∈ E.2.1, ∀ l, M.isLine ((TT).lo l a)) :
    ∀ ξ, RouteWalkLeafFacts 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞
      (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X))
      hrd hrL M 𝐗 couponOutL carries (isIslandC closeL) 𝐭𝐥 𝐥𝐨𝐓 𝐮𝐧 𝐡𝐮𝐧 𝐡𝐮𝐧𝐥𝐨 (routeActsOnSortsR X) 𝐡𝐜𝐔 𝐡𝐫₀
      (routeSlotTwistR X) (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐦𝐤𝐟 ξ) (𝐓𝐦𝐟 ξ) (𝐖𝐬𝐟 ξ) (𝐖𝐨𝐟 ξ) (𝐰𝐩𝐟 ξ) (𝐃₀𝐟 ξ) 𝐡𝐥𝐨 𝐡𝐝𝐮 𝐡𝐦𝐚
      (fun Y => rwHO 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
        (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) 𝐗 𝐭𝐥 𝐥𝐨𝐓 𝐮𝐧
        𝐡𝐮𝐧 𝐡𝐮𝐧𝐥𝐨 (routeActsOnSortsR X) 𝐡𝐜𝐔 (routeSlotTwistR X) (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐦𝐤𝐟 ξ) (𝐖𝐬𝐟 ξ) (𝐃₀𝐟 ξ) 𝐡𝐥𝐨 𝐡𝐝𝐮 𝐡𝐦𝐚 Y
        (𝐇𝐨𝐮𝐭 ξ Y)) (𝐐𝐰 ξ) :=
  fun ξ => routeWalkLeafFacts (C := 𝐂) (f := 𝐟) (conj := 𝐜) (s := routePerm X) (laws :=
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

/-- **The walks of the route at the inputs** (`routeWalkFam` at the programs, expressions and readings of the
walks of the family of contexts, with the facts at the leaves of `routeWitnessLeafFacts`). -/
def routeWitnessWalks
    (p : Input D → MacroState)
    (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (TP : Input D → TablePieces LO TS)
    (ss : Input D → List CEnd)
    (rd : Input D → ℕ → ℕ → List (ℕ × ℕ))
    (S : Input D → KeySLP)
    (hrd : ∀ a, (routeTDatum X).readerCount a ≤ textLabelCount (routeTDatum X))
    (hrL : ∀ a, routeReaders X a ≤ textLabelCount (routeTDatum X))
    (M : MoritaLines (routeTDatum X) (routeTD_laws X (routeTyping X)))
    (hML : M.isLine = EvenDatumCore.nameIsLine (typedNameCarriers
      (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X)
      (routeLabelledName X (routeTyping X))))
    (hcol : ∀ x, M.isLine x → ∀ i c, ∃ b, 0 < M.mult x i b c)
    (op : Fin (routeTDatum X).slotWidth → Fin (routeTDatum X).slotWidth → Fin (routeTDatum X).slotWidth →
      Fin (routeTDatum X).slotWidth)
    (hop : TwistOperation ((routeTDatum X).sortFrame (le_refl _) Finset.univ) op)
    (couponOutL : Equiv.Perm (ClassVariant D DL DR C) → Fin ((𝐂₀).datum 𝐟 𝐜).signature.coupons →
      (routeTDatum X).Perms → TSel (routeReaders X) → TSel (routeReaders X))
    (carries : Fin ((𝐂₀).datum 𝐟 𝐜).signature.coupons → Bool)
    (closeL : ℕ → Bool)
    (leafFlag : ℕ → Bool)
    (I : (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).CouponImage (routeMat 𝐂₀ 𝐟 𝐜))
    (couponOut : Fin (𝐂.datum 𝐟 𝐜).signature.coupons → (𝐂.datum 𝐟 𝐜).Perms → SelWord (𝐂.datum 𝐟 𝐜) →
    SelWord (𝐂.datum 𝐟 𝐜))
    (cl : ℕ → Fin (𝐂.datum 𝐟 𝐜).letters)
    (tr : Letter → ℕ → ℕ)
    (trLabel : ℕ)
    (Bm : Equiv.Perm (ClassVariant D DL DR C) → Matrix (𝐂.datum 𝐟 𝐜).Reg (𝐂.datum 𝐟 𝐜).Reg (routeLetters X).K.K)
    (Tr : ReplayTable (routeLetters X).K.K)
    (NT : NodeTables (𝐂₀.datum 𝐟 𝐜).signature)
    (states : Set MacroState)
    (Dᵢ : RouteIslandC 𝐂₀ 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) Bm M (routeRail X) (routeTableSide
      X).table Tr NT states)
    (coreL : ℕ → Bool)
    (e₀f : (Input D) → OExpr (𝐂₀.datum 𝐟 𝐜).signature [] [])
    (psf : (Input D) → List ℕ)
    (hEf : ∀ ξ, CExpr.expandVars 𝐗 (eraseDecorated (𝐏𝐟 ξ)) (𝐜𝐟 ξ) = some (⟨[], [], e₀f ξ⟩, psf ξ))
    (laws₀ : ((𝐂₀).datum 𝐟 𝐜).Laws)
    (hcount : ∀ x, 0 < (routeTDatum X).readerCount x)
    (hfam : ∀ m (F : (Fin m → Fin (routeTDatum X).slotWidth) → (routeLetters X).K.K),
      F ∈ (twPlanarFamily (routeCodeLegs X) (routeTwist X (routeTyping X)) 𝔞).functions m →
        PreservesRelation op (fun a => F a ≠ 0))
    (hmal : IsMalTsev op)
    (hcoK : couponOutL = couponOutLOf (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (routeReaders X)
      (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) 𝐮𝐧 𝐡𝐮𝐧
      (routeCouponImage (routeTypedCouponsOf X (routeTyping X)) 𝔪 𝔣₀ 𝔣₁ (RingHom.id _) (fun _ => rfl))
      (kindCouponOut (routeTDatum X) hcount))
    (hst : ∀ ξ, RouteFamStates X (p ξ) (S ξ) (ss ξ) (rd ξ))
    (hc : ∀ ξ, (routeDecoExpr X (p ξ)).PortsMoved (routeDecoWords X (p ξ)) (eraseDecorated ((𝐏𝐟 ξ)))
      fun q => (KeyRuns.phiOf PHI[p ξ, S ξ] q.1, q.2))
    (htm : ∀ ξ, TypedMergedL (routeSlotTwistR X) (pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul (CR
      ξ).build.words
        (liftLeaf (routeTL X) (textLabelCode (routeTDatum X)) (EvenProg.outPC (routeTL X) (routeEx X) (eraseDecorated
          ((𝐏𝐟 ξ))))
          ((𝐜𝐟 ξ)) 𝐲₀))
      (routeEx X).letterOf (𝐬𝐭𝐚 ξ) ((𝐏𝐟 ξ)) (routeRail X)
      (compactTurns (CR ξ).build (PCW[p ξ, S ξ]).length)
      (fun o => ((moveOrigins PHI[p ξ, S ξ] (routeOriginTable X (p ξ) hpos)).lookup o).getD [])
      (slotLiftsC (routeTL X) (routeEx X) (eraseDecorated ((𝐏𝐟 ξ)))
        (turnCoords (routeEx X) (routeLetterCup X) (eraseDecorated ((𝐏𝐟 ξ))))
        (EvenProg.outPC (routeTL X) (routeEx X) (eraseDecorated ((𝐏𝐟 ξ)))) 1 ((𝐜𝐟 ξ)))
      ((𝐜𝐟 ξ)))
    (hsplit : ∀ ξ, WordNodesFit (routeTL X) (routeEx X) (eraseDecorated ((𝐏𝐟 ξ))) (fun _ J off =>
      ((wordKinds (routeStripL X) (routeTable X (routeTyping X)).transportLabel J).getD 0 0 ≠ 0 →
        PathTerm ((((routeFamMerged X p hpos TP ss rd S ξ)).1.lookup off).getD (.lit []))) ∧
      ((wordKinds (routeStripL X) (routeTable X (routeTyping X)).transportLabel J).getD 0 0 = 1 ∨ (wordKinds
        (routeStripL X) (routeTable X (routeTyping X)).transportLabel J).getD 0 0 = 2 →
        2 * ((((((routeFamMerged X p hpos TP ss rd S ξ)).1.lookup off).getD (.lit [])).refs.take
          (midRefs ((𝐏𝐟 ξ)).len
            ((((routeFamMerged X p hpos TP ss rd S ξ)).1.lookup off).getD (.lit [])))).map
          fun r => ((𝐏𝐟 ξ)).len r.1).sum =
        (((((routeFamMerged X p hpos TP ss rd S ξ)).1.lookup off).getD (.lit [])).refs.map
          fun r => ((𝐏𝐟 ξ)).len r.1).sum)) 1 ((𝐜𝐟 ξ)) 0)
    (hlifts : ∀ ξ, WordNodesFit (routeTL X) (routeEx X) (eraseDecorated ((𝐏𝐟 ξ))) (fun ρ J off =>
      ∀ q, J = .cup q ∨ J = .cap q →
      (nodeSlotLifts (routeTL X) (routeEx X) (eraseDecorated ((𝐏𝐟 ξ)))
          (turnCoords (routeEx X) (routeLetterCup X) (eraseDecorated ((𝐏𝐟 ξ)))) ρ J).take
          (decoSelLetters (routeEx X).letterOf ((𝐏𝐟 ξ))
            (normAt ((𝐏𝐟 ξ)).len ((wordKinds (routeStripL X) (routeTable X (routeTyping X)).transportLabel ((𝐜𝐟
              ξ))).getD off 0)
              ((((routeFamMerged X p hpos TP ss rd S ξ)).1.lookup off).getD (.lit [])))).length =
        runLifts (leftLift (routeTL X).σ (outLettersC (routeEx X) (eraseDecorated ((𝐏𝐟 ξ))) J) ρ)
          ((decoSelLetters (routeEx X).letterOf ((𝐏𝐟 ξ))
            (normAt ((𝐏𝐟 ξ)).len ((wordKinds (routeStripL X) (routeTable X (routeTyping X)).transportLabel ((𝐜𝐟
              ξ))).getD off 0)
              ((((routeFamMerged X p hpos TP ss rd S ξ)).1.lookup off).getD (.lit [])))).map (routeTL X).σ)) 1
      ((𝐜𝐟 ξ)) 0)
    (Xf : Input D → (routeTable X (routeTyping X)).FoldedExtraction)
    (hshapes : ∀ ξ, RouteOwnerShapes (routeTable X (routeTyping X)) (Xf ξ) (routeTableSide X).NT.listOne
      (routeTableSide X).NT.decoder (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
      (routeRail X) (routeTable X (routeTyping X)).transportLabel (p ξ))
    (hcapR : ∀ ξ, ∀ v ∈ (respellState (p ξ)).1.2.2, ∀ r, v.1 = .inr r →
      RecipeCapsRead ((routeDeco X (p ξ)).words (respellState (p ξ))) ((routeDeco X (p ξ)).raOf (respellState (p ξ)))
        (routeRail X)
        (routeEx X) (routeLetterCup X) r)
    (hTin : ∀ ξ, ∀ v ∈ (respellState (p ξ)).1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r,
      (routeTableSide X).NT.listOne c.1 = true → ∀ j s,
      ((routeDeco X (p ξ)).segsAt (respellState (p ξ)) ((routeDeco X (p ξ)).raOf (respellState (p ξ)) c.2.1))[j]? =
        some s →
      segInFresh (routeTableSide X).NT ((routeDeco X (p ξ)).segsAt (respellState (p ξ))) c.1
        ((routeDeco X (p ξ)).raOf (respellState (p ξ)) c.2.1) ((routeDeco X (p ξ)).raOf (respellState (p ξ)) c.2.2) j =
          true →
      s.2.2.1 = false → ∀ leaf fr : ℕ → (routeRd X).Perms,
        ((routeDeco X (p ξ)).memOf (respellState (p ξ)) v s).eval leaf fr = 1)
    (hanc : ∀ {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {p₁ : MacroState}
      {lab : ℕ → List LabelSeg} {r : Recipe}, r.addresses.Nodup → r.TablesOnce p₁.1.1 listOne tsrc →
      r.Typed p₁.1.1 → r.LabelTyped lab p₁.1.1 listOne tsrc → Expr.TablesContinue p₁.1.1 listOne tsrc r →
      (∀ a, rail (dualLetter a) = rail a) → ∀ {e : (ℕ × ℕ) × Bool}, e.1 ∈ Expr.positions p₁.1.1 r →
      rail (Expr.letterOf p₁.1.1 e.1) = false →
      Expr.CutFree p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1 listOne tsrc rail r) r
          (Expr.anchorOf p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1 listOne tsrc rail r) lab r e) ∧
        Expr.CutLinked p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1 listOne tsrc rail r) r
          (Expr.anchorOf p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1 listOne tsrc rail r) lab r e) e ∧
        (Expr.anchorOf p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1 listOne tsrc rail r) lab r e).1 ∈
          Expr.positions p₁.1.1 r ∧
        ((Expr.anchorOf p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1 listOne tsrc rail r) lab r e ∈
              Expr.tgtEnds p₁.1.1 r ∧
            Expr.endOut lab (Expr.anchorOf p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1 listOne tsrc rail r) lab r e) =
              false) ∨
          Expr.FreeEnd p₁.1.1 listOne tsrc lab r
            (Expr.anchorOf p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1 listOne tsrc rail r) lab r e) ∨
          ∃ x ∈ Expr.circleCutsOf p₁.1.1 listOne tsrc rail r,
            Expr.anchorOf p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1 listOne tsrc rail r) lab r e = (x, false)))
    (hfree : ∀ {p₁ : MacroState}, TerminalState (routeTable X (routeTyping X)) p₁ →
      p₁.RouteTyped (routeTable X (routeTyping X)) (routeTyping X) →
      ∀ {v : MacroVertex}, v ∈ (respellState p₁).1.2.2 → ∀ {r : Recipe}, v.1 = .inr r →
      ∀ {ws : WordProgram} {ra : ℕ → ℕ} {cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)}
        {segs : ℕ → List (ℕ × Bool × Bool × ℕ)} {cw cv : ℕ → List AccTerm} {P : DecoProgram}
        {Xc : CompressedExpansion ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K)).signature}
        {letterCup : ∀ a : Letter, OExpr ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K)).signature [] [Xc.letterOf a, Xc.letterOf (dualLetter a)]}
        {carries : Fin ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K)).signature.coupons → Bool}
        {tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc}
        {tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)}
        {tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel ((routeDatumAt X (routeTyping X)).datum
          (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)) AccTerm)}
        {TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel ((routeDatumAt X (routeTyping X)).datum
          (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)) AccTerm) → Prop}
        {chartL : ℕ → Bool} {lab : ℕ → List LabelSeg},
        OwnerStartFacts (routeTableSide X).NT ws ra cutsAt segs cw cv P Xc letterCup carries tabOrig tabSteps tabV
          (routeRail X) TableOK (respellState p₁).1.1 (routeTableSide X).NT.listOne
          (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) chartL lab r →
        r.OccEmpty (respellState p₁).1.1 (routeTableSide X).NT.listOne →
        ∀ {s : (ℕ × ℕ) × Bool}, Expr.FreeEnd (respellState p₁).1.1 (routeTableSide X).NT.listOne
          (letterSrcAt (routeTable X (routeTyping X)).transportLabel
            (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) lab r s →
        routeRail X (Expr.letterOf (respellState p₁).1.1 s.1) = false →
        Expr.AnchorEnd (respellState p₁).1.1 (routeTableSide X).NT.listOne
          (routeTable X (routeTyping X)).transportLabel r s)
    (hd' : ∀ a, 𝐥𝐨𝐓 (dualLetter a) = (𝐂.datum 𝐟 𝐜).dual (𝐥𝐨𝐓 a))
    (hcup : ∀ ρ a, I.coupon ρ (datumCup (𝐂₀.datum 𝐟 𝐜) (𝐂₀.lo a)) = datumCup (𝐂.datum 𝐟 𝐜) (𝐥𝐨𝐓 (𝐭𝐥 a ρ)))
    (couponLettersT : ∀ k g (su : SelWord (𝐂.datum 𝐟 𝐜)), su.letters = (𝐂.datum 𝐟 𝐜).signature.input k →
      (couponOut k g su).letters = (𝐂.datum 𝐟 𝐜).signature.output k)
    (hcoT : ∀ ρ k g (tu : TSel (routeReaders X)), TSel.letters tu = (𝐂₀.datum 𝐟 𝐜).signature.input k →
      couponOut (I.coupon ρ k) g
          ((TT).selWord (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) tu (leftLift
            (TT).σ ((𝐂₀.datum 𝐟 𝐜).signature.input k) ρ)) =
        (TT).selWord (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (couponOutL ρ k
          g tu) (leftLift (TT).σ ((𝐂₀.datum 𝐟 𝐜).signature.output k) ρ))
    (hcoL : ∀ ρ k g (tu : TSel (routeReaders X)), TSel.letters tu = (𝐂₀.datum 𝐟 𝐜).signature.input k →
      TSel.letters (couponOutL ρ k g tu) = (𝐂₀.datum 𝐟 𝐜).signature.output k)
    (hA1 : (routeTwist X (routeTyping X)) 1 = 1)
    (hact : ∀ g, 𝔞 1 g = g)
    (htabU : ∀ l u v e, (routeTableSide X).table l u v = some e → Expr.Untwisted (TT).σ e)
    (forcedT : ∀ l, l ≠ trLabel → ∀ (u v : Word) (e : OExpr (𝐂₀.datum 𝐟 𝐜).signature (u.map 𝐂₀.lo) (v.map 𝐂₀.lo)),
      (routeTableSide X).table l u v = some e → ∀ (ρ : Equiv.Perm (ClassVariant D DL DR C)) (hU : Expr.Untwisted (TT).σ
        e),
        ForcedR (𝐂.datum 𝐟 𝐜) (routeTD_laws X (routeTyping X)) (LiftedLetters.typedImage I ρ e hU))
    (lo : ℕ → Letter → Fin (𝐂.datum 𝐟 𝐜).letters)
    (tp : Letter → ℕ → Fin (𝐂.datum 𝐟 𝐜).signature.coupons)
    (tin : ∀ x N, (𝐂.datum 𝐟 𝐜).signature.input (tp x N) = [lo N x, cl N])
    (tout : ∀ x N, (𝐂.datum 𝐟 𝐜).signature.output (tp x N) = [cl (tr x N), lo N x])
    (capG : ∀ (N : ℕ) (y : Letter), OExpr (𝐂.datum 𝐟 𝐜).signature [lo N y, lo (tr y N) (dualLetter y)] [])
    (Q : Letter → Prop)
    (natural : ∀ x, Q x → ∀ N, (𝐂.datum 𝐟 𝐜).NaturalCoupon (routeTD_laws X (routeTyping X)) (tp x N))
    (keeps : TransportKeepsS couponOut lo cl tp)
    (htrans : ∀ ξ, ∀ (a b : ℕ × Bool)
      (e : OExpr (𝐂₀.datum 𝐟 𝐜).signature ((portWordAt (eraseDecorated (𝐏𝐟 ξ)) a).map 𝐂₀.lo)
        ((portWordAt (eraseDecorated (𝐏𝐟 ξ)) b).map 𝐂₀.lo)),
      (routeTableSide X).table trLabel (portWordAt (eraseDecorated (𝐏𝐟 ξ)) a) (portWordAt (eraseDecorated (𝐏𝐟 ξ)) b) =
        some e →
      ∀ (ρ : Equiv.Perm (ClassVariant D DL DR C)) (hU : Expr.Untwisted (TT).σ e) (i : ℕ) (fb : Bool),
        pw (eraseDecorated PTX) i (!fb) =
          typedWordAt TT 𝐂₀.lo 𝐭𝐥 (portWordAt (eraseDecorated (𝐏𝐟 ξ)) a)
            (leftLift (TT).σ ((portWordAt (eraseDecorated (𝐏𝐟 ξ)) a).map 𝐂₀.lo) ρ) →
        TransportNodeT (R := 𝐂.datum 𝐟 𝐜) 𝐥𝐨𝐓 hd' PTX lo cl tr tp tin tout capG Q i (!fb)
          ⟨_, _, LiftedLetters.typedImage I ρ e hU⟩)
    (hroot : ∀ ξ, ∀ Y, (RDX Y) → ∃ (e₀ : OExpr (𝐂₀.datum 𝐟 𝐜).signature [] []) (ps : List ℕ),
      CExpr.expandVars XE (eraseDecorated (𝐏𝐟 ξ)) (𝐜𝐟 ξ) = some (⟨[], [], e₀⟩, ps) ∧
      ∃ ℓ : Expr.Labels (𝐂.datum 𝐟 𝐜).Perms (routeReaders X) e₀,
        (𝐂.datum 𝐟 𝐜).LiftConsistentNode (routeTD_laws X (routeTyping X)) (TT).dim (TT).σ ((TT).passage (routeTD_laws X
          (routeTyping X))) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
          1 e₀ ℓ ∧ Agrees (textLabelCode (routeTDatum X)) hrL e₀ ℓ ps Y ∧
        Agrees (textLabelCode (routeTDatum X)) hrL e₀ ℓ (wordCoords (eraseDecorated (𝐏𝐟 ξ)) XE (𝐰𝐩𝐟 ξ) (𝐜𝐟 ξ))
          (oracleTurns hrd (decoAlg PTX (DTX Y)) (ORX Y) (𝐜𝐟 ξ) 0))
    (hO : ∀ ξ, ∀ Y, (RDX Y) → RouteOracleTyped (R₀ := 𝐂₀.datum 𝐟 𝐜) TT PTX (DTX Y) 𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟)
      (conj := 𝐜)) (routeRail X) (routeTableSide X).table
      (eraseDecorated (𝐏𝐟 ξ)) trLabel 𝐥𝐨𝐓 𝐭𝐥 (ORX Y) ((𝐈𝐫 ξ) Y) 1 (𝐜𝐟 ξ) 0)
    (hQs : ∀ ξ, ∀ Y, (RDX Y) → RouteStripFits Dᵢ (eraseDecorated (𝐏𝐟 ξ)) trLabel PTX (DTX Y) (ORX Y) (𝐂₀.lo_dual_datum
      (f := 𝐟) (conj := 𝐜)) (𝐜𝐟 ξ))
    (hcore : ∀ ξ, CExpr.CoreTablesIn coreL (isIslandC closeL) (𝐜𝐟 ξ))
    (hsc : ∀ l, Dᵢ.stripL l = true → coreL l = true)
    (hnat : ∀ ξ, ∀ g : CExpr (𝐂₀.datum 𝐟 𝐜).signature, IsLeafC g → (∀ k, g ≠ .occ k) →
      ∀ {E : Σ u v, OExpr (𝐂₀.datum 𝐟 𝐜).signature u v} {ps' : List ℕ},
      CExpr.expandVars XE (eraseDecorated (𝐏𝐟 ξ)) g = some (E, ps') →
        CouponsAll (NaturalAll TT (routeTwist X (routeTyping X)) (routeTD_laws X (routeTyping X)) (routeMat 𝐂₀ 𝐟 𝐜))
          E.2.2)
    (hunt : ∀ ξ, ∀ g : CExpr (𝐂₀.datum 𝐟 𝐜).signature, IsLeafC g → (∀ k, g ≠ .occ k) →
      ∀ {E : Σ u v, OExpr (𝐂₀.datum 𝐟 𝐜).signature u v} {ps' : List ℕ},
      CExpr.expandVars XE (eraseDecorated (𝐏𝐟 ξ)) g = some (E, ps') → Expr.Untwisted (TT).σ E.2.2)
    (hleaf : ∀ ξ, ∀ g : CExpr (𝐂₀.datum 𝐟 𝐜).signature, RouteWalkNode carries (isIslandC closeL) (𝐜𝐟 ξ) g →
      IsEvalLeaf carries (isIslandC closeL) g → ∀ {E : Σ u v, OExpr (𝐂₀.datum 𝐟 𝐜).signature u v} {qs : List ℕ},
      CExpr.expandVars XE (eraseDecorated (𝐏𝐟 ξ)) g = some (E, qs) →
        (TT).KeepsSelL (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) couponOutL
          (routeTD_laws X (routeTyping X)) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) 𝔞 E.2.2 ∧
          (∀ a ∈ E.1, ∀ l, M.isLine ((TT).lo l a)) ∧ ∀ a ∈ E.2.1, ∀ l, M.isLine ((TT).lo l a)) :
    Input D → RouteWalkAt 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞
      (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _)
      (textLabelCode (routeTDatum X)) hrd hrL M 𝔱𝔰 𝐗 (SelAlg.explicit (𝐂.datum 𝐟 𝐜)) Finset.univ [] op hop couponOutL
      carries (isIslandC closeL) :=
  routeWalkFam 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping
  X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _) (textLabelCode
    (routeTDatum X)) hrd hrL M 𝐗 op hop couponOutL carries (isIslandC closeL) 𝐭𝐥 𝐥𝐨𝐓 𝐮𝐧 𝐡𝐮𝐧 𝐡𝐮𝐧𝐥𝐨 (routeActsOnSortsR X)
      𝐡𝐜𝐔
      𝐡𝐫₀ (routeSlotTwistR X) 𝐏𝐟 𝐜𝐟 𝐦𝐤𝐟 𝐓𝐦𝐟 𝐖𝐬𝐟 𝐖𝐨𝐟 𝐰𝐩𝐟 𝐃₀𝐟 hEf 𝐡𝐥𝐨 𝐡𝐝𝐮 𝐡𝐦𝐚 𝐇𝐨𝐮𝐭 𝐐𝐰 𝐁 𝔡𝔣 𝐫𝐎𝐟𝐟 𝔥𝔠𝔩 𝔥𝔡
        𝔥𝔯𝔡 𝔥𝔴𝔟 𝔥𝔴𝔫 (routeReaders_pos X M) 𝐭𝐯𝐘 𝐫𝐚𝐢𝐥𝐘 𝐟𝐢𝐭𝐘 𝔥𝔠₀ 𝔥𝔠𝔳 𝔥𝔠𝔭

set_option maxHeartbeats 400000 in
/-- **The parts of the support witness at the letters of the route and the inputs of the turn tuples**
(Lemmas 14.34, 14.36 and 14.37): `RouteWitnessParts.ofRoute` at the typed letters of
the route, with the group words, the starts, the typing of the split table, the kinds and the strip condition from the
family of contexts at the facts of the final states of the walks. -/
def RouteWitnessParts.ofRouteData (st : Input D → MacroState)
    (p : Input D → MacroState) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (TP : Input D → TablePieces LO TS) (ss : Input D → List CEnd) (rd : Input D → ℕ → ℕ → List (ℕ × ℕ))
    (S : Input D → KeySLP)
    (hq₀ : 0 < (routeTDatum X).slotWidth)
    (hrd : ∀ a, (routeTDatum X).readerCount a ≤ textLabelCount (routeTDatum X))
    (hrL : ∀ a, routeReaders X a ≤ textLabelCount (routeTDatum X))
    (M : MoritaLines (routeTDatum X) (routeTD_laws X (routeTyping X)))
    (hML : M.isLine = EvenDatumCore.nameIsLine (typedNameCarriers
      (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X)
      (routeLabelledName X (routeTyping X))))
    (hcol : ∀ x, M.isLine x → ∀ i c, ∃ b, 0 < M.mult x i b c)
    (hrow : ∀ x, M.isLine x → ∀ i b, ∃ c, 0 < M.mult x i b c)
    (op : Fin (routeTDatum X).slotWidth → Fin (routeTDatum X).slotWidth → Fin (routeTDatum X).slotWidth →
      Fin (routeTDatum X).slotWidth)
    (hop : TwistOperation ((routeTDatum X).sortFrame (le_refl _) Finset.univ) op)
    (couponOutL : Equiv.Perm (ClassVariant D DL DR C) → Fin ((𝐂₀).datum 𝐟 𝐜).signature.coupons →
      (routeTDatum X).Perms → TSel (routeReaders X) → TSel (routeReaders X))
    (carries : Fin ((𝐂₀).datum 𝐟 𝐜).signature.coupons → Bool)
    (closeL : ℕ → Bool)
    (leafFlag : ℕ → Bool)
    (I : (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).CouponImage (routeMat 𝐂₀ 𝐟 𝐜))
    (couponOut : Fin (𝐂.datum 𝐟 𝐜).signature.coupons → (𝐂.datum 𝐟 𝐜).Perms → SelWord (𝐂.datum 𝐟 𝐜) →
    SelWord (𝐂.datum 𝐟 𝐜))
    (cl : ℕ → Fin (𝐂.datum 𝐟 𝐜).letters)
    (tr : Letter → ℕ → ℕ)
    (trLabel : ℕ)
    (Bm : Equiv.Perm (ClassVariant D DL DR C) → Matrix (𝐂.datum 𝐟 𝐜).Reg (𝐂.datum 𝐟 𝐜).Reg (routeLetters X).K.K)
    (Tr : ReplayTable (routeLetters X).K.K)
    (NT : NodeTables (𝐂₀.datum 𝐟 𝐜).signature)
    (states : Set MacroState)
    (Dᵢ : RouteIslandC 𝐂₀ 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) Bm M (routeRail X) (routeTableSide
      X).table Tr NT states)
    (coreL : ℕ → Bool)
    (e₀f : (Input D) → OExpr (𝐂₀.datum 𝐟 𝐜).signature [] [])
    (psf : (Input D) → List ℕ)
    (hEf : ∀ ξ, CExpr.expandVars 𝐗 (eraseDecorated (𝐏𝐟 ξ)) (𝐜𝐟 ξ) = some (⟨[], [], e₀f ξ⟩, psf ξ))
    (laws₀ : ((𝐂₀).datum 𝐟 𝐜).Laws)
    (hcount : ∀ x, 0 < (routeTDatum X).readerCount x)
    (hfam : ∀ m (F : (Fin m → Fin (routeTDatum X).slotWidth) → (routeLetters X).K.K),
      F ∈ (twPlanarFamily (routeCodeLegs X) (routeTwist X (routeTyping X)) 𝔞).functions m →
        PreservesRelation op (fun a => F a ≠ 0))
    (hmal : IsMalTsev op)
    (hcoK : couponOutL = couponOutLOf (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (routeReaders X)
      (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) 𝐮𝐧 𝐡𝐮𝐧
      (routeCouponImage (routeTypedCouponsOf X (routeTyping X)) 𝔪 𝔣₀ 𝔣₁ (RingHom.id _) (fun _ => rfl))
      (kindCouponOut (routeTDatum X) hcount))
    (hst : ∀ ξ, RouteFamStates X (p ξ) (S ξ) (ss ξ) (rd ξ))
    (hc : ∀ ξ, (routeDecoExpr X (p ξ)).PortsMoved (routeDecoWords X (p ξ)) (eraseDecorated ((𝐏𝐟 ξ)))
      fun q => (KeyRuns.phiOf PHI[p ξ, S ξ] q.1, q.2))
    (htm : ∀ ξ, TypedMergedL (routeSlotTwistR X) (pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul (CR
      ξ).build.words
        (liftLeaf (routeTL X) (textLabelCode (routeTDatum X)) (EvenProg.outPC (routeTL X) (routeEx X) (eraseDecorated
          ((𝐏𝐟 ξ))))
          ((𝐜𝐟 ξ)) 𝐲₀))
      (routeEx X).letterOf (𝐬𝐭𝐚 ξ) ((𝐏𝐟 ξ)) (routeRail X)
      (compactTurns (CR ξ).build (PCW[p ξ, S ξ]).length)
      (fun o => ((moveOrigins PHI[p ξ, S ξ] (routeOriginTable X (p ξ) hpos)).lookup o).getD [])
      (slotLiftsC (routeTL X) (routeEx X) (eraseDecorated ((𝐏𝐟 ξ)))
        (turnCoords (routeEx X) (routeLetterCup X) (eraseDecorated ((𝐏𝐟 ξ))))
        (EvenProg.outPC (routeTL X) (routeEx X) (eraseDecorated ((𝐏𝐟 ξ)))) 1 ((𝐜𝐟 ξ)))
      ((𝐜𝐟 ξ)))
    (hsplit : ∀ ξ, WordNodesFit (routeTL X) (routeEx X) (eraseDecorated ((𝐏𝐟 ξ))) (fun _ J off =>
      ((wordKinds (routeStripL X) (routeTable X (routeTyping X)).transportLabel J).getD 0 0 ≠ 0 →
        PathTerm ((((routeFamMerged X p hpos TP ss rd S ξ)).1.lookup off).getD (.lit []))) ∧
      ((wordKinds (routeStripL X) (routeTable X (routeTyping X)).transportLabel J).getD 0 0 = 1 ∨ (wordKinds
        (routeStripL X) (routeTable X (routeTyping X)).transportLabel J).getD 0 0 = 2 →
        2 * ((((((routeFamMerged X p hpos TP ss rd S ξ)).1.lookup off).getD (.lit [])).refs.take
          (midRefs ((𝐏𝐟 ξ)).len
            ((((routeFamMerged X p hpos TP ss rd S ξ)).1.lookup off).getD (.lit [])))).map
          fun r => ((𝐏𝐟 ξ)).len r.1).sum =
        (((((routeFamMerged X p hpos TP ss rd S ξ)).1.lookup off).getD (.lit [])).refs.map
          fun r => ((𝐏𝐟 ξ)).len r.1).sum)) 1 ((𝐜𝐟 ξ)) 0)
    (hlifts : ∀ ξ, WordNodesFit (routeTL X) (routeEx X) (eraseDecorated ((𝐏𝐟 ξ))) (fun ρ J off =>
      ∀ q, J = .cup q ∨ J = .cap q →
      (nodeSlotLifts (routeTL X) (routeEx X) (eraseDecorated ((𝐏𝐟 ξ)))
          (turnCoords (routeEx X) (routeLetterCup X) (eraseDecorated ((𝐏𝐟 ξ)))) ρ J).take
          (decoSelLetters (routeEx X).letterOf ((𝐏𝐟 ξ))
            (normAt ((𝐏𝐟 ξ)).len ((wordKinds (routeStripL X) (routeTable X (routeTyping X)).transportLabel ((𝐜𝐟
              ξ))).getD off 0)
              ((((routeFamMerged X p hpos TP ss rd S ξ)).1.lookup off).getD (.lit [])))).length =
        runLifts (leftLift (routeTL X).σ (outLettersC (routeEx X) (eraseDecorated ((𝐏𝐟 ξ))) J) ρ)
          ((decoSelLetters (routeEx X).letterOf ((𝐏𝐟 ξ))
            (normAt ((𝐏𝐟 ξ)).len ((wordKinds (routeStripL X) (routeTable X (routeTyping X)).transportLabel ((𝐜𝐟
              ξ))).getD off 0)
              ((((routeFamMerged X p hpos TP ss rd S ξ)).1.lookup off).getD (.lit [])))).map (routeTL X).σ)) 1
      ((𝐜𝐟 ξ)) 0)
    (Xf : Input D → (routeTable X (routeTyping X)).FoldedExtraction)
    (hshapes : ∀ ξ, RouteOwnerShapes (routeTable X (routeTyping X)) (Xf ξ) (routeTableSide X).NT.listOne
      (routeTableSide X).NT.decoder (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
      (routeRail X) (routeTable X (routeTyping X)).transportLabel (p ξ))
    (hcapR : ∀ ξ, ∀ v ∈ (respellState (p ξ)).1.2.2, ∀ r, v.1 = .inr r →
      RecipeCapsRead ((routeDeco X (p ξ)).words (respellState (p ξ))) ((routeDeco X (p ξ)).raOf (respellState (p ξ)))
        (routeRail X)
        (routeEx X) (routeLetterCup X) r)
    (hTin : ∀ ξ, ∀ v ∈ (respellState (p ξ)).1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r,
      (routeTableSide X).NT.listOne c.1 = true → ∀ j s,
      ((routeDeco X (p ξ)).segsAt (respellState (p ξ)) ((routeDeco X (p ξ)).raOf (respellState (p ξ)) c.2.1))[j]? =
        some s →
      segInFresh (routeTableSide X).NT ((routeDeco X (p ξ)).segsAt (respellState (p ξ))) c.1
        ((routeDeco X (p ξ)).raOf (respellState (p ξ)) c.2.1) ((routeDeco X (p ξ)).raOf (respellState (p ξ)) c.2.2) j =
          true →
      s.2.2.1 = false → ∀ leaf fr : ℕ → (routeRd X).Perms,
        ((routeDeco X (p ξ)).memOf (respellState (p ξ)) v s).eval leaf fr = 1)
    (hanc : ∀ {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {p₁ : MacroState}
      {lab : ℕ → List LabelSeg} {r : Recipe}, r.addresses.Nodup → r.TablesOnce p₁.1.1 listOne tsrc →
      r.Typed p₁.1.1 → r.LabelTyped lab p₁.1.1 listOne tsrc → Expr.TablesContinue p₁.1.1 listOne tsrc r →
      (∀ a, rail (dualLetter a) = rail a) → ∀ {e : (ℕ × ℕ) × Bool}, e.1 ∈ Expr.positions p₁.1.1 r →
      rail (Expr.letterOf p₁.1.1 e.1) = false →
      Expr.CutFree p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1 listOne tsrc rail r) r
          (Expr.anchorOf p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1 listOne tsrc rail r) lab r e) ∧
        Expr.CutLinked p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1 listOne tsrc rail r) r
          (Expr.anchorOf p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1 listOne tsrc rail r) lab r e) e ∧
        (Expr.anchorOf p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1 listOne tsrc rail r) lab r e).1 ∈
          Expr.positions p₁.1.1 r ∧
        ((Expr.anchorOf p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1 listOne tsrc rail r) lab r e ∈
              Expr.tgtEnds p₁.1.1 r ∧
            Expr.endOut lab (Expr.anchorOf p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1 listOne tsrc rail r) lab r e) =
              false) ∨
          Expr.FreeEnd p₁.1.1 listOne tsrc lab r
            (Expr.anchorOf p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1 listOne tsrc rail r) lab r e) ∨
          ∃ x ∈ Expr.circleCutsOf p₁.1.1 listOne tsrc rail r,
            Expr.anchorOf p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1 listOne tsrc rail r) lab r e = (x, false)))
    (hfree : ∀ {p₁ : MacroState}, TerminalState (routeTable X (routeTyping X)) p₁ →
      p₁.RouteTyped (routeTable X (routeTyping X)) (routeTyping X) →
      ∀ {v : MacroVertex}, v ∈ (respellState p₁).1.2.2 → ∀ {r : Recipe}, v.1 = .inr r →
      ∀ {ws : WordProgram} {ra : ℕ → ℕ} {cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)}
        {segs : ℕ → List (ℕ × Bool × Bool × ℕ)} {cw cv : ℕ → List AccTerm} {P : DecoProgram}
        {Xc : CompressedExpansion ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K)).signature}
        {letterCup : ∀ a : Letter, OExpr ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K)).signature [] [Xc.letterOf a, Xc.letterOf (dualLetter a)]}
        {carries : Fin ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K)).signature.coupons → Bool}
        {tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc}
        {tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)}
        {tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel ((routeDatumAt X (routeTyping X)).datum
          (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)) AccTerm)}
        {TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel ((routeDatumAt X (routeTyping X)).datum
          (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)) AccTerm) → Prop}
        {chartL : ℕ → Bool} {lab : ℕ → List LabelSeg},
        OwnerStartFacts (routeTableSide X).NT ws ra cutsAt segs cw cv P Xc letterCup carries tabOrig tabSteps tabV
          (routeRail X) TableOK (respellState p₁).1.1 (routeTableSide X).NT.listOne
          (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) chartL lab r →
        r.OccEmpty (respellState p₁).1.1 (routeTableSide X).NT.listOne →
        ∀ {s : (ℕ × ℕ) × Bool}, Expr.FreeEnd (respellState p₁).1.1 (routeTableSide X).NT.listOne
          (letterSrcAt (routeTable X (routeTyping X)).transportLabel
            (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) lab r s →
        routeRail X (Expr.letterOf (respellState p₁).1.1 s.1) = false →
        Expr.AnchorEnd (respellState p₁).1.1 (routeTableSide X).NT.listOne
          (routeTable X (routeTyping X)).transportLabel r s)
    (hd' : ∀ a, 𝐥𝐨𝐓 (dualLetter a) = (𝐂.datum 𝐟 𝐜).dual (𝐥𝐨𝐓 a))
    (hcup : ∀ ρ a, I.coupon ρ (datumCup (𝐂₀.datum 𝐟 𝐜) (𝐂₀.lo a)) = datumCup (𝐂.datum 𝐟 𝐜) (𝐥𝐨𝐓 (𝐭𝐥 a ρ)))
    (couponLettersT : ∀ k g (su : SelWord (𝐂.datum 𝐟 𝐜)), su.letters = (𝐂.datum 𝐟 𝐜).signature.input k →
      (couponOut k g su).letters = (𝐂.datum 𝐟 𝐜).signature.output k)
    (hcoT : ∀ ρ k g (tu : TSel (routeReaders X)), TSel.letters tu = (𝐂₀.datum 𝐟 𝐜).signature.input k →
      couponOut (I.coupon ρ k) g
          ((TT).selWord (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) tu (leftLift
            (TT).σ ((𝐂₀.datum 𝐟 𝐜).signature.input k) ρ)) =
        (TT).selWord (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (couponOutL ρ k
          g tu) (leftLift (TT).σ ((𝐂₀.datum 𝐟 𝐜).signature.output k) ρ))
    (hcoL : ∀ ρ k g (tu : TSel (routeReaders X)), TSel.letters tu = (𝐂₀.datum 𝐟 𝐜).signature.input k →
      TSel.letters (couponOutL ρ k g tu) = (𝐂₀.datum 𝐟 𝐜).signature.output k)
    (hA1 : (routeTwist X (routeTyping X)) 1 = 1)
    (hact : ∀ g, 𝔞 1 g = g)
    (htabU : ∀ l u v e, (routeTableSide X).table l u v = some e → Expr.Untwisted (TT).σ e)
    (forcedT : ∀ l, l ≠ trLabel → ∀ (u v : Word) (e : OExpr (𝐂₀.datum 𝐟 𝐜).signature (u.map 𝐂₀.lo) (v.map 𝐂₀.lo)),
      (routeTableSide X).table l u v = some e → ∀ (ρ : Equiv.Perm (ClassVariant D DL DR C)) (hU : Expr.Untwisted (TT).σ
        e),
        ForcedR (𝐂.datum 𝐟 𝐜) (routeTD_laws X (routeTyping X)) (LiftedLetters.typedImage I ρ e hU))
    (lo : ℕ → Letter → Fin (𝐂.datum 𝐟 𝐜).letters)
    (tp : Letter → ℕ → Fin (𝐂.datum 𝐟 𝐜).signature.coupons)
    (tin : ∀ x N, (𝐂.datum 𝐟 𝐜).signature.input (tp x N) = [lo N x, cl N])
    (tout : ∀ x N, (𝐂.datum 𝐟 𝐜).signature.output (tp x N) = [cl (tr x N), lo N x])
    (capG : ∀ (N : ℕ) (y : Letter), OExpr (𝐂.datum 𝐟 𝐜).signature [lo N y, lo (tr y N) (dualLetter y)] [])
    (Q : Letter → Prop)
    (natural : ∀ x, Q x → ∀ N, (𝐂.datum 𝐟 𝐜).NaturalCoupon (routeTD_laws X (routeTyping X)) (tp x N))
    (keeps : TransportKeepsS couponOut lo cl tp)
    (htrans : ∀ ξ, ∀ (a b : ℕ × Bool)
      (e : OExpr (𝐂₀.datum 𝐟 𝐜).signature ((portWordAt (eraseDecorated (𝐏𝐟 ξ)) a).map 𝐂₀.lo)
        ((portWordAt (eraseDecorated (𝐏𝐟 ξ)) b).map 𝐂₀.lo)),
      (routeTableSide X).table trLabel (portWordAt (eraseDecorated (𝐏𝐟 ξ)) a) (portWordAt (eraseDecorated (𝐏𝐟 ξ)) b) =
        some e →
      ∀ (ρ : Equiv.Perm (ClassVariant D DL DR C)) (hU : Expr.Untwisted (TT).σ e) (i : ℕ) (fb : Bool),
        pw (eraseDecorated PTX) i (!fb) =
          typedWordAt TT 𝐂₀.lo 𝐭𝐥 (portWordAt (eraseDecorated (𝐏𝐟 ξ)) a)
            (leftLift (TT).σ ((portWordAt (eraseDecorated (𝐏𝐟 ξ)) a).map 𝐂₀.lo) ρ) →
        TransportNodeT (R := 𝐂.datum 𝐟 𝐜) 𝐥𝐨𝐓 hd' PTX lo cl tr tp tin tout capG Q i (!fb)
          ⟨_, _, LiftedLetters.typedImage I ρ e hU⟩)
    (hroot : ∀ ξ, ∀ Y, (RDX Y) → ∃ (e₀ : OExpr (𝐂₀.datum 𝐟 𝐜).signature [] []) (ps : List ℕ),
      CExpr.expandVars XE (eraseDecorated (𝐏𝐟 ξ)) (𝐜𝐟 ξ) = some (⟨[], [], e₀⟩, ps) ∧
      ∃ ℓ : Expr.Labels (𝐂.datum 𝐟 𝐜).Perms (routeReaders X) e₀,
        (𝐂.datum 𝐟 𝐜).LiftConsistentNode (routeTD_laws X (routeTyping X)) (TT).dim (TT).σ ((TT).passage (routeTD_laws X
          (routeTyping X))) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
          1 e₀ ℓ ∧ Agrees (textLabelCode (routeTDatum X)) hrL e₀ ℓ ps Y ∧
        Agrees (textLabelCode (routeTDatum X)) hrL e₀ ℓ (wordCoords (eraseDecorated (𝐏𝐟 ξ)) XE (𝐰𝐩𝐟 ξ) (𝐜𝐟 ξ))
          (oracleTurns hrd (decoAlg PTX (DTX Y)) (ORX Y) (𝐜𝐟 ξ) 0))
    (hO : ∀ ξ, ∀ Y, (RDX Y) → RouteOracleTyped (R₀ := 𝐂₀.datum 𝐟 𝐜) TT PTX (DTX Y) 𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟)
      (conj := 𝐜)) (routeRail X) (routeTableSide X).table
      (eraseDecorated (𝐏𝐟 ξ)) trLabel 𝐥𝐨𝐓 𝐭𝐥 (ORX Y) ((𝐈𝐫 ξ) Y) 1 (𝐜𝐟 ξ) 0)
    (hQs : ∀ ξ, ∀ Y, (RDX Y) → RouteStripFits Dᵢ (eraseDecorated (𝐏𝐟 ξ)) trLabel PTX (DTX Y) (ORX Y) (𝐂₀.lo_dual_datum
      (f := 𝐟) (conj := 𝐜)) (𝐜𝐟 ξ))
    (hcore : ∀ ξ, CExpr.CoreTablesIn coreL (isIslandC closeL) (𝐜𝐟 ξ))
    (hsc : ∀ l, Dᵢ.stripL l = true → coreL l = true)
    (hnat : ∀ ξ, ∀ g : CExpr (𝐂₀.datum 𝐟 𝐜).signature, IsLeafC g → (∀ k, g ≠ .occ k) →
      ∀ {E : Σ u v, OExpr (𝐂₀.datum 𝐟 𝐜).signature u v} {ps' : List ℕ},
      CExpr.expandVars XE (eraseDecorated (𝐏𝐟 ξ)) g = some (E, ps') →
        CouponsAll (NaturalAll TT (routeTwist X (routeTyping X)) (routeTD_laws X (routeTyping X)) (routeMat 𝐂₀ 𝐟 𝐜))
          E.2.2)
    (hunt : ∀ ξ, ∀ g : CExpr (𝐂₀.datum 𝐟 𝐜).signature, IsLeafC g → (∀ k, g ≠ .occ k) →
      ∀ {E : Σ u v, OExpr (𝐂₀.datum 𝐟 𝐜).signature u v} {ps' : List ℕ},
      CExpr.expandVars XE (eraseDecorated (𝐏𝐟 ξ)) g = some (E, ps') → Expr.Untwisted (TT).σ E.2.2)
    (hleaf : ∀ ξ, ∀ g : CExpr (𝐂₀.datum 𝐟 𝐜).signature, RouteWalkNode carries (isIslandC closeL) (𝐜𝐟 ξ) g →
      IsEvalLeaf carries (isIslandC closeL) g → ∀ {E : Σ u v, OExpr (𝐂₀.datum 𝐟 𝐜).signature u v} {qs : List ℕ},
      CExpr.expandVars XE (eraseDecorated (𝐏𝐟 ξ)) g = some (E, qs) →
        (TT).KeepsSelL (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) couponOutL
          (routeTD_laws X (routeTyping X)) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) 𝔞 E.2.2 ∧
          (∀ a ∈ E.1, ∀ l, M.isLine ((TT).lo l a)) ∧ ∀ a ∈ E.2.1, ∀ l, M.isLine ((TT).lo l a))
    (harity : ∀ x, textBlockArity 𝐂 (routePerm X) 𝐂₀ (routeTD_laws X (routeTyping X)) (routeCodeLegs X) 𝐗
        (EvenDatumCore.routeWordsC (routeCutsOf X)) 𝐞 (st x) =
      ∑ j, LiftedLetters.textWidth (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (routeTD_laws X (routeTyping X)) (le_refl _)
        (𝕎 x).e₀ (CExpr.selectOf 𝐗 (𝕎 x).ws (𝕎 x).hE) j)
    (WL : WordLines M)
    (hsize : ∀ b, 0 < M.size b)
    (r₀ : ℕ)
    (nzr : NeZero r₀)
    (hqr : (routeTDatum X).slotWidth ≤ r₀)
    (dfl : Fin r₀)
    (lawsE : inst% (𝐂.datum 𝐟 𝐜).Laws)
    (ME : inst% MoritaLines (𝐂.datum 𝐟 𝐜) lawsE)
    (hsizeE : ∀ b, 0 < ME.size b)
    (Λ : Type)
    (instΛ : CommGroup Λ)
    (val : Λ →* (routeLetters X).K.Kˣ)
    (Tb : EvenTables ME hsizeE Λ val)
    (LB : LedgerOps Λ)
    (Gl : List ℕ)
    (dE : ℕ)
    (act_e : inst% Equiv.Perm (ClassVariant D DL DR C) → (𝐂.datum 𝐟 𝐜).Perms → (𝐂.datum 𝐟 𝐜).Perms)
    (envInP : inst% Program ((Input D) × List (Fin dE))
    (((CExpr (𝐂₀.datum 𝐟 𝐜).signature × DecoProgram) × List (Fin dE)) × EvenProg.TDBase Tb Gl)
    (prodBitEncoding (InputBits D) (listBitEncoding (finBitEncoding dE)))
    (EvenProg.envLInBits Tb LB Gl (R₀ := 𝐂₀.datum 𝐟 𝐜) (d := dE)))
    (letterP : Program (ℕ × Bool) ℕ PB NB)
    (letter_run : inst% ∀ x, letterP.run x = (𝐗.letterOf x).val)
    (codeE : inst% (𝐂.datum 𝐟 𝐜).Perms ↪ Fin dE)
    (d₀ : ℕ)
    (code₀ : inst% (𝐂₀.datum 𝐟 𝐜).Perms ↪ Fin d₀)
    (henv : inst% RouteEnvWalks 𝕎 envInP)
    (h₀ : inst% ∀ x, (𝕎 x).off₀ = 0)
    (islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB)
    (hisl : inst% ∀ t : CExpr (𝐂₀.datum 𝐟 𝐜).signature, islandTokProgram.run t.tokens = (isIslandC closeL) t)
    (topP : inst% Program ((Input D) × List (Fin (routeTDatum X).slotWidth)) (𝐂.datum 𝐟 𝐜).Perms
      (prodBitEncoding (InputBits D) (listBitEncoding (finBitEncoding (routeTDatum X).slotWidth))) permsBits)
    (htop : inst% ∀ x (a : Fin (𝔞𝔯 x) → Fin (routeTDatum X).slotWidth), topP.run (x, List.ofFn a) = 𝕥 x a)
    (W K Lg Ls Dg : inst% LabelSegment (InputBits D) (routeTDatum X).slotWidth r₀ 𝔞𝔯)
    (hW : inst% W.Congruent op fun x => 𝔻 x)
    (hK : inst% K.Congruent op fun x => 𝔻 x)
    (hLg : inst% Lg.Congruent op fun x => 𝔻 x)
    (hLs : inst% Ls.Congruent op fun x => 𝔻 x)
    (hDg : inst% Dg.Congruent op fun x => 𝔻 x)
    (ps : inst% List (Program 𝔈𝔓 (FoldDefs r₀) 𝔈𝔓𝔅 (foldDefsBits r₀)))
    (G : inst% 𝐆𝐓)
    (hparts : inst% ∀ x k (hk : k < ps.length), PreFacts op (G.Dz x) ((𝕃𝔸𝔹) x)
      ((𝔽𝕀𝔹) x ++ (restListProgram ps).run ((𝔼𝔓).run x))
      (((𝔽𝕀𝔹) x).length + ((ps.take k).map fun p => p.run ((𝔼𝔓).run x)).flatten.length)
      (ps[k].run ((𝔼𝔓).run x)))
    (rootCong : inst% ∀ x (i : Fin (𝐂.datum 𝐟 𝐜).slotWidth),
      LabelCongruence op (𝔻 x) (fun z => (rootLabels (le_refl _) hqr (𝕥 x z)).getD i dfl))
    (blkL : inst% (Input D) → CExpr (𝐂₀.datum 𝐟 𝐜).signature → ℕ → ℕ → Equiv.Perm (ClassVariant D DL DR C) → Equiv.Perm
      (ClassVariant D DL DR C) → FoldDefs r₀)
    (blockLP : inst% Program (𝔈𝔓 × (ℕ × ℕ × Equiv.Perm (ClassVariant D DL DR C) × Equiv.Perm (ClassVariant D DL DR C)))
      (FoldDefs r₀)
      (prodBitEncoding 𝔈𝔓𝔅 (EvenProg.siteDBits (Equiv.Perm (ClassVariant D DL DR C)))) (foldDefsBits r₀))
    (blockL : inst% ∀ x s' q' v, SubAt (𝕎 x).c 0 0 s' q' v → IsEvalLeaf carries (isIslandC closeL) s' →
      ∀ (ρ σ : Equiv.Perm
      (ClassVariant D DL DR C)),
      blockLP.run ((𝔼𝔓).run x, (EvenProg.rootAt q' s', (𝕆𝔓).run ((𝔼𝔓).run x, q'), ρ, σ)) =
        blkL x s' (EvenProg.rootAt q' s') ((𝕆𝔓).run ((𝔼𝔓).run x, q')) ρ σ)
    (lenL : inst% ∀ x c t off ρ σ, (blkL x c t off ρ σ).length = rowWidth M.blocks (𝒱).classes)
    (unionsL : ∀ x c t off ρ σ, ∀ df ∈ blkL x c t off ρ σ, df.2 = none)
    (leaves : inst% ∀ x v t, RowVisitsAt (textLabelCode (𝐂.datum 𝐟 𝐜)) 𝔞 (𝕎 x).inProgram (𝕎 x).outP (𝕎 x).ws (𝔸 x) (ℍ x)
      carries (isIslandC closeL) (ℝ x) v t →
    IsEvalLeaf carries (isIslandC closeL) v.node → ∀ (σ : Equiv.Perm (ClassVariant D DL DR C)) (B : ℕ) (rel : ℕ → (Fin
      (𝔞𝔯 x) → Fin (routeTDatum X).slotWidth) → Prop),
      (∀ j < ((𝔽𝕀𝔹) x ++ (restListProgram ps).run ((𝔼𝔓).run x)).length,
        rel j = FoldRel (G.Dz x) (fun _ _ => False) ((𝕃𝔸𝔹) x) ((𝔽𝕀𝔹) x ++ (restListProgram ps).run ((𝔼𝔓).run x)) j) →
      ((𝔽𝕀𝔹) x ++ (restListProgram ps).run ((𝔼𝔓).run x)).length ≤ B →
      BlockRel M.blocks (𝒱).classes (rel := rel) B
        (fun col z => v.suppAt WL (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (routeReaders X) (routeTD_readerCount_lifted X
          (routeTyping X) _ _ (routePerm X)) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) 𝔞 couponOutL
          hsize (textLabelCode (𝐂.datum 𝐟 𝐜)) hrd hrL 𝐗 (𝕎 x).ws (𝕎 x).wp (SelAlg.explicit (routeTDatum X)) (𝕆 x) (𝔸 x)
            (G.Dz x) col z)
        (fun col K z => v.outCls (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (routeReaders X) (routeTD_readerCount_lifted X
          (routeTyping X) _ _ (routePerm X)) (textLabelCode (𝐂.datum 𝐟 𝐜)) 𝔞
          (𝕎 x).inProgram (𝕎 x).outP (𝕎 x).ws (𝔸 x) (ℍ x) 𝒱 (G.Dz x) col K z) →
        DenotesAt (G.Dz x) ((𝕃𝔸𝔹) x) B (blkL x v.node (EvenProg.rootAt t v.node) v.off v.ρ σ) rel)
    (couponLetters : inst% ∀ ρ k g (tu : TSel (routeReaders X)), tu.letters = ((𝐂₀).datum 𝐟 𝐜).signature.input k →
      (couponOutL ρ k g tu).letters = ((𝐂₀).datum 𝐟 𝐜).signature.output k)
    (couponOutLM : inst% Equiv.Perm (ClassVariant D DL DR C) → Fin (routeSignatureM 𝐂₀ 𝐟 𝐜).coupons →
      (routeTDatum X).Perms → TSel (routeReaders X) → TSel (routeReaders X))
    (hco : inst% ∀ ρ k g tu, couponOutLM ρ (((𝐂₀).datum 𝐟 𝐜).embedIdx k) g tu = couponOutL ρ k g tu)
    (φK : (routeLetters X).K.K →+* (routeLetters X).K.K)
    (hφ : ∀ x, (routeLetters X).K.complexEmbedding (φK x) = (routeLetters X).K.complexEmbedding x)
    (hexp : inst% ∀ x, CExpr.expandVars 𝐗 (EvenDatumCore.routeWordsC (routeCutsOf X) (st x)) (𝐞 (st x)) =
      CExpr.expandVars 𝐗 (𝕎 x).ws (𝕎 x).c)
    (hliveA : inst% ∀ ξ Y, RouteDom (routeReaders X) (textLabelCode (routeTDatum X))
      (fun k ρ => (𝐂.datum 𝐟 𝐜).LiftNatural
      (routeTD_laws X (routeTyping X))
        (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).dim (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).σ ((routeLiftedU 𝐂 𝐟 𝐜
        (routePerm X) 𝐂₀).passage (routeTD_laws X (routeTyping X)))
        (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) ρ k) (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗
        (eraseDecorated (𝐏𝐟 ξ))) (𝐜𝐟 ξ) Y → ∀ ℓ,
      (𝐂.datum 𝐟 𝐜).LiftConsistentNode (routeTD_laws X (routeTyping X)) (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).dim
        (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).σ
          ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).passage (routeTD_laws X (routeTyping X))) (routeMat 𝐂₀ 𝐟 𝐜)
          (routeTwist X (routeTyping X)) 𝔞 (routeReaders X) 1 (e₀f ξ) ℓ →
        Agrees (textLabelCode (routeTDatum X)) hrL (e₀f ξ) ℓ (psf ξ) Y →
        twRecord (𝐂.datum 𝐟 𝐜) (routeTD_laws X (routeTyping X)) (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (routeMat 𝐂₀ 𝐟
        𝐜) (routeTwist X (routeTyping X)) (routeReaders X)
            ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).liftedReader (routeReaders X) (routeTD_readerCount_lifted X
            (routeTyping X) _ _ (routePerm X))) (e₀f ξ) ℓ ≠ 0 →
          Agrees (textLabelCode (routeTDatum X)) hrL (e₀f ξ) ℓ (wordCoords (eraseDecorated (𝐏𝐟 ξ)) 𝐗 (𝐰𝐩𝐟 ξ) (𝐜𝐟 ξ))
            (oracleTurns hrd (decoAlg (typedDecoProgram (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗.letterOf 𝐭𝐥 (𝐏𝐟 ξ))
                (rwDT 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
                (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) 𝐗 𝐥𝐨𝐓
                𝐮𝐧 𝐡𝐜𝐔 (routeSlotTwistR X) (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐦𝐤𝐟 ξ) (𝐖𝐬𝐟 ξ) (𝐃₀𝐟 ξ) Y))
              (rwOr 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
              (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) 𝐗
              𝐡𝐫₀ (routeSlotTwistR X) (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐓𝐦𝐟 ξ) (𝐖𝐨𝐟 ξ) (𝐰𝐩𝐟 ξ) Y) (𝐜𝐟 ξ) 0)) :
    RouteWitnessParts X st :=
  RouteWitnessParts.ofRoute X st p hpos TP ss rd S (hq₀ := hq₀) (hrd := hrd) (hrL := hrL) (M := M) (hML := hML)
    (hcol := hcol) (hrow := hrow) (op := op) (hop := hop) (couponOutL := couponOutL) (carries := carries)
    (island := (isIslandC closeL)) (tl := 𝐭𝐥) (loT := 𝐥𝐨𝐓) (un := 𝐮𝐧) (hun := 𝐡𝐮𝐧) (hunlo := 𝐡𝐮𝐧𝐥𝐨) (hcountU := 𝐡𝐜𝐔)
    (hreaders₀ := 𝐡𝐫₀) (e₀f := e₀f) (psf := psf) (hEf := hEf) (hlo := 𝐡𝐥𝐨) (hdual := 𝐡𝐝𝐮) (hmate := 𝐡𝐦𝐚)
    (laws₀ := laws₀) (hcount := hcount) (hfam := hfam) (hmal := hmal) (hcoK := hcoK) (Hout := 𝐇𝐨𝐮𝐭) (B := 𝐁)
    (harity := harity) (WL := WL) (hsize := hsize) (r₀ := r₀) (nzr := nzr) (hqr := hqr) (dfl := dfl)
    (E := Input D × WEnvL Tb Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C)) dE) (A' := CToken)
    (eE := prodBitEncoding (InputBits D) (wenvLBits Tb LB Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C)) dE))
    (eA := ctokenBits) (FI := RouteFoldInputs.ofEnvWalks (C := 𝐂) (f := 𝐟) (conj := 𝐜) (s := routePerm X) (laws :=
  routeTD_laws X (routeTyping X)) (C₀ := 𝐂₀) (A := routeTwist X (routeTyping X)) (act := 𝔞) (readers := routeReaders X)
    (hreaders := routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (hq := le_refl _) (hrd := hrd) (hrL :=
      hrL) (M := M) (τ := 𝔱𝔰) (X := 𝐗) (Asel := SelAlg.explicit (routeTDatum X)) (Φ := Finset.univ) (words := []) (op
        := op) (hop := hop) (couponOutL := couponOutL) (carries := carries) (island := isIslandC closeL) (wsOf :=
          EvenDatumCore.routeWordsC (routeCutsOf X)) (cOf := 𝐞) (st := st) (RW := 𝕎) (harity := harity) (WL := WL)
            (hsize := hsize) (hA := 𝔥𝔄) (hT := 𝔥𝔗) (mate := 𝔪) (hA1 := 𝔥𝔄₁) (hf₀ := 𝔣₀) (hf := 𝔣₁) (hL :=
              routeWordTotalLines X M hML hcol hrow) (bits := InputBits D) (hqr := hqr) (dfl := dfl) (lawsE := lawsE)
                (ME := ME) (hsizeE := hsizeE) (Λ := Λ) (val := val) (Tb := Tb) (LB := LB) (Gl := Gl) (dE := dE) (act_e
                  := act_e) (envInP := envInP) (letterP := letterP) (letter_run := letter_run) (codeE := codeE) (d₀ :=
                    d₀) (code₀ := code₀) (henv := henv) (h₀ := h₀) (islandTokProgram := islandTokProgram) (hisl := hisl) (topP :=
                      topP) (htop := htop) (W := W) (K := K) (Lg := Lg) (Ls := Ls) (Dg := Dg) (hW := hW)
                        (hK := hK) (hLg := hLg) (hLs := hLs) (hDg := hDg) (ps := ps)
                        (hparts := hparts) (rootCong := rootCong) (blkL := blkL) (blockLP := blockLP) (blockL :=
                          blockL) (lenL := lenL) (unionsL := unionsL) (leaves := leaves) (G := G))
    (couponLetters := couponLetters) (couponOutLM := couponOutLM) (hco := hco) (φK := φK)
    (hφ := hφ) (hexp := hexp) (hliveA := hliveA) (hext := 𝐡𝐞𝐱𝐭) (hdec := 𝐡𝐝𝐞𝐜) (hbase := 𝐡𝐛𝐚𝐬𝐞) (hsd := 𝐡𝐬𝐝)
    (htyped := 𝐡𝐭𝐲𝐩𝐞𝐝) (hfit := 𝐡𝐟𝐢𝐭) (hstart := 𝐡𝐬𝐭𝐚𝐫𝐭) (hunm := 𝐡𝐮𝐧𝐦) (hzero := 𝐡𝐳𝐞𝐫𝐨) (hQw := 𝐡𝐐𝐰)

set_option maxHeartbeats 4700000
set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- **The data of a support witness at the route at the final states `p` of its walks** (Lemma 14.36): the
inputs of `RouteWitnessParts.ofRouteData` other than the states. -/
structure RouteWitnessData (st p : Input D → MacroState) : Type 1 where
  hpos : ∀ a, 0 < (routeRd X).readerCount a
  TP : Input D → TablePieces LO TS
  ss : Input D → List CEnd
  rd : Input D → ℕ → ℕ → List (ℕ × ℕ)
  S : Input D → KeySLP
  hq₀ : 0 < (routeTDatum X).slotWidth
  hrd : ∀ a, (routeTDatum X).readerCount a ≤ textLabelCount (routeTDatum X)
  hrL : ∀ a, routeReaders X a ≤ textLabelCount (routeTDatum X)
  M : MoritaLines (routeTDatum X) (routeTD_laws X (routeTyping X))
  hML : M.isLine = EvenDatumCore.nameIsLine (typedNameCarriers
    (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X)
    (routeLabelledName X (routeTyping X)))
  hcol : ∀ x, M.isLine x → ∀ i c, ∃ b, 0 < M.mult x i b c
  hrow : ∀ x, M.isLine x → ∀ i b, ∃ c, 0 < M.mult x i b c
  op : Fin (routeTDatum X).slotWidth → Fin (routeTDatum X).slotWidth → Fin (routeTDatum X).slotWidth →
    Fin (routeTDatum X).slotWidth
  hop : TwistOperation ((routeTDatum X).sortFrame (le_refl _) Finset.univ) op
  couponOutL : Equiv.Perm (ClassVariant D DL DR C) → Fin ((𝐂₀).datum 𝐟 𝐜).signature.coupons →
    (routeTDatum X).Perms → TSel (routeReaders X) → TSel (routeReaders X)
  carries : Fin ((𝐂₀).datum 𝐟 𝐜).signature.coupons → Bool
  closeL : ℕ → Bool
  leafFlag : ℕ → Bool
  I : (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).CouponImage (routeMat 𝐂₀ 𝐟 𝐜)
  couponOut : Fin (𝐂.datum 𝐟 𝐜).signature.coupons → (𝐂.datum 𝐟 𝐜).Perms → SelWord (𝐂.datum 𝐟 𝐜) →
  SelWord (𝐂.datum 𝐟 𝐜)
  cl : ℕ → Fin (𝐂.datum 𝐟 𝐜).letters
  tr : Letter → ℕ → ℕ
  trLabel : ℕ
  Bm : Equiv.Perm (ClassVariant D DL DR C) → Matrix (𝐂.datum 𝐟 𝐜).Reg (𝐂.datum 𝐟 𝐜).Reg (routeLetters X).K.K
  Tr : ReplayTable (routeLetters X).K.K
  NT : NodeTables (𝐂₀.datum 𝐟 𝐜).signature
  states : Set MacroState
  Dᵢ : RouteIslandC 𝐂₀ 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) Bm M (routeRail X) (routeTableSide
    X).table Tr NT states
  coreL : ℕ → Bool
  e₀f : (Input D) → OExpr (𝐂₀.datum 𝐟 𝐜).signature [] []
  psf : (Input D) → List ℕ
  hEf : ∀ ξ, CExpr.expandVars 𝐗 (eraseDecorated (𝐏𝐟 ξ)) (𝐜𝐟 ξ) = some (⟨[], [], e₀f ξ⟩, psf ξ)
  laws₀ : ((𝐂₀).datum 𝐟 𝐜).Laws
  hcount : ∀ x, 0 < (routeTDatum X).readerCount x
  hfam : ∀ m (F : (Fin m → Fin (routeTDatum X).slotWidth) → (routeLetters X).K.K),
    F ∈ (twPlanarFamily (routeCodeLegs X) (routeTwist X (routeTyping X)) 𝔞).functions m →
      PreservesRelation op (fun a => F a ≠ 0)
  hmal : IsMalTsev op
  hcoK : couponOutL = couponOutLOf (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (routeReaders X)
    (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) 𝐮𝐧 𝐡𝐮𝐧
    (routeCouponImage (routeTypedCouponsOf X (routeTyping X)) 𝔪 𝔣₀ 𝔣₁ (RingHom.id _) (fun _ => rfl))
    (kindCouponOut (routeTDatum X) hcount)
  hst : ∀ ξ, RouteFamStates X (p ξ) (S ξ) (ss ξ) (rd ξ)
  hc : ∀ ξ, (routeDecoExpr X (p ξ)).PortsMoved (routeDecoWords X (p ξ)) (eraseDecorated ((𝐏𝐟 ξ)))
    fun q => (KeyRuns.phiOf PHI[p ξ, S ξ] q.1, q.2)
  htm : ∀ ξ, TypedMergedL (routeSlotTwistR X) (pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul (CR
    ξ).build.words
      (liftLeaf (routeTL X) (textLabelCode (routeTDatum X)) (EvenProg.outPC (routeTL X) (routeEx X) (eraseDecorated
        ((𝐏𝐟 ξ))))
        ((𝐜𝐟 ξ)) 𝐲₀))
    (routeEx X).letterOf (𝐬𝐭𝐚 ξ) ((𝐏𝐟 ξ)) (routeRail X)
    (compactTurns (CR ξ).build (PCW[p ξ, S ξ]).length)
    (fun o => ((moveOrigins PHI[p ξ, S ξ] (routeOriginTable X (p ξ) hpos)).lookup o).getD [])
    (slotLiftsC (routeTL X) (routeEx X) (eraseDecorated ((𝐏𝐟 ξ)))
      (turnCoords (routeEx X) (routeLetterCup X) (eraseDecorated ((𝐏𝐟 ξ))))
      (EvenProg.outPC (routeTL X) (routeEx X) (eraseDecorated ((𝐏𝐟 ξ)))) 1 ((𝐜𝐟 ξ)))
    ((𝐜𝐟 ξ))
  hsplit : ∀ ξ, WordNodesFit (routeTL X) (routeEx X) (eraseDecorated ((𝐏𝐟 ξ))) (fun _ J off =>
    ((wordKinds (routeStripL X) (routeTable X (routeTyping X)).transportLabel J).getD 0 0 ≠ 0 →
      PathTerm ((((routeFamMerged X p hpos TP ss rd S ξ)).1.lookup off).getD (.lit []))) ∧
    ((wordKinds (routeStripL X) (routeTable X (routeTyping X)).transportLabel J).getD 0 0 = 1 ∨ (wordKinds
      (routeStripL X) (routeTable X (routeTyping X)).transportLabel J).getD 0 0 = 2 →
      2 * ((((((routeFamMerged X p hpos TP ss rd S ξ)).1.lookup off).getD (.lit [])).refs.take
        (midRefs ((𝐏𝐟 ξ)).len
          ((((routeFamMerged X p hpos TP ss rd S ξ)).1.lookup off).getD (.lit [])))).map
        fun r => ((𝐏𝐟 ξ)).len r.1).sum =
      (((((routeFamMerged X p hpos TP ss rd S ξ)).1.lookup off).getD (.lit [])).refs.map
        fun r => ((𝐏𝐟 ξ)).len r.1).sum)) 1 ((𝐜𝐟 ξ)) 0
  hlifts : ∀ ξ, WordNodesFit (routeTL X) (routeEx X) (eraseDecorated ((𝐏𝐟 ξ))) (fun ρ J off =>
    ∀ q, J = .cup q ∨ J = .cap q →
    (nodeSlotLifts (routeTL X) (routeEx X) (eraseDecorated ((𝐏𝐟 ξ)))
        (turnCoords (routeEx X) (routeLetterCup X) (eraseDecorated ((𝐏𝐟 ξ)))) ρ J).take
        (decoSelLetters (routeEx X).letterOf ((𝐏𝐟 ξ))
          (normAt ((𝐏𝐟 ξ)).len ((wordKinds (routeStripL X) (routeTable X (routeTyping X)).transportLabel ((𝐜𝐟
            ξ))).getD off 0)
            ((((routeFamMerged X p hpos TP ss rd S ξ)).1.lookup off).getD (.lit [])))).length =
      runLifts (leftLift (routeTL X).σ (outLettersC (routeEx X) (eraseDecorated ((𝐏𝐟 ξ))) J) ρ)
        ((decoSelLetters (routeEx X).letterOf ((𝐏𝐟 ξ))
          (normAt ((𝐏𝐟 ξ)).len ((wordKinds (routeStripL X) (routeTable X (routeTyping X)).transportLabel ((𝐜𝐟
            ξ))).getD off 0)
            ((((routeFamMerged X p hpos TP ss rd S ξ)).1.lookup off).getD (.lit [])))).map (routeTL X).σ)) 1
    ((𝐜𝐟 ξ)) 0
  Xf : Input D → (routeTable X (routeTyping X)).FoldedExtraction
  hshapes : ∀ ξ, RouteOwnerShapes (routeTable X (routeTyping X)) (Xf ξ) (routeTableSide X).NT.listOne
    (routeTableSide X).NT.decoder (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
    (routeRail X) (routeTable X (routeTyping X)).transportLabel (p ξ)
  hcapR : ∀ ξ, ∀ v ∈ (respellState (p ξ)).1.2.2, ∀ r, v.1 = .inr r →
    RecipeCapsRead ((routeDeco X (p ξ)).words (respellState (p ξ))) ((routeDeco X (p ξ)).raOf (respellState (p ξ)))
      (routeRail X)
      (routeEx X) (routeLetterCup X) r
  hTin : ∀ ξ, ∀ v ∈ (respellState (p ξ)).1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r,
    (routeTableSide X).NT.listOne c.1 = true → ∀ j s,
    ((routeDeco X (p ξ)).segsAt (respellState (p ξ)) ((routeDeco X (p ξ)).raOf (respellState (p ξ)) c.2.1))[j]? =
      some s →
    segInFresh (routeTableSide X).NT ((routeDeco X (p ξ)).segsAt (respellState (p ξ))) c.1
      ((routeDeco X (p ξ)).raOf (respellState (p ξ)) c.2.1) ((routeDeco X (p ξ)).raOf (respellState (p ξ)) c.2.2) j =
        true →
    s.2.2.1 = false → ∀ leaf fr : ℕ → (routeRd X).Perms,
      ((routeDeco X (p ξ)).memOf (respellState (p ξ)) v s).eval leaf fr = 1
  hanc : ∀ {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {p₁ : MacroState}
    {lab : ℕ → List LabelSeg} {r : Recipe}, r.addresses.Nodup → r.TablesOnce p₁.1.1 listOne tsrc →
    r.Typed p₁.1.1 → r.LabelTyped lab p₁.1.1 listOne tsrc → Expr.TablesContinue p₁.1.1 listOne tsrc r →
    (∀ a, rail (dualLetter a) = rail a) → ∀ {e : (ℕ × ℕ) × Bool}, e.1 ∈ Expr.positions p₁.1.1 r →
    rail (Expr.letterOf p₁.1.1 e.1) = false →
    Expr.CutFree p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1 listOne tsrc rail r) r
        (Expr.anchorOf p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1 listOne tsrc rail r) lab r e) ∧
      Expr.CutLinked p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1 listOne tsrc rail r) r
        (Expr.anchorOf p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1 listOne tsrc rail r) lab r e) e ∧
      (Expr.anchorOf p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1 listOne tsrc rail r) lab r e).1 ∈
        Expr.positions p₁.1.1 r ∧
      ((Expr.anchorOf p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1 listOne tsrc rail r) lab r e ∈
            Expr.tgtEnds p₁.1.1 r ∧
          Expr.endOut lab (Expr.anchorOf p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1 listOne tsrc rail r) lab r e) =
            false) ∨
        Expr.FreeEnd p₁.1.1 listOne tsrc lab r
          (Expr.anchorOf p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1 listOne tsrc rail r) lab r e) ∨
        ∃ x ∈ Expr.circleCutsOf p₁.1.1 listOne tsrc rail r,
          Expr.anchorOf p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1 listOne tsrc rail r) lab r e = (x, false))
  hfree : ∀ {p₁ : MacroState}, TerminalState (routeTable X (routeTyping X)) p₁ →
    p₁.RouteTyped (routeTable X (routeTyping X)) (routeTyping X) →
    ∀ {v : MacroVertex}, v ∈ (respellState p₁).1.2.2 → ∀ {r : Recipe}, v.1 = .inr r →
    ∀ {ws : WordProgram} {ra : ℕ → ℕ} {cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)}
      {segs : ℕ → List (ℕ × Bool × Bool × ℕ)} {cw cv : ℕ → List AccTerm} {P : DecoProgram}
      {Xc : CompressedExpansion ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K)).signature}
      {letterCup : ∀ a : Letter, OExpr ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K)).signature [] [Xc.letterOf a, Xc.letterOf (dualLetter a)]}
      {carries : Fin ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K)).signature.coupons → Bool}
      {tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc}
      {tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)}
      {tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel ((routeDatumAt X (routeTyping X)).datum
        (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)) AccTerm)}
      {TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel ((routeDatumAt X (routeTyping X)).datum
        (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)) AccTerm) → Prop}
      {chartL : ℕ → Bool} {lab : ℕ → List LabelSeg},
      OwnerStartFacts (routeTableSide X).NT ws ra cutsAt segs cw cv P Xc letterCup carries tabOrig tabSteps tabV
        (routeRail X) TableOK (respellState p₁).1.1 (routeTableSide X).NT.listOne
        (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) chartL lab r →
      r.OccEmpty (respellState p₁).1.1 (routeTableSide X).NT.listOne →
      ∀ {s : (ℕ × ℕ) × Bool}, Expr.FreeEnd (respellState p₁).1.1 (routeTableSide X).NT.listOne
        (letterSrcAt (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) lab r s →
      routeRail X (Expr.letterOf (respellState p₁).1.1 s.1) = false →
      Expr.AnchorEnd (respellState p₁).1.1 (routeTableSide X).NT.listOne
        (routeTable X (routeTyping X)).transportLabel r s
  hd' : ∀ a, 𝐥𝐨𝐓 (dualLetter a) = (𝐂.datum 𝐟 𝐜).dual (𝐥𝐨𝐓 a)
  hcup : ∀ ρ a, I.coupon ρ (datumCup (𝐂₀.datum 𝐟 𝐜) (𝐂₀.lo a)) = datumCup (𝐂.datum 𝐟 𝐜) (𝐥𝐨𝐓 (𝐭𝐥 a ρ))
  couponLettersT : ∀ k g (su : SelWord (𝐂.datum 𝐟 𝐜)), su.letters = (𝐂.datum 𝐟 𝐜).signature.input k →
    (couponOut k g su).letters = (𝐂.datum 𝐟 𝐜).signature.output k
  hcoT : ∀ ρ k g (tu : TSel (routeReaders X)), TSel.letters tu = (𝐂₀.datum 𝐟 𝐜).signature.input k →
    couponOut (I.coupon ρ k) g
        ((TT).selWord (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) tu (leftLift
          (TT).σ ((𝐂₀.datum 𝐟 𝐜).signature.input k) ρ)) =
      (TT).selWord (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (couponOutL ρ k
        g tu) (leftLift (TT).σ ((𝐂₀.datum 𝐟 𝐜).signature.output k) ρ)
  hcoL : ∀ ρ k g (tu : TSel (routeReaders X)), TSel.letters tu = (𝐂₀.datum 𝐟 𝐜).signature.input k →
    TSel.letters (couponOutL ρ k g tu) = (𝐂₀.datum 𝐟 𝐜).signature.output k
  hA1 : (routeTwist X (routeTyping X)) 1 = 1
  hact : ∀ g, 𝔞 1 g = g
  htabU : ∀ l u v e, (routeTableSide X).table l u v = some e → Expr.Untwisted (TT).σ e
  forcedT : ∀ l, l ≠ trLabel → ∀ (u v : Word) (e : OExpr (𝐂₀.datum 𝐟 𝐜).signature (u.map 𝐂₀.lo) (v.map 𝐂₀.lo)),
    (routeTableSide X).table l u v = some e → ∀ (ρ : Equiv.Perm (ClassVariant D DL DR C)) (hU : Expr.Untwisted (TT).σ
      e),
      ForcedR (𝐂.datum 𝐟 𝐜) (routeTD_laws X (routeTyping X)) (LiftedLetters.typedImage I ρ e hU)
  lo : ℕ → Letter → Fin (𝐂.datum 𝐟 𝐜).letters
  tp : Letter → ℕ → Fin (𝐂.datum 𝐟 𝐜).signature.coupons
  tin : ∀ x N, (𝐂.datum 𝐟 𝐜).signature.input (tp x N) = [lo N x, cl N]
  tout : ∀ x N, (𝐂.datum 𝐟 𝐜).signature.output (tp x N) = [cl (tr x N), lo N x]
  capG : ∀ (N : ℕ) (y : Letter), OExpr (𝐂.datum 𝐟 𝐜).signature [lo N y, lo (tr y N) (dualLetter y)] []
  Q : Letter → Prop
  natural : ∀ x, Q x → ∀ N, (𝐂.datum 𝐟 𝐜).NaturalCoupon (routeTD_laws X (routeTyping X)) (tp x N)
  keeps : TransportKeepsS couponOut lo cl tp
  htrans : ∀ ξ, ∀ (a b : ℕ × Bool)
    (e : OExpr (𝐂₀.datum 𝐟 𝐜).signature ((portWordAt (eraseDecorated (𝐏𝐟 ξ)) a).map 𝐂₀.lo)
      ((portWordAt (eraseDecorated (𝐏𝐟 ξ)) b).map 𝐂₀.lo)),
    (routeTableSide X).table trLabel (portWordAt (eraseDecorated (𝐏𝐟 ξ)) a) (portWordAt (eraseDecorated (𝐏𝐟 ξ)) b) =
      some e →
    ∀ (ρ : Equiv.Perm (ClassVariant D DL DR C)) (hU : Expr.Untwisted (TT).σ e) (i : ℕ) (fb : Bool),
      pw (eraseDecorated PTX) i (!fb) =
        typedWordAt TT 𝐂₀.lo 𝐭𝐥 (portWordAt (eraseDecorated (𝐏𝐟 ξ)) a)
          (leftLift (TT).σ ((portWordAt (eraseDecorated (𝐏𝐟 ξ)) a).map 𝐂₀.lo) ρ) →
      TransportNodeT (R := 𝐂.datum 𝐟 𝐜) 𝐥𝐨𝐓 hd' PTX lo cl tr tp tin tout capG Q i (!fb)
        ⟨_, _, LiftedLetters.typedImage I ρ e hU⟩
  hroot : ∀ ξ, ∀ Y, (RDX Y) → ∃ (e₀ : OExpr (𝐂₀.datum 𝐟 𝐜).signature [] []) (ps : List ℕ),
    CExpr.expandVars XE (eraseDecorated (𝐏𝐟 ξ)) (𝐜𝐟 ξ) = some (⟨[], [], e₀⟩, ps) ∧
    ∃ ℓ : Expr.Labels (𝐂.datum 𝐟 𝐜).Perms (routeReaders X) e₀,
      (𝐂.datum 𝐟 𝐜).LiftConsistentNode (routeTD_laws X (routeTyping X)) (TT).dim (TT).σ ((TT).passage (routeTD_laws X
        (routeTyping X))) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
        1 e₀ ℓ ∧ Agrees (textLabelCode (routeTDatum X)) hrL e₀ ℓ ps Y ∧
      Agrees (textLabelCode (routeTDatum X)) hrL e₀ ℓ (wordCoords (eraseDecorated (𝐏𝐟 ξ)) XE (𝐰𝐩𝐟 ξ) (𝐜𝐟 ξ))
        (oracleTurns hrd (decoAlg PTX (DTX Y)) (ORX Y) (𝐜𝐟 ξ) 0)
  hO : ∀ ξ, ∀ Y, (RDX Y) → RouteOracleTyped (R₀ := 𝐂₀.datum 𝐟 𝐜) TT PTX (DTX Y) 𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟)
    (conj := 𝐜)) (routeRail X) (routeTableSide X).table
    (eraseDecorated (𝐏𝐟 ξ)) trLabel 𝐥𝐨𝐓 𝐭𝐥 (ORX Y) ((𝐈𝐫 ξ) Y) 1 (𝐜𝐟 ξ) 0
  hQs : ∀ ξ, ∀ Y, (RDX Y) → RouteStripFits Dᵢ (eraseDecorated (𝐏𝐟 ξ)) trLabel PTX (DTX Y) (ORX Y) (𝐂₀.lo_dual_datum
    (f := 𝐟) (conj := 𝐜)) (𝐜𝐟 ξ)
  hcore : ∀ ξ, CExpr.CoreTablesIn coreL (isIslandC closeL) (𝐜𝐟 ξ)
  hsc : ∀ l, Dᵢ.stripL l = true → coreL l = true
  hnat : ∀ ξ, ∀ g : CExpr (𝐂₀.datum 𝐟 𝐜).signature, IsLeafC g → (∀ k, g ≠ .occ k) →
    ∀ {E : Σ u v, OExpr (𝐂₀.datum 𝐟 𝐜).signature u v} {ps' : List ℕ},
    CExpr.expandVars XE (eraseDecorated (𝐏𝐟 ξ)) g = some (E, ps') →
      CouponsAll (NaturalAll TT (routeTwist X (routeTyping X)) (routeTD_laws X (routeTyping X)) (routeMat 𝐂₀ 𝐟 𝐜))
        E.2.2
  hunt : ∀ ξ, ∀ g : CExpr (𝐂₀.datum 𝐟 𝐜).signature, IsLeafC g → (∀ k, g ≠ .occ k) →
    ∀ {E : Σ u v, OExpr (𝐂₀.datum 𝐟 𝐜).signature u v} {ps' : List ℕ},
    CExpr.expandVars XE (eraseDecorated (𝐏𝐟 ξ)) g = some (E, ps') → Expr.Untwisted (TT).σ E.2.2
  hleaf : ∀ ξ, ∀ g : CExpr (𝐂₀.datum 𝐟 𝐜).signature, RouteWalkNode carries (isIslandC closeL) (𝐜𝐟 ξ) g →
    IsEvalLeaf carries (isIslandC closeL) g → ∀ {E : Σ u v, OExpr (𝐂₀.datum 𝐟 𝐜).signature u v} {qs : List ℕ},
    CExpr.expandVars XE (eraseDecorated (𝐏𝐟 ξ)) g = some (E, qs) →
      (TT).KeepsSelL (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) couponOutL
        (routeTD_laws X (routeTyping X)) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) 𝔞 E.2.2 ∧
        (∀ a ∈ E.1, ∀ l, M.isLine ((TT).lo l a)) ∧ ∀ a ∈ E.2.1, ∀ l, M.isLine ((TT).lo l a)
  harity : ∀ x, textBlockArity 𝐂 (routePerm X) 𝐂₀ (routeTD_laws X (routeTyping X)) (routeCodeLegs X) 𝐗
      (EvenDatumCore.routeWordsC (routeCutsOf X)) 𝐞 (st x) =
    ∑ j, LiftedLetters.textWidth (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (routeTD_laws X (routeTyping X)) (le_refl _)
      (𝕎 x).e₀ (CExpr.selectOf 𝐗 (𝕎 x).ws (𝕎 x).hE) j
  WL : WordLines M
  hsize : ∀ b, 0 < M.size b
  r₀ : ℕ
  nzr : NeZero r₀
  hqr : (routeTDatum X).slotWidth ≤ r₀
  dfl : Fin r₀
  lawsE : inst% (𝐂.datum 𝐟 𝐜).Laws
  ME : inst% MoritaLines (𝐂.datum 𝐟 𝐜) lawsE
  hsizeE : ∀ b, 0 < ME.size b
  Λ : Type
  instΛ : CommGroup Λ
  val : Λ →* (routeLetters X).K.Kˣ
  Tb : EvenTables ME hsizeE Λ val
  LB : LedgerOps Λ
  Gl : List ℕ
  dE : ℕ
  act_e : inst% Equiv.Perm (ClassVariant D DL DR C) → (𝐂.datum 𝐟 𝐜).Perms → (𝐂.datum 𝐟 𝐜).Perms
  envInP : inst% Program ((Input D) × List (Fin dE))
    (((CExpr (𝐂₀.datum 𝐟 𝐜).signature × DecoProgram) × List (Fin dE)) × EvenProg.TDBase Tb Gl)
    (prodBitEncoding (InputBits D) (listBitEncoding (finBitEncoding dE)))
    (EvenProg.envLInBits Tb LB Gl (R₀ := 𝐂₀.datum 𝐟 𝐜) (d := dE))
  letterP : Program (ℕ × Bool) ℕ PB NB
  letter_run : inst% ∀ x, letterP.run x = (𝐗.letterOf x).val
  codeE : inst% (𝐂.datum 𝐟 𝐜).Perms ↪ Fin dE
  d₀ : ℕ
  code₀ : inst% (𝐂₀.datum 𝐟 𝐜).Perms ↪ Fin d₀
  henv : inst% RouteEnvWalks 𝕎 envInP
  h₀ : inst% ∀ x, (𝕎 x).off₀ = 0
  islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB
  hisl : inst% ∀ t : CExpr (𝐂₀.datum 𝐟 𝐜).signature, islandTokProgram.run t.tokens = (isIslandC closeL) t
  topP : inst% Program ((Input D) × List (Fin (routeTDatum X).slotWidth)) (𝐂.datum 𝐟 𝐜).Perms
    (prodBitEncoding (InputBits D) (listBitEncoding (finBitEncoding (routeTDatum X).slotWidth))) permsBits
  htop : inst% ∀ x (a : Fin (𝔞𝔯 x) → Fin (routeTDatum X).slotWidth), topP.run (x, List.ofFn a) = 𝕥 x a
  W : inst% LabelSegment (InputBits D) (routeTDatum X).slotWidth r₀ 𝔞𝔯
  K : inst% LabelSegment (InputBits D) (routeTDatum X).slotWidth r₀ 𝔞𝔯
  Lg : inst% LabelSegment (InputBits D) (routeTDatum X).slotWidth r₀ 𝔞𝔯
  Ls : inst% LabelSegment (InputBits D) (routeTDatum X).slotWidth r₀ 𝔞𝔯
  Dg : inst% LabelSegment (InputBits D) (routeTDatum X).slotWidth r₀ 𝔞𝔯
  hW : inst% W.Congruent op fun x => 𝔻 x
  hK : inst% K.Congruent op fun x => 𝔻 x
  hLg : inst% Lg.Congruent op fun x => 𝔻 x
  hLs : inst% Ls.Congruent op fun x => 𝔻 x
  hDg : inst% Dg.Congruent op fun x => 𝔻 x
  G : inst% 𝐆𝐓
  ps : inst% List (Program 𝔈𝔓 (FoldDefs r₀) 𝔈𝔓𝔅 (foldDefsBits r₀))
  hparts : inst% ∀ x k (hk : k < ps.length), PreFacts op (G.Dz x) ((𝕃𝔸𝔹) x)
    ((𝔽𝕀𝔹) x ++ (restListProgram ps).run ((𝔼𝔓).run x))
    (((𝔽𝕀𝔹) x).length + ((ps.take k).map fun p => p.run ((𝔼𝔓).run x)).flatten.length)
    (ps[k].run ((𝔼𝔓).run x))
  rootCong : inst% ∀ x (i : Fin (𝐂.datum 𝐟 𝐜).slotWidth),
    LabelCongruence op (𝔻 x) (fun z => (rootLabels (le_refl _) hqr (𝕥 x z)).getD i dfl)
  blkL : inst% (Input D) → CExpr (𝐂₀.datum 𝐟 𝐜).signature → ℕ → ℕ → Equiv.Perm (ClassVariant D DL DR C) → Equiv.Perm
    (ClassVariant D DL DR C) → FoldDefs r₀
  blockLP : inst% Program (𝔈𝔓 × (ℕ × ℕ × Equiv.Perm (ClassVariant D DL DR C) × Equiv.Perm (ClassVariant D DL DR C)))
    (FoldDefs r₀)
    (prodBitEncoding 𝔈𝔓𝔅 (EvenProg.siteDBits (Equiv.Perm (ClassVariant D DL DR C)))) (foldDefsBits r₀)
  blockL : inst% ∀ x s' q' v, SubAt (𝕎 x).c 0 0 s' q' v → IsEvalLeaf carries (isIslandC closeL) s' → ∀ (ρ σ : Equiv.Perm
    (ClassVariant D DL DR C)),
    blockLP.run ((𝔼𝔓).run x, (EvenProg.rootAt q' s', (𝕆𝔓).run ((𝔼𝔓).run x, q'), ρ, σ)) =
      blkL x s' (EvenProg.rootAt q' s') ((𝕆𝔓).run ((𝔼𝔓).run x, q')) ρ σ
  lenL : inst% ∀ x c t off ρ σ, (blkL x c t off ρ σ).length = rowWidth M.blocks (𝒱).classes
  unionsL : ∀ x c t off ρ σ, ∀ df ∈ blkL x c t off ρ σ, df.2 = none
  leaves : inst% ∀ x v t, RowVisitsAt (textLabelCode (𝐂.datum 𝐟 𝐜)) 𝔞 (𝕎 x).inProgram (𝕎 x).outP (𝕎 x).ws (𝔸 x) (ℍ x)
    carries (isIslandC closeL) (ℝ x) v t →
  IsEvalLeaf carries (isIslandC closeL) v.node → ∀ (σ : Equiv.Perm (ClassVariant D DL DR C)) (B : ℕ) (rel : ℕ → (Fin
    (𝔞𝔯 x) → Fin (routeTDatum X).slotWidth) → Prop),
    (∀ j < ((𝔽𝕀𝔹) x ++ (restListProgram ps).run ((𝔼𝔓).run x)).length,
      rel j = FoldRel (G.Dz x) (fun _ _ => False) ((𝕃𝔸𝔹) x) ((𝔽𝕀𝔹) x ++ (restListProgram ps).run ((𝔼𝔓).run x)) j) →
    ((𝔽𝕀𝔹) x ++ (restListProgram ps).run ((𝔼𝔓).run x)).length ≤ B →
    BlockRel M.blocks (𝒱).classes (rel := rel) B
      (fun col z => v.suppAt WL (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (routeReaders X) (routeTD_readerCount_lifted X
        (routeTyping X) _ _ (routePerm X)) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) 𝔞 couponOutL
        hsize (textLabelCode (𝐂.datum 𝐟 𝐜)) hrd hrL 𝐗 (𝕎 x).ws (𝕎 x).wp (SelAlg.explicit (routeTDatum X)) (𝕆 x) (𝔸 x)
          (G.Dz x) col z)
      (fun col K z => v.outCls (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (routeReaders X) (routeTD_readerCount_lifted X
        (routeTyping X) _ _ (routePerm X)) (textLabelCode (𝐂.datum 𝐟 𝐜)) 𝔞
        (𝕎 x).inProgram (𝕎 x).outP (𝕎 x).ws (𝔸 x) (ℍ x) 𝒱 (G.Dz x) col K z) →
      DenotesAt (G.Dz x) ((𝕃𝔸𝔹) x) B (blkL x v.node (EvenProg.rootAt t v.node) v.off v.ρ σ) rel
  couponLetters : inst% ∀ ρ k g (tu : TSel (routeReaders X)), tu.letters = ((𝐂₀).datum 𝐟 𝐜).signature.input k →
    (couponOutL ρ k g tu).letters = ((𝐂₀).datum 𝐟 𝐜).signature.output k
  couponOutLM : inst% Equiv.Perm (ClassVariant D DL DR C) → Fin (routeSignatureM 𝐂₀ 𝐟 𝐜).coupons →
    (routeTDatum X).Perms → TSel (routeReaders X) → TSel (routeReaders X)
  hco : inst% ∀ ρ k g tu, couponOutLM ρ (((𝐂₀).datum 𝐟 𝐜).embedIdx k) g tu = couponOutL ρ k g tu
  φK : (routeLetters X).K.K →+* (routeLetters X).K.K
  hφ : ∀ x, (routeLetters X).K.complexEmbedding (φK x) = (routeLetters X).K.complexEmbedding x
  hexp : inst% ∀ x, CExpr.expandVars 𝐗 (EvenDatumCore.routeWordsC (routeCutsOf X) (st x)) (𝐞 (st x)) =
    CExpr.expandVars 𝐗 (𝕎 x).ws (𝕎 x).c
  hliveA : inst% ∀ ξ Y, RouteDom (routeReaders X) (textLabelCode (routeTDatum X)) (fun k ρ => (𝐂.datum 𝐟 𝐜).LiftNatural
    (routeTD_laws X (routeTyping X))
      (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).dim (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).σ ((routeLiftedU 𝐂 𝐟 𝐜
      (routePerm X) 𝐂₀).passage (routeTD_laws X (routeTyping X)))
      (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) ρ k) (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗
      (eraseDecorated (𝐏𝐟 ξ))) (𝐜𝐟 ξ) Y → ∀ ℓ,
    (𝐂.datum 𝐟 𝐜).LiftConsistentNode (routeTD_laws X (routeTyping X)) (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).dim
      (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).σ
        ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).passage (routeTD_laws X (routeTyping X))) (routeMat 𝐂₀ 𝐟 𝐜)
        (routeTwist X (routeTyping X)) 𝔞 (routeReaders X) 1 (e₀f ξ) ℓ →
      Agrees (textLabelCode (routeTDatum X)) hrL (e₀f ξ) ℓ (psf ξ) Y →
      twRecord (𝐂.datum 𝐟 𝐜) (routeTD_laws X (routeTyping X)) (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (routeMat 𝐂₀ 𝐟
      𝐜) (routeTwist X (routeTyping X)) (routeReaders X)
          ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).liftedReader (routeReaders X) (routeTD_readerCount_lifted X
          (routeTyping X) _ _ (routePerm X))) (e₀f ξ) ℓ ≠ 0 →
        Agrees (textLabelCode (routeTDatum X)) hrL (e₀f ξ) ℓ (wordCoords (eraseDecorated (𝐏𝐟 ξ)) 𝐗 (𝐰𝐩𝐟 ξ) (𝐜𝐟 ξ))
          (oracleTurns hrd (decoAlg (typedDecoProgram (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗.letterOf 𝐭𝐥 (𝐏𝐟 ξ))
              (rwDT 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
              (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) 𝐗 𝐥𝐨𝐓
              𝐮𝐧 𝐡𝐜𝐔 (routeSlotTwistR X) (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐦𝐤𝐟 ξ) (𝐖𝐬𝐟 ξ) (𝐃₀𝐟 ξ) Y))
            (rwOr 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
            (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) 𝐗
            𝐡𝐫₀ (routeSlotTwistR X) (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐓𝐦𝐟 ξ) (𝐖𝐨𝐟 ξ) (𝐰𝐩𝐟 ξ) Y) (𝐜𝐟 ξ) 0)

set_option maxHeartbeats 200000
/-- **The parts of the support witness at the route from its data** (`RouteWitnessParts.ofRouteData`). -/
def RouteWitnessData.parts {st p : Input D → MacroState} (R : RouteWitnessData X st p) : RouteWitnessParts X st :=
  RouteWitnessParts.ofRouteData X st p (hpos := R.hpos) (TP := R.TP) (ss := R.ss) (rd := R.rd) (S := R.S) (hq₀ := R.hq₀)
    (hrd := R.hrd) (hrL := R.hrL) (M := R.M) (hML := R.hML) (hcol := R.hcol) (hrow := R.hrow) (op := R.op)
    (hop := R.hop) (couponOutL := R.couponOutL) (carries := R.carries) (closeL := R.closeL) (leafFlag := R.leafFlag)
    (I := R.I)
    (couponOut := R.couponOut) (cl := R.cl) (tr := R.tr) (trLabel := R.trLabel) (Bm := R.Bm) (Tr := R.Tr) (NT := R.NT)
    (states := R.states) (Dᵢ := R.Dᵢ) (coreL := R.coreL) (e₀f := R.e₀f) (psf := R.psf) (hEf := R.hEf) (laws₀ := R.laws₀)
    (hcount := R.hcount) (hfam := R.hfam) (hmal := R.hmal) (hcoK := R.hcoK) (hst := R.hst) (hc := R.hc) (htm := R.htm)
    (hsplit := R.hsplit) (hlifts := R.hlifts) (Xf := R.Xf) (hshapes := R.hshapes) (hcapR := R.hcapR) (hTin := R.hTin)
    (hanc := R.hanc) (hfree := R.hfree) (hd' := R.hd') (hcup := R.hcup) (couponLettersT := R.couponLettersT)
    (hcoT := R.hcoT) (hcoL := R.hcoL) (hA1 := R.hA1) (hact := R.hact) (htabU := R.htabU) (forcedT := R.forcedT)
    (lo := R.lo) (tp := R.tp) (tin := R.tin) (tout := R.tout) (capG := R.capG) (Q := R.Q) (natural := R.natural)
    (keeps := R.keeps) (htrans := R.htrans) (hroot := R.hroot) (hO := R.hO) (hQs := R.hQs) (hcore := R.hcore)
    (hsc := R.hsc) (hnat := R.hnat) (hunt := R.hunt) (hleaf := R.hleaf) (harity := R.harity) (WL := R.WL)
    (hsize := R.hsize) (r₀ := R.r₀) (nzr := R.nzr) (hqr := R.hqr) (dfl := R.dfl) (lawsE := R.lawsE) (ME := R.ME)
    (hsizeE := R.hsizeE) (Λ := R.Λ) (instΛ := R.instΛ) (val := R.val) (Tb := R.Tb) (LB := R.LB) (Gl := R.Gl)
    (dE := R.dE) (act_e := R.act_e) (envInP := R.envInP) (letterP := R.letterP) (letter_run := R.letter_run)
    (codeE := R.codeE) (d₀ := R.d₀) (code₀ := R.code₀) (henv := R.henv) (h₀ := R.h₀) (islandTokProgram := R.islandTokProgram)
    (hisl := R.hisl) (topP := R.topP) (htop := R.htop) (W := R.W) (K := R.K) (Lg := R.Lg) (Ls := R.Ls)
    (Dg := R.Dg) (hW := R.hW) (hK := R.hK) (hLg := R.hLg) (hLs := R.hLs)
    (hDg := R.hDg) (ps := R.ps) (hparts := R.hparts) (rootCong := R.rootCong) (blkL := R.blkL) (blockLP := R.blockLP)
    (blockL := R.blockL) (lenL := R.lenL) (unionsL := R.unionsL) (G := R.G) (leaves := R.leaves)
    (couponLetters := R.couponLetters) (couponOutLM := R.couponOutLM) (hco := R.hco) (φK := R.φK)
    (hφ := R.hφ) (hexp := R.hexp) (hliveA := R.hliveA)

end Route

end SymPlGH.Record.Direct
