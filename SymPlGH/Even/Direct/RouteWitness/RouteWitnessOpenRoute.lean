module

public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessOpenOf
public import SymPlGH.Evaluation.Odd.Record.Core.CoreShapeCap
public import SymPlGH.Even.Direct.Route.RouteHandleRouteKL
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessOpenInStruct

/-!
# The premises of the data of the support witness at the route from its inputs

See Lemmas 14.36 and 14.37, with Lemma 12.4.

The premises of the data of the support witness (`RouteWitnessOpen`) are given by `routeWitnessOpenOf` from the number
`nP` of the labels of the fold, the programs and facts of the five label segments and the remaining premises
`RouteWitnessOpenRest`; these inputs form `RouteWitnessOpenIn` (`RouteWitnessOpenIn.toOpen`). At the route the number
is the number of the probe rows of the probe tables of the entry followed by the range of the codes of the shapes of
the readings of the island cores (`shapeCap`), so the bound of the labels lies above both (`routeFoldR_shapeCap_le`,
`routeFoldR_probes_lt`), and the inputs at the data of the route give the premises at the data of the route
(`routeWitnessOpenRoute`).
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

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

set_option quotPrecheck false
set_option hygiene false
without_info_trees
local notation "Recipe" => SymPlGH.Record.Direct.Expr
without_info_trees
local notation "𝐂" => routeTD X (routeTyping X)
without_info_trees
local notation "𝐂₀" => routeDatumAt X (routeTyping X)
without_info_trees
local notation "𝐟" => rangeSection (routeLetters X).K
without_info_trees
local notation "𝐜" => starRingEnd (routeLetters X).K.K
without_info_trees
local notation "𝐗" => (routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table
without_info_trees
local notation "𝐞" => (routeDatumAt X (routeTyping X)).routeCC (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeTable X (routeTyping X)) (routeRail X) (routeTableSide X).table
  (routeTableSide X).NT (routeCutsOf X)
without_info_trees
local notation "𝔞" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
without_info_trees
local notation "𝔱𝔰" => copySigma (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
without_info_trees
local notation "𝔥𝔄" => routeTwist_laws X (routeTyping X)
without_info_trees
local notation "𝔥𝔗" => routeTD_twistsLetters X (routeTyping X) (routePerm X) (fun _ => rfl)
  (tablePerm_dual D DL DR C X.fixed X.finite) (routeTD_laws X (routeTyping X))
without_info_trees
local notation "𝔪" => tablePerm_dual D DL DR C X.fixed X.finite
without_info_trees
local notation "𝔥𝔄₁" => (routeTwist_laws X (routeTyping X)).one
without_info_trees
local notation "𝔣₀" => routeDatum_rangeSection X (routeTyping X)
without_info_trees
local notation "𝔣₁" => routeTD_rangeSection X (routeTyping X)
without_info_trees
local notation "LO" => (routeTableSide X).NT.listOne
without_info_trees
local notation "TS" => letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
without_info_trees
local notation "CR" ξ:max => cutReadsOf (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
  (routeDeco X (p ξ)) hpos (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
  (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
  (respellState (p ξ)) (TP ξ) (ss ξ) (rd ξ)
without_info_trees
local notation "𝐏𝐟" => routeFamPf X p hpos TP ss rd S
without_info_trees
local notation "𝐜𝐟" => routeFamCf X p hpos S
without_info_trees
local notation "𝐦𝐤𝐟" => routeFamMk X p
without_info_trees
local notation "𝐓𝐦𝐟" => routeFamTm X p hpos TP ss rd S
without_info_trees
local notation "𝐖𝐬𝐟" => routeFamWs X p hpos TP ss rd
without_info_trees
local notation "𝐖𝐨𝐟" => routeFamWo X p hpos TP ss rd S
without_info_trees
local notation "𝐰𝐩𝐟" => routeFamWp X p hpos TP ss rd S
without_info_trees
local notation "𝐃₀𝐟" => routeFamD₀ X p hpos
without_info_trees
local notation "𝐫𝐎𝐟𝐟" => fun ξ => routeFamRefOff X (p ξ) (CR ξ) (S ξ)
without_info_trees
local notation "PCW[" p ", " S "]" =>
  compactDecoW (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts
without_info_trees
local notation "PHI[" p ", " S "]" =>
  phiTableW (fun _ => routeRecipeDatum X p) (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts
without_info_trees
local notation "𝐭𝐥" => routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X)
without_info_trees
local notation "𝐥𝐨𝐓" => (routeTD X (routeTyping X)).lo
without_info_trees
local notation "𝐮𝐧" => routeUntyped X (routeTyping X)
without_info_trees
local notation "𝐡𝐮𝐧" => fun b => (routeUntyped_readerCount X (routeTyping X) 𝐟 𝐜 b).symm
without_info_trees
local notation "𝐡𝐮𝐧𝐥𝐨" => routeUntyped_lo X (routeTyping X) 𝐟 𝐜 (routePerm X)
without_info_trees
local notation "𝐡𝐜𝐔" => routeUntyped_readerCount X (routeTyping X) 𝐟 𝐜
without_info_trees
local notation "𝐡𝐫₀" => routeTD_readerCount_lifted X (routeTyping X) 𝐟 𝐜 (routePerm X)
without_info_trees
local notation "𝐡𝐥𝐨" => routeWord_hlo X
without_info_trees
local notation "𝐡𝐝𝐮" => routeWord_hdual X
without_info_trees
local notation "𝐡𝐦𝐚" => routeWord_hmate X
without_info_trees
local notation "𝐬𝐭𝐚" ξ:max => routeStart (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (𝐏𝐟 ξ)) (𝐜𝐟 ξ)
  (𝐦𝐤𝐟 ξ) (labelDefault 𝐗 (𝐏𝐟 ξ))
without_info_trees
local notation "𝐲₀" => ([] : List (Fin (textLabelCount (routeTDatum X))))
without_info_trees
local notation "𝐐𝐰" => fun ξ => StripPairW (eraseDecorated (𝐏𝐟 ξ)) (routeStripL X)
without_info_trees
local notation "𝐡𝐫𝐮𝐧" => fun ξ => buildTurns_letterNodes _ _ _ _ _ _ hpos _ _ _ _ _ _ _ (baseFacts_route X (hst ξ).hT
  (hst ξ).hprobes (hst ξ).typed (hst ξ).hlabels (hst ξ).hLC) (cutGraphCorrect_route X (hst ξ).hT (hst ξ).hprobes (hst
    ξ).typed (hst ξ).hlabels (hst ξ).hLC hpos) (partnersClosed_route X (hst ξ).hT (hst ξ).hprobes (hst ξ).typed (hst
      ξ).hlabels (hst ξ).hLC) (startsFacts_route X (hst ξ).hT (hst ξ).hprobes (hst ξ).typed (hst ξ).hlabels (hst
        ξ).hLC).ports (startsFacts_route X (hst ξ).hT (hst ξ).hprobes (hst ξ).typed (hst ξ).hlabels (hst ξ).hLC).rails
          (startsFacts_route X (hst ξ).hT (hst ξ).hprobes (hst ξ).typed (hst ξ).hlabels (hst ξ).hLC).off (fun _ _ _ hr
            _ ha => (recipeWords_route X (hst ξ).hT (hst ξ).hprobes (hst ξ).typed (hst ξ).hlabels (hst ξ).hLC hr ha).1)
              (TP ξ) (hst ξ).hss (hst ξ).hrd
without_info_trees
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
local notation "𝐡𝐫𝐞𝐜𝐢𝐩𝐞" => fun ξ => routeRecipeLetters_started X (hT := (hst ξ).hT) (hprobes := (hst ξ).hprobes)
  (typed := (hst ξ).typed) (hlabels := (hst ξ).hlabels) (hLC := (hst ξ).hLC) (hshapes := hshapes ξ) (hstarts :=
    routeOwnerStarts_route X (hT := (hst ξ).hT) (hprobes := (hst ξ).hprobes) (typed := (hst ξ).typed) (hlabels := (hst
      ξ).hlabels) (hLC := (hst ξ).hLC) (hshapes := hshapes ξ) (letterCup := routeLetterCup X) (hcapR := hcapR ξ) (hTin
        := hTin ξ)) (hanc := hanc) (hfree := hfree)
without_info_trees
local notation "𝐡𝐞𝐱𝐭" => fun ξ => routeFam_hext X (p := p ξ) (cr := CR ξ) (S := S ξ) (origs := routeOriginTable X (p ξ)
  hpos)
without_info_trees
local notation "𝐡𝐝𝐞𝐜" => fun ξ => routeFam_hdec X (p := p ξ) (cr := CR ξ) (S := S ξ)
without_info_trees
local notation "𝐡𝐛𝐚𝐬𝐞" => fun ξ => routeFam_hbase X (p := p ξ) (cr := CR ξ) (S := S ξ) (origs := routeOriginTable X (p
  ξ) hpos)
without_info_trees
local notation "𝐡𝐳𝐞𝐫𝐨" => fun ξ => routeFam_hzero X (p := p ξ) (hpos := hpos)
without_info_trees
local notation "𝐡𝐟𝐢𝐭" => fun ξ => routeFam_hkind X (hT := (hst ξ).hT) (hprobes := (hst ξ).hprobes) (typed := (hst
  ξ).typed) (hlabels := (hst ξ).hlabels) (hLC := (hst ξ).hLC) (hcaps := (hst ξ).hcaps) (hcups := (hst ξ).hcups) (hpos
    := hpos) (hS := (hst ξ).hS) (TP := TP ξ) (hss := (hst ξ).hss) (hrd := (hst ξ).hrd) (tl := 𝐭𝐥) (loT := 𝐥𝐨𝐓)
      (hreaders₀ := 𝐡𝐫₀) (hdual := 𝐡𝐝𝐮) (hlo := 𝐡𝐥𝐨) (hE := hEf ξ)
without_info_trees
local notation "𝐡𝐮𝐧𝐦" => fun ξ => routeFam_hunm X (p := p ξ) (cr := CR ξ) (S := S ξ) (hpos := hpos) (origs :=
  routeOriginTable X (p ξ) hpos) (hT := (hst ξ).hT) (hprobes := (hst ξ).hprobes) (typed := (hst ξ).typed) (hlabels :=
    (hst ξ).hlabels) (hLC := (hst ξ).hLC) (hshp := (hst ξ).hshp) (hPcT := routeFam_hPcT X (p := p ξ) (cr := CR ξ) (S :=
      S ξ) (hpos := hpos) (origs := routeOriginTable X (p ξ) hpos) (hT := (hst ξ).hT) (hprobes := (hst ξ).hprobes)
        (typed := (hst ξ).typed) (hlabels := (hst ξ).hlabels) (hLC := (hst ξ).hLC) (hS := (hst ξ).hS) (hrun := 𝐡𝐫𝐮𝐧 ξ)
          (horig := 𝐡𝐨𝐫𝐢𝐠 ξ)) (Tl := routeTL X) (tl := 𝐭𝐥) (hreaders₀ := 𝐡𝐫₀) (hdual := 𝐡𝐝𝐮) (wp := 𝐰𝐩𝐟 ξ)
without_info_trees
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
local notation "𝐡𝐭𝐲𝐩𝐞𝐝" => fun ξ => routeFam_htyped X (p := p ξ) (cr := CR ξ) (S := S ξ) (hpos := hpos) (origs :=
  routeOriginTable X (p ξ) hpos) (Tl := routeTL X) (hτ := routeSlotTwistR X) (hmate := 𝐡𝐦𝐚) (letterCup :=
    routeLetterCup X) (st := 𝐬𝐭𝐚 ξ) (code := textLabelCode (routeTDatum X)) (y := 𝐲₀) (htm := htm ξ) (hsplit := hsplit
      ξ) (hlifts := hlifts ξ)
without_info_trees
local notation "𝐡𝐬𝐝" => routeWord_hsd X
without_info_trees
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
local notation "XE" => datumExpansionAt (R := 𝐂₀.datum 𝐟 𝐜) 𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X)
  (routeTableSide X).table
without_info_trees
local notation "TT" => routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀
without_info_trees
local notation "PTX" => typedDecoProgram (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀)
  (datumExpansionAt (R := 𝐂₀.datum 𝐟 𝐜) 𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) (routeTableSide
    X).table).letterOf 𝐭𝐥 (𝐏𝐟 ξ)
without_info_trees
local notation "DTX" Y => rwDT 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
  (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) (datumExpansionAt (R
    := 𝐂₀.datum 𝐟 𝐜)
  𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) (routeTableSide X).table) 𝐥𝐨𝐓 𝐮𝐧
  𝐡𝐜𝐔 (routeSlotTwistR X) (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐦𝐤𝐟 ξ) (𝐖𝐬𝐟 ξ) (𝐃₀𝐟 ξ) Y
without_info_trees
local notation "RDX" Y => RouteDom (routeReaders X) (textLabelCode (routeTDatum X)) (fun k ρ => (𝐂.datum 𝐟
  𝐜).LiftNatural (routeTD_laws X (routeTyping X))
  (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).dim (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).σ ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X)
    𝐂₀).passage (routeTD_laws X (routeTyping X)))
  (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) ρ k) (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀)
    (datumExpansionAt (R := 𝐂₀.datum 𝐟 𝐜)
    𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) (routeTableSide X).table)
  (eraseDecorated (𝐏𝐟 ξ))) (𝐜𝐟 ξ) Y
without_info_trees
local notation "ORX" Y => rwOr 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
  (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) (datumExpansionAt (R
    := 𝐂₀.datum 𝐟 𝐜)
  𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) (routeTableSide X).table)
  𝐡𝐫₀ (routeSlotTwistR X) (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐓𝐦𝐟 ξ) (𝐖𝐨𝐟 ξ) (𝐰𝐩𝐟 ξ) Y
without_info_trees
local notation "HCX" Y => rw_hc 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
  (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) (datumExpansionAt (R
    := 𝐂₀.datum 𝐟 𝐜)
  𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) (routeTableSide X).table) 𝐭𝐥 𝐥𝐨𝐓
  𝐮𝐧 𝐡𝐮𝐧𝐥𝐨 𝐡𝐜𝐔 (routeSlotTwistR X) (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐦𝐤𝐟 ξ) (𝐖𝐬𝐟 ξ) (𝐃₀𝐟 ξ) 𝐡𝐥𝐨 𝐡𝐝𝐮 𝐡𝐦𝐚 Y
without_info_trees
local notation "HRX" Y => rw_hr 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
  (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) (datumExpansionAt (R
    := 𝐂₀.datum 𝐟 𝐜)
  𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) (routeTableSide X).table) 𝐭𝐥 𝐥𝐨𝐓
  𝐮𝐧 𝐡𝐮𝐧 𝐡𝐮𝐧𝐥𝐨 𝐡𝐜𝐔 (routeSlotTwistR X) (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐦𝐤𝐟 ξ) (𝐖𝐬𝐟 ξ) (𝐃₀𝐟 ξ) 𝐡𝐥𝐨 𝐡𝐝𝐮 Y
without_info_trees
local notation "𝐈𝐁" ξ:max Y:max => routeBaseIr X (𝐏𝐟 ξ) (𝐜𝐟 ξ) (routeFamInputMerged X (p ξ) hpos (CR ξ) (S ξ)) Y
without_info_trees
local notation "HOX" Y => tdHoutLR (R₀ := 𝐂₀.datum 𝐟 𝐜) (routeTD_laws X (routeTyping X)) (routeLiftedU 𝐂 𝐟 𝐜 (routePerm
  X) 𝐂₀) (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) 𝐮𝐧 𝐡𝐮𝐧
  𝔞 _ _ 𝐡𝐮𝐧𝐥𝐨 (routeActsOnSortsR X) (HCX Y) I 𝐂₀.lo (routeTableSide X).table (eraseDecorated (𝐏𝐟 ξ)) couponOut cl tr
    trLabel hrd couponOutL (textLabelCode (routeTDatum X))
  (datumExpansionAt (R := 𝐂₀.datum 𝐟 𝐜) 𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) (routeTableSide
    X).table).letterOf (𝐏𝐟 ξ) Dᵢ.stripL
  (routeBaseOr X (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐓𝐦𝐟 ξ) (𝐖𝐨𝐟 ξ) leafFlag Y) (𝐈𝐁 ξ Y)
without_info_trees
local notation "ALX" Y => rwAL 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
  (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) (datumExpansionAt (R
    := 𝐂₀.datum 𝐟 𝐜)
  𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) (routeTableSide X).table) 𝐭𝐥 𝐥𝐨𝐓
  𝐮𝐧 𝐡𝐮𝐧 𝐡𝐮𝐧𝐥𝐨 (routeActsOnSortsR X) 𝐡𝐜𝐔 (routeSlotTwistR X) (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐦𝐤𝐟 ξ) (𝐖𝐬𝐟 ξ) (𝐃₀𝐟 ξ) 𝐡𝐥𝐨 𝐡𝐝𝐮 𝐡𝐦𝐚 Y
without_info_trees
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
without_info_trees
local notation "𝐈𝐫" ξ:max => routeFamIr X (p ξ) hpos (CR ξ) (S ξ) 𝐡𝐫₀
without_info_trees
local notation "𝐇𝐨𝐮𝐭" => fun ξ Y => fun t y off ρ σ => (HOX Y) t y off ρ σ
without_info_trees
local notation "𝐨𝐜𝐜" => fun ξ k hk => routeFam_hocc X (p ξ) hpos _ _ k hk
without_info_trees
local notation "𝐭𝐯𝐘" => routeFam_htvY X (hrd := hrd) (M := M) (tl := 𝐭𝐥) (loT := 𝐥𝐨𝐓) (un := 𝐮𝐧) (hcount := 𝐡𝐜𝐔)
  (hreaders₀ := 𝐡𝐫₀) (Pf := 𝐏𝐟) (cf := 𝐜𝐟) (mkf := 𝐦𝐤𝐟) (Tmf := 𝐓𝐦𝐟) (Wsf := 𝐖𝐬𝐟) (Wof := 𝐖𝐨𝐟) (wpf := 𝐰𝐩𝐟) (D₀f
    := 𝐃₀𝐟) (refOff := 𝐫𝐎𝐟𝐟) (hext := 𝐡𝐞𝐱𝐭) (hdec := 𝐡𝐝𝐞𝐜) (hbase := 𝐡𝐛𝐚𝐬𝐞) (hsd := 𝐡𝐬𝐝) (htyped := 𝐡𝐭𝐲𝐩𝐞𝐝) (hfit :=
      𝐡𝐟𝐢𝐭) (hstart := 𝐡𝐬𝐭𝐚𝐫𝐭) (hEf := hEf) (hlo := 𝐡𝐥𝐨) (hdual := 𝐡𝐝𝐮)
without_info_trees
local notation "𝐫𝐚𝐢𝐥𝐘" => routeFam_hrailY X (hrd := hrd) (M := M) (tl := 𝐭𝐥) (loT := 𝐥𝐨𝐓) (un := 𝐮𝐧) (hcount :=
  𝐡𝐜𝐔) (hreaders₀ := 𝐡𝐫₀) (Pf := 𝐏𝐟) (cf := 𝐜𝐟) (mkf := 𝐦𝐤𝐟) (Tmf := 𝐓𝐦𝐟) (Wsf := 𝐖𝐬𝐟) (Wof := 𝐖𝐨𝐟) (wpf :=
    𝐰𝐩𝐟) (D₀f := 𝐃₀𝐟) (refOff := 𝐫𝐎𝐟𝐟) (hext := 𝐡𝐞𝐱𝐭) (hdec := 𝐡𝐝𝐞𝐜) (hbase := 𝐡𝐛𝐚𝐬𝐞) (hsd := 𝐡𝐬𝐝) (htyped := 𝐡𝐭𝐲𝐩𝐞𝐝)
      (hfit := 𝐡𝐟𝐢𝐭) (hunm := 𝐡𝐮𝐧𝐦) (hzero := 𝐡𝐳𝐞𝐫𝐨) (hEf := hEf) (hlo := 𝐡𝐥𝐨) (hdual := 𝐡𝐝𝐮)
without_info_trees
local notation "𝐟𝐢𝐭𝐘" => fun ξ => rwOracleFits_strip (C := 𝐂) (f := 𝐟) (conj := 𝐜) (s := routePerm X) (C₀ := 𝐂₀) (A :=
  routeTwist X (routeTyping X)) (act := 𝔞) (readers := routeReaders X) (hreaders := routeTD_readerCount_lifted X
    (routeTyping X) _ _ (routePerm X)) (code := textLabelCode (routeTDatum X)) (X := 𝐗) (tl := 𝐭𝐥) (loT := 𝐥𝐨𝐓) (un :=
      𝐮𝐧) (hcount := 𝐡𝐜𝐔) (hreaders₀ := 𝐡𝐫₀) (hτ := routeSlotTwistR X) (P := 𝐏𝐟 ξ) (c := 𝐜𝐟 ξ) (mk := 𝐦𝐤𝐟 ξ)
        (Tm := 𝐓𝐦𝐟 ξ) (Ws := 𝐖𝐬𝐟 ξ) (Wo := 𝐖𝐨𝐟 ξ) (wp := 𝐰𝐩𝐟 ξ) (D₀ := 𝐃₀𝐟 ξ) (stripL := routeStripL X) (hE := hEf ξ)
          (hfit := 𝐡𝐟𝐢𝐭 ξ) (Dom := fun Y => RDX Y) (hQw := 𝐡𝐐𝐰 ξ)
without_info_trees
local notation "𝔡𝔣" => routeFamDflt X
    (Pf := 𝐏𝐟) (cf := 𝐜𝐟) (hEf := hEf) (hpos := hcount)
without_info_trees
local notation "𝔥𝔠𝔩" => routeFam_hclosed X (hrd := hrd) (M := M) (hop := hop)
    (Pf := 𝐏𝐟) (cf := 𝐜𝐟) (hEf := hEf) (laws₀ := laws₀) (hML := hML) (hcol := hcol)
    (hmal := hmal) (hfam := hfam)
without_info_trees
local notation "𝔥𝔡" => routeFam_hD X (hrd := hrd) (M := M)
    (Pf := 𝐏𝐟) (cf := 𝐜𝐟) (hEf := hEf) (laws₀ := laws₀) (hML := hML) (hcol := hcol)
    (hmal := hmal) (hfam := hfam)
without_info_trees
local notation "𝔥𝔯𝔡" => routeFam_hRD X (hrd := hrd) (M := M)
    (Pf := 𝐏𝐟) (cf := 𝐜𝐟) (hEf := hEf)
without_info_trees
local notation "𝔥𝔴𝔟" => routeFam_hwb X (Pf := 𝐏𝐟) (wpf := 𝐰𝐩𝐟) (hwp := (fun _ => rfl))
without_info_trees
local notation "𝔥𝔴𝔫" => routeFam_hwn X (Pf := 𝐏𝐟) (wpf := 𝐰𝐩𝐟) (hwp := (fun _ => rfl))
without_info_trees
local notation "𝔥𝔠₀" => routeFam_hcover₀ X (M := M)
    (Pf := 𝐏𝐟) (cf := 𝐜𝐟) (hEf := hEf) (wpf := 𝐰𝐩𝐟) (hwp := (fun _ => rfl)) (hML := hML)
without_info_trees
local notation "𝔥𝔠𝔳" => routeFam_hcover X (M := M) (Pf := 𝐏𝐟) (wpf := 𝐰𝐩𝐟) (hwp := (fun _ => rfl)) (hML :=
  hML)
without_info_trees
local notation "𝔥𝔠𝔭" => routeFam_hcoup X (M := M) (un := 𝐮𝐧) (hun := 𝐡𝐮𝐧) (hunlo := 𝐡𝐮𝐧𝐥𝐨)
    (Pf := 𝐏𝐟) (cf := 𝐜𝐟) (hEf := hEf)
    (dflt := 𝔡𝔣) (hpos := hcount) (hco := hcoK) (hocc := 𝐨𝐜𝐜)
without_info_trees
local notation "𝐁" => routeWitnessLeafFacts X p hpos TP ss rd S hrd hrL M couponOutL carries closeL leafFlag I
  couponOut cl tr trLabel Bm Tr NT states Dᵢ coreL e₀f psf hEf hst hd' hcup couponLettersT hcoT hcoL hA1 hact htabU
  forcedT lo tp tin tout capG Q natural keeps htrans hroot hO hQs hcore hsc hnat hunt hleaf
without_info_trees
local notation "𝕎" => routeWitnessWalks X p hpos TP ss rd S hrd hrL M hML hcol op hop couponOutL carries closeL
  leafFlag I couponOut cl tr trLabel Bm Tr NT states Dᵢ coreL e₀f psf hEf laws₀ hcount hfam hmal hcoK hst hc htm
  hsplit hlifts Xf hshapes hcapR hTin hanc hfree hd' hcup couponLettersT hcoT hcoL hA1 hact htabU forcedT lo tp tin
  tout capG Q natural keeps htrans hroot hO hQs hcore hsc hnat hunt hleaf
without_info_trees
local notation "𝔞𝔯" => fun x => textBlockArity 𝐂 (routePerm X) 𝐂₀ (routeTD_laws X (routeTyping X))
  (RecordCodeLegs.ofSlots (𝐂.datum 𝐟 𝐜) (le_refl _) (routeTD_laws X (routeTyping X))) 𝐗 (EvenDatumCore.routeWordsC
    (routeCutsOf X)) 𝐞
  (st x)
without_info_trees
local notation "𝕔" x => routeCast 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping
  X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _) (textLabelCode
    (𝐂.datum 𝐟 𝐜)) hrd hrL
  M 𝔱𝔰 𝐗 (SelAlg.explicit (routeTDatum X)) Finset.univ [] op hop couponOutL carries (isIslandC closeL) 𝔞𝔯 𝕎 harity x
without_info_trees
local notation "𝔸" x => routeAL 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping X))
  𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _) (textLabelCode
    (𝐂.datum 𝐟 𝐜)) hrd hrL
  M 𝔱𝔰 𝐗 (SelAlg.explicit (routeTDatum X)) Finset.univ [] op hop couponOutL carries (isIslandC closeL) 𝔞𝔯 𝕎 harity x
without_info_trees
local notation "ℍ" x => routeHoutL 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping
  X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _) (textLabelCode
    (𝐂.datum 𝐟 𝐜)) hrd hrL
  M 𝔱𝔰 𝐗 (SelAlg.explicit (routeTDatum X)) Finset.univ [] op hop couponOutL carries (isIslandC closeL) 𝔞𝔯 𝕎 harity x
without_info_trees
local notation "𝕆" x => routeO 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞
  (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _) (textLabelCode (𝐂.datum
    𝐟 𝐜)) hrd hrL
  M 𝔱𝔰 𝐗 (SelAlg.explicit (routeTDatum X)) Finset.univ [] op hop couponOutL carries (isIslandC closeL) 𝔞𝔯 𝕎 harity x
without_info_trees
local notation "𝔻" x => RouteD 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞
  (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _) (textLabelCode (𝐂.datum
    𝐟 𝐜)) hrd hrL
  M 𝔱𝔰 𝐗 (SelAlg.explicit (routeTDatum X)) Finset.univ [] op hop couponOutL carries (isIslandC closeL) 𝔞𝔯 𝕎 harity x
without_info_trees
local notation "ℝ" x => routeWalkRoot 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X
  (routeTyping X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _)
    (textLabelCode (𝐂.datum 𝐟 𝐜)) hrd
  hrL M 𝔱𝔰 𝐗 (SelAlg.explicit (routeTDatum X)) Finset.univ [] op hop couponOutL carries (isIslandC closeL) 𝔞𝔯 𝕎 harity x
without_info_trees
local notation "𝒱" => (routeLoopCaps 𝐂 𝐂₀ 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) (routeTwist X (routeTyping
  X)) 𝔪 𝔥𝔄₁ 𝔣₀ 𝔣₁).visibleReached (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) M
    𝔥𝔄 𝔥𝔗 (routeWordTotalLines X M hML hcol hrow)
without_info_trees
local notation "𝕥" => fun x a => topCL (textLabelCode (𝐂.datum 𝐟 𝐜)) 𝔞 (𝕎 x).inProgram (𝕎 x).outP (𝕎 x).c
  (List.ofFn ((𝕎 x).cz ((𝕔 x) a))) 1
without_info_trees
local notation "𝔽" => Lg.append (Ls.append Dg)
without_info_trees
local notation "𝕃𝔸𝔹" => fun x => labelsLab W K ((𝔽).append (rootSegment (le_refl _) hqr topP 𝕥 htop dfl)) x
without_info_trees
local notation "𝔽𝕀𝔹" => fun x => fibreDefs id (labelsRds W K ((𝔽).append (rootSegment (le_refl _) hqr topP 𝕥 htop dfl))
  x)
without_info_trees
local notation "𝔼" => routeWalkEnvP Tb LB Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C)) dE (routeLiftedU 𝐂 𝐟
  𝐜 (routePerm X) 𝐂₀) act_e
  (InputBits D) envInP 𝐗 letterP letter_run codeE code₀
without_info_trees
local notation "𝔈" => WEnvL Tb Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C)) dE
without_info_trees
local notation "𝔈𝔅" => wenvLBits Tb LB Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C)) dE
without_info_trees
local notation "𝕆𝔽" => EvenProg.envOffProgram Tb LB Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C)) dE
without_info_trees
local notation "𝔼𝔓" => pairEnvProgram (InputBits D) 𝔈𝔅 𝔼
without_info_trees
local notation "𝔈𝔓" => (Input D) × 𝔈
without_info_trees
local notation "𝔈𝔓𝔅" => prodBitEncoding (InputBits D) 𝔈𝔅
without_info_trees
local notation "𝕆𝔓" => pairProgProgram (InputBits D) 𝔈𝔅 𝕆𝔽
without_info_trees
/-- The tuples of the text at an input. -/
local notation "𝐓𝐔" ξ:max => RouteTuples 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (le_refl _) 𝐗 (𝕎
  ξ).ws (𝕎 ξ).hE
without_info_trees
/-- The codes of a tuple of the text at an input. -/
local notation "𝐘𝐋" ξ:max z:max => rwY 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (le_refl _)
  (textLabelCode (routeTDatum X)) 𝐗 (𝐏𝐟 ξ) (𝐜𝐟 ξ) (hEf ξ) z
without_info_trees
/-- The values of the decorations at the codes `Y` at an input. -/
local notation "𝐕𝐋" ξ:max Y:max => fun h => (pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul (𝐖𝐬𝐟 ξ)
  (liftLeaf TT (textLabelCode (routeTDatum X)) (EvenProg.outPC TT 𝐗 (eraseDecorated (𝐏𝐟 ξ))) (𝐜𝐟 ξ) Y) h).left
without_info_trees
/-- The twists of the decorations at an input. -/
local notation "𝐊𝐋" ξ:max => routeKappaL TT 𝐗 (eraseDecorated (𝐏𝐟 ξ)) (𝐜𝐟 ξ) (𝐦𝐤𝐟 ξ) (𝐖𝐬𝐟 ξ) (𝐏𝐟 ξ)
without_info_trees
/-- The relifting algebra at the codes `Y` at an input. -/
local notation "𝐀𝐋" ξ:max Y:max => rwAL 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
  (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) 𝐗 𝐭𝐥 𝐥𝐨𝐓 𝐮𝐧 𝐡𝐮𝐧
  𝐡𝐮𝐧𝐥𝐨 (routeActsOnSortsR X) 𝐡𝐜𝐔 (routeSlotTwistR X) (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐦𝐤𝐟 ξ) (𝐖𝐬𝐟 ξ) (𝐃₀𝐟 ξ) 𝐡𝐥𝐨 𝐡𝐝𝐮 𝐡𝐦𝐚 Y
without_info_trees
/-- The typed program at an input. -/
local notation "𝐏𝐓𝐋" ξ:max => typedDecoProgram TT 𝐗.letterOf 𝐭𝐥 (𝐏𝐟 ξ)
without_info_trees
/-- The environment of the leaves of the legs at an input, at the codes `y` and the base `bb`. -/
local notation "𝐄𝐋" ξ:max y:max bb:max => (EvenProg.envLP TbL LBL GlL TT 𝐗 letterPL letter_runL (textLabelCode
  (routeTDatum X)) 𝔞 code₀L).run ((((𝕎 ξ).c, 𝐏𝐟 ξ), y), bb)
without_info_trees
/-- The walk facts at the environment of the leaves of the legs. -/
local notation "𝐖𝐋𝐊" => TDLegWalk TbL LBL GlL (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount
  (routeTDatum X)) TT (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) 𝐮𝐧 𝐡𝐮𝐧 𝔞
  leafRP leafOP islandColP islandTokPL carries 𝐗 (textLabelCode (routeTDatum X)) (moveRtProgram TT (routeReaders X)
  (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) 𝐮𝐧 𝐡𝐮𝐧 𝔞)
without_info_trees
/-- The walk at the typed datum at every input. -/
local notation "𝐓𝐃𝐅" => fun ξ => routeFamLegTD 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X
  (routeTyping X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _)
  (textLabelCode (routeTDatum X)) hrd hrL M 𝐗 op hop couponOutL carries (isIslandC closeL) 𝐭𝐥 𝐥𝐨𝐓 𝐮𝐧 𝐡𝐮𝐧 𝐡𝐮𝐧𝐥𝐨
  (routeActsOnSortsR X) 𝐡𝐜𝐔 𝐡𝐫₀ (routeSlotTwistR X) 𝐏𝐟 𝐜𝐟 𝐦𝐤𝐟 𝐓𝐦𝐟 𝐖𝐬𝐟 𝐖𝐨𝐟 𝐰𝐩𝐟 𝐃₀𝐟 hEf 𝐡𝐥𝐨 𝐡𝐝𝐮 𝐡𝐦𝐚 𝐇𝐨𝐮𝐭 𝐐𝐰 𝐁 𝔡𝔣 𝐫𝐎𝐟𝐟
  𝔥𝔠𝔩 𝔥𝔡 𝔥𝔯𝔡 𝔥𝔴𝔟 𝔥𝔴𝔫 (routeReaders_pos X M) 𝐭𝐯𝐘 𝐫𝐚𝐢𝐥𝐘 𝐟𝐢𝐭𝐘 𝔥𝔠₀ 𝔥𝔠𝔳 𝔥𝔠𝔭 TbL LBL GlL leafRP leafOP islandColP
  islandTokPL (InputBits D) envInPL letterPL letter_runL code₀L CwL ewL bL henvL hact1 hact yB cB PBL KB lensL valsL
  hEB WLg ξ
without_info_trees
/-- The segment of the word tables. -/
local notation "𝐖𝐒" => routeWordTabSegment X 𝔞𝔯 stP cutsP NTP KDP SP st mk letterCup PP MKP WP hpos₀ hMK hWP
  (routeFoldR_slots X nP) (routeFoldR_twists X nP) (routeFoldDfl X nP)
without_info_trees
/-- The segment of the legs. -/
local notation "𝐋𝐆" => legsSeg 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ 𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X)
  _ _ (routePerm X)) (textLabelCode (routeTDatum X)) 𝐗 carries 𝔞𝔯 TbL LBL GlL 𝐮𝐧 𝐡𝐮𝐧 leafRP leafOP islandColP
  islandTokPL (InputBits D) envInPL letterPL letter_runL code₀L CwL ewL By KdL (routeFoldR X nP)
  (routeFoldR_textLabels X nP) (routeFoldR_readers X nP) (routeFoldDfl X nP) eSl codesP toksL
without_info_trees
/-- The segment of the last letters. -/
local notation "𝐋𝐒" => lastSeg 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ 𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X)
  _ _ (routePerm X)) (textLabelCode (routeTDatum X)) 𝐗 carries 𝔞𝔯 TbL LBL GlL 𝐮𝐧 𝐡𝐮𝐧 leafRP leafOP islandColP
  islandTokPL (InputBits D) envInPL letterPL letter_runL code₀L CwL ewL (routeFoldR X nP) (routeFoldR_readers X nP)
  (routeFoldDfl X nP) eSl codesP toksLs
without_info_trees
/-- The directions followed by the terms. -/
local notation "𝐃𝐆" => routeFIDg X st (routeFoldR X nP) TSg nb tokP isTrP dirP (routeFoldDfl X nP)

without_info_trees
variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]




without_info_trees
variable (d : ℕ) [NumberField (Fld D d)] [DecidableEq (routeLetters X).K.K] {n : ℕ}
  (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType)

attribute [local instance] Classical.propDecidable
attribute [local instance] RouteEnvTables.instΛ
attribute [local instance] routeFoldGFintype

attribute [local irreducible] CExpr.PortsMoved TypedMergedL WordNodesFit RouteOwnerShapes RouteStripFits
  CExpr.CoreTablesIn fieldedCheckerboardReplayProgram Program.restrictInput respellState




set_option maxHeartbeats 200000

without_info_trees
/-- **The premises of the data of the support witness from its inputs** (`routeWitnessOpenOf`). -/
def RouteWitnessOpenIn.toOpen {st p : Input D → MacroState}
    {hpos : ∀ a, 0 < (routeRd X).readerCount a}
    {TP : Input D → TablePieces LO TS}
    {ss : Input D → List CEnd}
    {rd : Input D → ℕ → ℕ → List (ℕ × ℕ)}
    {S : Input D → KeySLP}
    {hq₀ : 0 < (routeTDatum X).slotWidth}
    {hrd : ∀ a, (routeTDatum X).readerCount a ≤ textLabelCount (routeTDatum X)}
    {hrL : ∀ a, routeReaders X a ≤ textLabelCount (routeTDatum X)}
    {M : MoritaLines (routeTDatum X) (routeTD_laws X (routeTyping X))}
    {hML : M.isLine = EvenDatumCore.nameIsLine (typedNameCarriers (fun n => tablePerm D DL DR C X.fixed X.finite (n,
      false)) (routeNameSort X) (routeLabelledName X (routeTyping X)))}
    {hcol : ∀ x, M.isLine x → ∀ i c, ∃ b, 0 < M.mult x i b c}
    {hrow : ∀ x, M.isLine x → ∀ i b, ∃ c, 0 < M.mult x i b c}
    {op : Fin (routeTDatum X).slotWidth → Fin (routeTDatum X).slotWidth → Fin (routeTDatum X).slotWidth → Fin
      (routeTDatum X).slotWidth}
    {hop : TwistOperation ((routeTDatum X).sortFrame (le_refl _) Finset.univ) op}
    {couponOutL : Equiv.Perm (ClassVariant D DL DR C) → Fin ((𝐂₀).datum 𝐟 𝐜).signature.coupons → (routeTDatum X).Perms
      → TSel (routeReaders X) → TSel (routeReaders X)}
    {carries : Fin ((𝐂₀).datum 𝐟 𝐜).signature.coupons → Bool}
    {closeL : ℕ → Bool}
    {leafFlag : ℕ → Bool}
    {I : (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).CouponImage (routeMat 𝐂₀ 𝐟 𝐜)}
    {couponOut : Fin (𝐂.datum 𝐟 𝐜).signature.coupons → (𝐂.datum 𝐟 𝐜).Perms → SelWord (𝐂.datum 𝐟 𝐜) → SelWord (𝐂.datum
      𝐟 𝐜)}
    {cl : ℕ → Fin (𝐂.datum 𝐟 𝐜).letters}
    {tr : Letter → ℕ → ℕ}
    {trLabel : ℕ}
    {Bm : Equiv.Perm (ClassVariant D DL DR C) → Matrix (𝐂.datum 𝐟 𝐜).Reg (𝐂.datum 𝐟 𝐜).Reg (routeLetters X).K.K}
    {Tr : ReplayTable (routeLetters X).K.K}
    {NT : NodeTables (𝐂₀.datum 𝐟 𝐜).signature}
    {states : Set MacroState}
    {Dᵢ : RouteIslandC 𝐂₀ 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) Bm M (routeRail X) (routeTableSide
      X).table Tr NT states}
    {coreL : ℕ → Bool}
    {e₀f : (Input D) → OExpr (𝐂₀.datum 𝐟 𝐜).signature [] []}
    {psf : (Input D) → List ℕ}
    {hEf : ∀ ξ, CExpr.expandVars 𝐗 (eraseDecorated (𝐏𝐟 ξ)) (𝐜𝐟 ξ) = some (⟨[], [], e₀f ξ⟩, psf ξ)}
    {laws₀ : ((𝐂₀).datum 𝐟 𝐜).Laws}
    {hcount : ∀ x, 0 < (routeTDatum X).readerCount x}
    {hfam : ∀ m (F : (Fin m → Fin (routeTDatum X).slotWidth) → (routeLetters X).K.K), F ∈ (twPlanarFamily
      (routeCodeLegs X) (routeTwist X (routeTyping X)) 𝔞).functions m → PreservesRelation op (fun a => F a ≠ 0)}
    {hmal : IsMalTsev op}
    {hcoK : couponOutL = couponOutLOf (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (routeReaders X)
      (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) 𝐮𝐧 𝐡𝐮𝐧 (routeCouponImage (routeTypedCouponsOf X
      (routeTyping X)) 𝔪 𝔣₀ 𝔣₁ (RingHom.id _) (fun _ => rfl)) (kindCouponOut (routeTDatum X) hcount)}
    {hst : ∀ ξ, RouteFamStates X (p ξ) (S ξ) (ss ξ) (rd ξ)}
    {hc : ∀ ξ, (routeDecoExpr X (p ξ)).PortsMoved (routeDecoWords X (p ξ)) (eraseDecorated ((𝐏𝐟 ξ))) fun q =>
      (KeyRuns.phiOf PHI[p ξ, S ξ] q.1, q.2)}
    {htm : ∀ ξ, TypedMergedL (routeSlotTwistR X) (pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul (CR
      ξ).build.words (liftLeaf (routeTL X) (textLabelCode (routeTDatum X)) (EvenProg.outPC (routeTL X) (routeEx X)
      (eraseDecorated ((𝐏𝐟 ξ)))) ((𝐜𝐟 ξ)) 𝐲₀)) (routeEx X).letterOf (𝐬𝐭𝐚 ξ) ((𝐏𝐟 ξ)) (routeRail X) (compactTurns (CR
      ξ).build (PCW[p ξ, S ξ]).length) (fun o => ((moveOrigins PHI[p ξ, S ξ] (routeOriginTable X (p ξ) hpos)).lookup
      o).getD []) (slotLiftsC (routeTL X) (routeEx X) (eraseDecorated ((𝐏𝐟 ξ))) (turnCoords (routeEx X)
      (routeLetterCup X) (eraseDecorated ((𝐏𝐟 ξ)))) (EvenProg.outPC (routeTL X) (routeEx X) (eraseDecorated ((𝐏𝐟 ξ))))
      1 ((𝐜𝐟 ξ))) ((𝐜𝐟 ξ))}
    {hsplit : ∀ ξ, WordNodesFit (routeTL X) (routeEx X) (eraseDecorated ((𝐏𝐟 ξ))) (fun _ J off => ((wordKinds
      (routeStripL X) (routeTable X (routeTyping X)).transportLabel J).getD 0 0 ≠ 0 → PathTerm ((((routeFamMerged X p
      hpos TP ss rd S ξ)).1.lookup off).getD (.lit []))) ∧ ((wordKinds (routeStripL X) (routeTable X (routeTyping
      X)).transportLabel J).getD 0 0 = 1 ∨ (wordKinds (routeStripL X) (routeTable X (routeTyping X)).transportLabel
      J).getD 0 0 = 2 → 2 * ((((((routeFamMerged X p hpos TP ss rd S ξ)).1.lookup off).getD (.lit [])).refs.take
      (midRefs ((𝐏𝐟 ξ)).len ((((routeFamMerged X p hpos TP ss rd S ξ)).1.lookup off).getD (.lit [])))).map fun r =>
      ((𝐏𝐟 ξ)).len r.1).sum = (((((routeFamMerged X p hpos TP ss rd S ξ)).1.lookup off).getD (.lit [])).refs.map fun r
      => ((𝐏𝐟 ξ)).len r.1).sum)) 1 ((𝐜𝐟 ξ)) 0}
    {hlifts : ∀ ξ, WordNodesFit (routeTL X) (routeEx X) (eraseDecorated ((𝐏𝐟 ξ))) (fun ρ J off => ∀ q, J = .cup q ∨ J
      = .cap q → (nodeSlotLifts (routeTL X) (routeEx X) (eraseDecorated ((𝐏𝐟 ξ))) (turnCoords (routeEx X)
      (routeLetterCup X) (eraseDecorated ((𝐏𝐟 ξ)))) ρ J).take (decoSelLetters (routeEx X).letterOf ((𝐏𝐟 ξ)) (normAt
      ((𝐏𝐟 ξ)).len ((wordKinds (routeStripL X) (routeTable X (routeTyping X)).transportLabel ((𝐜𝐟 ξ))).getD off 0)
      ((((routeFamMerged X p hpos TP ss rd S ξ)).1.lookup off).getD (.lit [])))).length = runLifts (leftLift (routeTL
      X).σ (outLettersC (routeEx X) (eraseDecorated ((𝐏𝐟 ξ))) J) ρ) ((decoSelLetters (routeEx X).letterOf ((𝐏𝐟 ξ))
      (normAt ((𝐏𝐟 ξ)).len ((wordKinds (routeStripL X) (routeTable X (routeTyping X)).transportLabel ((𝐜𝐟 ξ))).getD
      off 0) ((((routeFamMerged X p hpos TP ss rd S ξ)).1.lookup off).getD (.lit [])))).map (routeTL X).σ)) 1 ((𝐜𝐟 ξ))
      0}
    {Xf : Input D → (routeTable X (routeTyping X)).FoldedExtraction}
    {hshapes : ∀ ξ, RouteOwnerShapes (routeTable X (routeTyping X)) (Xf ξ) (routeTableSide X).NT.listOne
      (routeTableSide X).NT.decoder (letterSrcAt (routeTable X (routeTyping X)).transportLabel (routeCoreOf
      (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (routeRail X) (routeTable X
      (routeTyping X)).transportLabel (p ξ)}
    {hcapR : ∀ ξ, ∀ v ∈ (respellState (p ξ)).1.2.2, ∀ r, v.1 = .inr r → RecipeCapsRead ((routeDeco X (p ξ)).words
      (respellState (p ξ))) ((routeDeco X (p ξ)).raOf (respellState (p ξ))) (routeRail X) (routeEx X) (routeLetterCup
      X) r}
    {hTin : ∀ ξ, ∀ v ∈ (respellState (p ξ)).1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r, (routeTableSide
      X).NT.listOne c.1 = true → ∀ j s, ((routeDeco X (p ξ)).segsAt (respellState (p ξ)) ((routeDeco X (p ξ)).raOf
      (respellState (p ξ)) c.2.1))[j]? = some s → segInFresh (routeTableSide X).NT ((routeDeco X (p ξ)).segsAt
      (respellState (p ξ))) c.1 ((routeDeco X (p ξ)).raOf (respellState (p ξ)) c.2.1) ((routeDeco X (p ξ)).raOf
      (respellState (p ξ)) c.2.2) j = true → s.2.2.1 = false → ∀ leaf fr : ℕ → (routeRd X).Perms, ((routeDeco X (p
      ξ)).memOf (respellState (p ξ)) v s).eval leaf fr = 1}
    {hanc : ∀ {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {p₁ : MacroState} {lab : ℕ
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
      tsrc (Expr.ownerCut p₁.1.1 listOne tsrc rail r) lab r e = (x, false))}
    {hfree : ∀ {p₁ : MacroState}, TerminalState (routeTable X (routeTyping X)) p₁ → p₁.RouteTyped (routeTable X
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
      (routeTableSide X).NT.listOne (routeTable X (routeTyping X)).transportLabel r s}
    {hd' : ∀ a, 𝐥𝐨𝐓 (dualLetter a) = (𝐂.datum 𝐟 𝐜).dual (𝐥𝐨𝐓 a)}
    {hcup : ∀ ρ a, I.coupon ρ (datumCup (𝐂₀.datum 𝐟 𝐜) (𝐂₀.lo a)) = datumCup (𝐂.datum 𝐟 𝐜) (𝐥𝐨𝐓 (𝐭𝐥 a ρ))}
    {couponLettersT : ∀ k g (su : SelWord (𝐂.datum 𝐟 𝐜)), su.letters = (𝐂.datum 𝐟 𝐜).signature.input k → (couponOut k
      g su).letters = (𝐂.datum 𝐟 𝐜).signature.output k}
    {hcoT : ∀ ρ k g (tu : TSel (routeReaders X)), TSel.letters tu = (𝐂₀.datum 𝐟 𝐜).signature.input k → couponOut
      (I.coupon ρ k) g ((TT).selWord (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X))
      tu (leftLift (TT).σ ((𝐂₀.datum 𝐟 𝐜).signature.input k) ρ)) = (TT).selWord (routeReaders X)
      (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (couponOutL ρ k g tu) (leftLift (TT).σ
      ((𝐂₀.datum 𝐟 𝐜).signature.output k) ρ)}
    {hcoL : ∀ ρ k g (tu : TSel (routeReaders X)), TSel.letters tu = (𝐂₀.datum 𝐟 𝐜).signature.input k → TSel.letters
      (couponOutL ρ k g tu) = (𝐂₀.datum 𝐟 𝐜).signature.output k}
    {hA1 : (routeTwist X (routeTyping X)) 1 = 1}
    {hact : ∀ g, 𝔞 1 g = g}
    {htabU : ∀ l u v e, (routeTableSide X).table l u v = some e → Expr.Untwisted (TT).σ e}
    {forcedT : ∀ l, l ≠ trLabel → ∀ (u v : Word) (e : OExpr (𝐂₀.datum 𝐟 𝐜).signature (u.map 𝐂₀.lo) (v.map 𝐂₀.lo)),
      (routeTableSide X).table l u v = some e → ∀ (ρ : Equiv.Perm (ClassVariant D DL DR C)) (hU : Expr.Untwisted
      (TT).σ e), ForcedR (𝐂.datum 𝐟 𝐜) (routeTD_laws X (routeTyping X)) (LiftedLetters.typedImage I ρ e hU)}
    {lo : ℕ → Letter → Fin (𝐂.datum 𝐟 𝐜).letters}
    {tp : Letter → ℕ → Fin (𝐂.datum 𝐟 𝐜).signature.coupons}
    {tin : ∀ x N, (𝐂.datum 𝐟 𝐜).signature.input (tp x N) = [lo N x, cl N]}
    {tout : ∀ x N, (𝐂.datum 𝐟 𝐜).signature.output (tp x N) = [cl (tr x N), lo N x]}
    {capG : ∀ (N : ℕ) (y : Letter), OExpr (𝐂.datum 𝐟 𝐜).signature [lo N y, lo (tr y N) (dualLetter y)] []}
    {Q : Letter → Prop}
    {natural : ∀ x, Q x → ∀ N, (𝐂.datum 𝐟 𝐜).NaturalCoupon (routeTD_laws X (routeTyping X)) (tp x N)}
    {keeps : TransportKeepsS couponOut lo cl tp}
    {htrans : ∀ ξ, ∀ (a b : ℕ × Bool) (e : OExpr (𝐂₀.datum 𝐟 𝐜).signature ((portWordAt (eraseDecorated (𝐏𝐟 ξ)) a).map
      𝐂₀.lo) ((portWordAt (eraseDecorated (𝐏𝐟 ξ)) b).map 𝐂₀.lo)), (routeTableSide X).table trLabel (portWordAt
      (eraseDecorated (𝐏𝐟 ξ)) a) (portWordAt (eraseDecorated (𝐏𝐟 ξ)) b) = some e → ∀ (ρ : Equiv.Perm (ClassVariant D
      DL DR C)) (hU : Expr.Untwisted (TT).σ e) (i : ℕ) (fb : Bool), pw (eraseDecorated PTX) i (!fb) = typedWordAt TT
      𝐂₀.lo 𝐭𝐥 (portWordAt (eraseDecorated (𝐏𝐟 ξ)) a) (leftLift (TT).σ ((portWordAt (eraseDecorated (𝐏𝐟 ξ)) a).map
      𝐂₀.lo) ρ) → TransportNodeT (R := 𝐂.datum 𝐟 𝐜) 𝐥𝐨𝐓 hd' PTX lo cl tr tp tin tout capG Q i (!fb)
        ⟨_, _, LiftedLetters.typedImage I ρ e
      hU⟩}
    {hroot : ∀ ξ, ∀ Y, (RDX Y) → ∃ (e₀ : OExpr (𝐂₀.datum 𝐟 𝐜).signature [] []) (ps : List ℕ), CExpr.expandVars XE
      (eraseDecorated (𝐏𝐟 ξ)) (𝐜𝐟 ξ) = some (⟨[], [], e₀⟩, ps) ∧ ∃ ℓ : Expr.Labels (𝐂.datum 𝐟 𝐜).Perms (routeReaders
      X) e₀, (𝐂.datum 𝐟 𝐜).LiftConsistentNode (routeTD_laws X (routeTyping X)) (TT).dim (TT).σ ((TT).passage
      (routeTD_laws X (routeTyping X))) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) 𝔞 (routeReaders X) 1 e₀ ℓ ∧
      Agrees (textLabelCode (routeTDatum X)) hrL e₀ ℓ ps Y ∧ Agrees (textLabelCode (routeTDatum X)) hrL e₀ ℓ
      (wordCoords (eraseDecorated (𝐏𝐟 ξ)) XE (𝐰𝐩𝐟 ξ) (𝐜𝐟 ξ)) (oracleTurns hrd (decoAlg PTX (DTX Y)) (ORX Y) (𝐜𝐟 ξ) 0)}
    {hO : ∀ ξ, ∀ Y, (RDX Y) → RouteOracleTyped (R₀ := 𝐂₀.datum 𝐟 𝐜) TT PTX (DTX Y) 𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟)
      (conj := 𝐜)) (routeRail X) (routeTableSide X).table (eraseDecorated (𝐏𝐟 ξ)) trLabel 𝐥𝐨𝐓 𝐭𝐥 (ORX Y) ((𝐈𝐫 ξ) Y) 1
      (𝐜𝐟 ξ) 0}
    {hQs : ∀ ξ, ∀ Y, (RDX Y) → RouteStripFits Dᵢ (eraseDecorated (𝐏𝐟 ξ)) trLabel PTX (DTX Y) (ORX Y) (𝐂₀.lo_dual_datum
      (f := 𝐟) (conj := 𝐜)) (𝐜𝐟 ξ)}
    {hcore : ∀ ξ, CExpr.CoreTablesIn coreL (isIslandC closeL) (𝐜𝐟 ξ)}
    {hsc : ∀ l, Dᵢ.stripL l = true → coreL l = true}
    {hnat : ∀ ξ, ∀ g : CExpr (𝐂₀.datum 𝐟 𝐜).signature, IsLeafC g → (∀ k, g ≠ .occ k) → ∀ {E : Σ u v, OExpr (𝐂₀.datum 𝐟
      𝐜).signature u v} {ps' : List ℕ}, CExpr.expandVars XE (eraseDecorated (𝐏𝐟 ξ)) g = some (E, ps') → CouponsAll
      (NaturalAll TT (routeTwist X (routeTyping X)) (routeTD_laws X (routeTyping X)) (routeMat 𝐂₀ 𝐟 𝐜)) E.2.2}
    {hunt : ∀ ξ, ∀ g : CExpr (𝐂₀.datum 𝐟 𝐜).signature, IsLeafC g → (∀ k, g ≠ .occ k) → ∀ {E : Σ u v, OExpr (𝐂₀.datum 𝐟
      𝐜).signature u v} {ps' : List ℕ}, CExpr.expandVars XE (eraseDecorated (𝐏𝐟 ξ)) g = some (E, ps') → Expr.Untwisted
      (TT).σ E.2.2}
    {hleaf : ∀ ξ, ∀ g : CExpr (𝐂₀.datum 𝐟 𝐜).signature, RouteWalkNode carries (isIslandC closeL) (𝐜𝐟 ξ) g → IsEvalLeaf
      carries (isIslandC closeL) g → ∀ {E : Σ u v, OExpr (𝐂₀.datum 𝐟 𝐜).signature u v} {qs : List ℕ}, CExpr.expandVars
      XE (eraseDecorated (𝐏𝐟 ξ)) g = some (E, qs) → (TT).KeepsSelL (routeReaders X) (routeTD_readerCount_lifted X
      (routeTyping X) _ _ (routePerm X)) couponOutL (routeTD_laws X (routeTyping X)) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X
      (routeTyping X)) 𝔞 E.2.2 ∧ (∀ a ∈ E.1, ∀ l, M.isLine ((TT).lo l a)) ∧ ∀ a ∈ E.2.1, ∀ l, M.isLine ((TT).lo l a)}
    {harity : ∀ x, textBlockArity 𝐂 (routePerm X) 𝐂₀ (routeTD_laws X (routeTyping X)) (routeCodeLegs X) 𝐗
      (EvenDatumCore.routeWordsC (routeCutsOf X)) 𝐞 (st x) = ∑ j, LiftedLetters.textWidth (routeLiftedU 𝐂 𝐟 𝐜
      (routePerm X) 𝐂₀) (routeTD_laws X (routeTyping X)) (le_refl _) (𝕎 x).e₀ (CExpr.selectOf 𝐗 (𝕎 x).ws (𝕎 x).hE) j}
    {WL : WordLines M}
    {hsize : ∀ b, 0 < M.size b}
    {lawsE : (𝐂.datum 𝐟 𝐜).Laws}
    {ME : MoritaLines (𝐂.datum 𝐟 𝐜) lawsE}
    {hsizeE : ∀ b, 0 < ME.size b}
    {Λ : Type}
    {instΛ : CommGroup Λ}
    {val : Λ →* (routeLetters X).K.Kˣ}
    {Tb : EvenTables ME hsizeE Λ val}
    {LB : LedgerOps Λ}
    {Gl : List ℕ}
    {dE : ℕ}
    {act_e : Equiv.Perm (ClassVariant D DL DR C) → (𝐂.datum 𝐟 𝐜).Perms → (𝐂.datum 𝐟 𝐜).Perms}
    {envInP : Program ((Input D) × List (Fin dE)) (((CExpr (𝐂₀.datum 𝐟 𝐜).signature × DecoProgram) × List (Fin dE)) ×
      EvenProg.TDBase Tb Gl) (prodBitEncoding (InputBits D) (listBitEncoding (finBitEncoding dE)))
      (EvenProg.envLInBits Tb LB Gl (R₀ := 𝐂₀.datum 𝐟 𝐜) (d := dE))}
    {letterP : Program (ℕ × Bool) ℕ PB NB}
    {letter_run : ∀ x, letterP.run x = (𝐗.letterOf x).val}
    {codeE : (𝐂.datum 𝐟 𝐜).Perms ↪ Fin dE}
    {d₀ : ℕ}
    {code₀ : (𝐂₀.datum 𝐟 𝐜).Perms ↪ Fin d₀}
    {henv : RouteEnvWalks 𝕎 envInP}
    {h₀ : ∀ x, (𝕎 x).off₀ = 0}
    {islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB}
    {hisl : ∀ t : CExpr (𝐂₀.datum 𝐟 𝐜).signature, islandTokProgram.run t.tokens = (isIslandC closeL) t}
    {topP : Program ((Input D) × List (Fin (routeTDatum X).slotWidth)) (𝐂.datum 𝐟 𝐜).Perms (prodBitEncoding (InputBits
      D) (listBitEncoding (finBitEncoding (routeTDatum X).slotWidth))) permsBits}
    {htop : ∀ x (a : Fin (𝔞𝔯 x) → Fin (routeTDatum X).slotWidth), topP.run (x, List.ofFn a) = 𝕥 x a}
    {couponLetters : ∀ ρ k g (tu : TSel (routeReaders X)), tu.letters = ((𝐂₀).datum 𝐟 𝐜).signature.input k →
      (couponOutL ρ k g tu).letters = ((𝐂₀).datum 𝐟 𝐜).signature.output k}
    {couponOutLM : Equiv.Perm (ClassVariant D DL DR C) → Fin (routeSignatureM 𝐂₀ 𝐟 𝐜).coupons → (routeTDatum X).Perms
      → TSel (routeReaders X) → TSel (routeReaders X)}
    {hco : ∀ ρ k g tu, couponOutLM ρ (((𝐂₀).datum 𝐟 𝐜).embedIdx k) g tu = couponOutL ρ k g tu}
    {φK : (routeLetters X).K.K →+* (routeLetters X).K.K}
    {hφ : ∀ x, (routeLetters X).K.complexEmbedding (φK x) = (routeLetters X).K.complexEmbedding x}
    {hexp : ∀ x, CExpr.expandVars 𝐗 (EvenDatumCore.routeWordsC (routeCutsOf X) (st x)) (𝐞 (st x)) = CExpr.expandVars 𝐗
      (𝕎 x).ws (𝕎 x).c}
    {nP : ℕ}
    (Hin : RouteWitnessOpenIn X (st := st) (p := p) (hpos := hpos) (TP := TP) (ss := ss) (rd := rd) (S := S) (hq₀ :=
        hq₀) (hrd
      := hrd) (hrL := hrL) (M := M) (hML := hML) (hcol := hcol) (hrow := hrow) (op := op) (hop := hop) (couponOutL :=
      couponOutL) (carries := carries) (closeL := closeL) (leafFlag := leafFlag) (I := I) (couponOut := couponOut) (cl
      := cl) (tr := tr) (trLabel := trLabel) (Bm := Bm) (Tr := Tr) (NT := NT) (states := states) (Dᵢ := Dᵢ) (coreL :=
      coreL) (e₀f := e₀f) (psf := psf) (hEf := hEf) (laws₀ := laws₀) (hcount := hcount) (hfam := hfam) (hmal := hmal)
      (hcoK := hcoK) (hst := hst) (hc := hc) (htm := htm) (hsplit := hsplit) (hlifts := hlifts) (Xf := Xf) (hshapes :=
      hshapes) (hcapR := hcapR) (hTin := hTin) (hanc := hanc) (hfree := hfree) (hd' := hd') (hcup := hcup)
      (couponLettersT := couponLettersT) (hcoT := hcoT) (hcoL := hcoL) (hA1 := hA1) (hact := hact) (htabU := htabU)
      (forcedT := forcedT) (lo := lo) (tp := tp) (tin := tin) (tout := tout) (capG := capG) (Q := Q) (natural :=
      natural) (keeps := keeps) (htrans := htrans) (hroot := hroot) (hO := hO) (hQs := hQs) (hcore := hcore) (hsc :=
      hsc) (hnat := hnat) (hunt := hunt) (hleaf := hleaf) (harity := harity) (WL := WL) (hsize := hsize) (lawsE :=
      lawsE) (ME := ME) (hsizeE := hsizeE) (Λ := Λ) (instΛ := instΛ) (val := val) (Tb := Tb) (LB := LB) (Gl := Gl) (dE
      := dE) (act_e := act_e) (envInP := envInP) (letterP := letterP) (letter_run := letter_run) (codeE := codeE) (d₀ :=
      d₀) (code₀ := code₀) (henv := henv) (h₀ := h₀) (islandTokProgram := islandTokProgram) (hisl := hisl) (topP := topP) (htop :=
      htop) (couponLetters := couponLetters) (couponOutLM := couponOutLM) (hco
      := hco) (φK := φK) (hφ := hφ) (hexp := hexp) (nP := nP)) :
    RouteWitnessOpen X (st := st) (p := p) (hpos := hpos) (TP := TP) (ss := ss) (rd := rd) (S := S) (hq₀ := hq₀) (hrd
      := hrd) (hrL := hrL) (M := M) (hML := hML) (hcol := hcol) (hrow := hrow) (op := op) (hop := hop) (couponOutL :=
      couponOutL) (carries := carries) (closeL := closeL) (leafFlag := leafFlag) (I := I) (couponOut := couponOut) (cl
      := cl) (tr := tr) (trLabel := trLabel) (Bm := Bm) (Tr := Tr) (NT := NT) (states := states) (Dᵢ := Dᵢ) (coreL :=
      coreL) (e₀f := e₀f) (psf := psf) (hEf := hEf) (laws₀ := laws₀) (hcount := hcount) (hfam := hfam) (hmal := hmal)
      (hcoK := hcoK) (hst := hst) (hc := hc) (htm := htm) (hsplit := hsplit) (hlifts := hlifts) (Xf := Xf) (hshapes :=
      hshapes) (hcapR := hcapR) (hTin := hTin) (hanc := hanc) (hfree := hfree) (hd' := hd') (hcup := hcup)
      (couponLettersT := couponLettersT) (hcoT := hcoT) (hcoL := hcoL) (hA1 := hA1) (hact := hact) (htabU := htabU)
      (forcedT := forcedT) (lo := lo) (tp := tp) (tin := tin) (tout := tout) (capG := capG) (Q := Q) (natural :=
      natural) (keeps := keeps) (htrans := htrans) (hroot := hroot) (hO := hO) (hQs := hQs) (hcore := hcore) (hsc :=
      hsc) (hnat := hnat) (hunt := hunt) (hleaf := hleaf) (harity := harity) (WL := WL) (hsize := hsize) (lawsE :=
      lawsE) (ME := ME) (hsizeE := hsizeE) (Λ := Λ) (instΛ := instΛ) (val := val) (Tb := Tb) (LB := LB) (Gl := Gl) (dE
      := dE) (act_e := act_e) (envInP := envInP) (letterP := letterP) (letter_run := letter_run) (codeE := codeE) (d₀ :=
      d₀) (code₀ := code₀) (henv := henv) (h₀ := h₀) (islandTokProgram := islandTokProgram) (hisl := hisl) (topP := topP) (htop :=
      htop) (couponLetters := couponLetters) (couponOutLM := couponOutLM) (hco
      := hco) (φK := φK) (hφ := hφ) (hexp := hexp) := by
  letI := Hin.instΛL
  exact routeWitnessOpenOf X (st := st) (p := p) (hpos := hpos) (TP := TP) (ss := ss) (rd := rd) (S := S) (hq₀ := hq₀)
      (hrd
      := hrd) (hrL := hrL) (M := M) (hML := hML) (hcol := hcol) (hrow := hrow) (op := op) (hop := hop) (couponOutL :=
      couponOutL) (carries := carries) (closeL := closeL) (leafFlag := leafFlag) (I := I) (couponOut := couponOut) (cl
      := cl) (tr := tr) (trLabel := trLabel) (Bm := Bm) (Tr := Tr) (NT := NT) (states := states) (Dᵢ := Dᵢ) (coreL :=
      coreL) (e₀f := e₀f) (psf := psf) (hEf := hEf) (laws₀ := laws₀) (hcount := hcount) (hfam := hfam) (hmal := hmal)
      (hcoK := hcoK) (hst := hst) (hc := hc) (htm := htm) (hsplit := hsplit) (hlifts := hlifts) (Xf := Xf) (hshapes :=
      hshapes) (hcapR := hcapR) (hTin := hTin) (hanc := hanc) (hfree := hfree) (hd' := hd') (hcup := hcup)
      (couponLettersT := couponLettersT) (hcoT := hcoT) (hcoL := hcoL) (hA1 := hA1) (hact := hact) (htabU := htabU)
      (forcedT := forcedT) (lo := lo) (tp := tp) (tin := tin) (tout := tout) (capG := capG) (Q := Q) (natural :=
      natural) (keeps := keeps) (htrans := htrans) (hroot := hroot) (hO := hO) (hQs := hQs) (hcore := hcore) (hsc :=
      hsc) (hnat := hnat) (hunt := hunt) (hleaf := hleaf) (harity := harity) (WL := WL) (hsize := hsize) (lawsE :=
      lawsE) (ME := ME) (hsizeE := hsizeE) (Λ := Λ) (instΛ := instΛ) (val := val) (Tb := Tb) (LB := LB) (Gl := Gl) (dE
      := dE) (act_e := act_e) (envInP := envInP) (letterP := letterP) (letter_run := letter_run) (codeE := codeE) (d₀ :=
      d₀) (code₀ := code₀) (henv := henv) (h₀ := h₀) (islandTokProgram := islandTokProgram) (hisl := hisl) (topP := topP) (htop :=
      htop) (couponLetters := couponLetters) (couponOutLM := couponOutLM) (hco
      := hco) (φK := φK) (hφ := hφ) (hexp := hexp)
    (nP := nP) (stP := Hin.stP) (cutsP := Hin.cutsP) (b := Hin.b) (NTP := Hin.NTP) (SP := Hin.SP) (mk := Hin.mk)
    (letterCup := Hin.letterCup) (PP := Hin.PP) (MKP := Hin.MKP) (WP := Hin.WP) (hpos₀ := Hin.hpos₀) (hMK := Hin.hMK)
    (hWP := Hin.hWP) (KDP := Hin.KDP) (hstP := Hin.hstP) (hcutsP := Hin.hcutsP) (hb := Hin.hb) (hword := Hin.hword)
    (hstart := Hin.hstart) (Δ := Hin.Δ) (Θ := Hin.Θ) (eΔ := Hin.eΔ) (eΘ := Hin.eΘ) (Kd := Hin.Kd)
    (hKd := Hin.hKd) (TSg := Hin.TSg) (hTSg := Hin.hTSg) (nb := Hin.nb) (tokP := Hin.tokP) (isTrP := Hin.isTrP)
    (dirP := Hin.dirP) (ΛL := Hin.ΛL) (valL := Hin.valL) (lawsTL := Hin.lawsTL) (MTL := Hin.MTL)
    (hsizeTL := Hin.hsizeTL) (TbL := Hin.TbL) (LBL := Hin.LBL) (GlL := Hin.GlL) (leafRP := Hin.leafRP)
    (leafOP := Hin.leafOP) (islandColP := Hin.islandColP) (islandTokPL := Hin.islandTokPL) (envInPL := Hin.envInPL)
    (letterPL := Hin.letterPL) (letter_runL := Hin.letter_runL) (d₀L := Hin.d₀L) (code₀L := Hin.code₀L)
    (CwL := Hin.CwL) (ewL := Hin.ewL) (By := Hin.By) (KdL := Hin.KdL) (eSl := Hin.eSl) (codesP := Hin.codesP)
    (hcodes := Hin.hcodes) (α := Hin.α) (eα := Hin.eα) (toksL := Hin.toksL) (toksLs := Hin.toksLs)
    (hact1 := Hin.hact1) (bL := Hin.bL) (henvL := Hin.henvL) (yB := Hin.yB) (cB := Hin.cB) (PBL := Hin.PBL)
    (KB := Hin.KB) (lensL := Hin.lensL) (valsL := Hin.valsL) (hEB := Hin.hEB) (WLg := Hin.WLg) (R := Hin.rest)

without_info_trees
/-- **The bound of the labels is above both summands of its index**: `n + 1` and `s` lie below `routeFoldR X (n + s)`
(`routeFoldR_extra`). -/
theorem routeFoldR_add_bounds (n s : ℕ) : n + 1 ≤ routeFoldR X (n + s) ∧ s ≤ routeFoldR X (n + s) := by
  have h := routeFoldR_extra X (n + s)
  exact ⟨by omega, by omega⟩

without_info_trees
/-- The island data of the route at the final states of the replay. -/
local notation "𝐃ᵢ𝐑" => routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X)
    (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
    x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)
without_info_trees
/-- The bound of the turn slots of the local and leaf entries of the route. -/
local notation "𝐊𝐓𝐑" => 𝐃ᵢ𝐑.turnKR (routeRail X)
without_info_trees
/-- The bound of the slots of the shapes of the readings of the island cores of the route. -/
local notation "𝐊𝐦𝐑" => 𝐃ᵢ𝐑.leafNVR (routeRail X) + (𝐊𝐓𝐑) * 𝐃ᵢ𝐑.leafNWR (routeRail X) + (𝐊𝐓𝐑) + 1

without_info_trees
/-- **The number of the labels of the fold at the route** (Lemma 14.36): the number of the probe rows of the probe
tables `Pt` of the entry followed by the range of the codes of the shapes of the readings of the island cores above
the directions of `Pt` (`shapeCap`). -/
def routeWitnessNP {Λ : Type} [CommGroup Λ] {val : Λ →* (routeLetters X).K.Kˣ}
    (Pt : ProbeTables (routeML X) (routeML_size_pos X) Λ val) : ℕ :=
  Pt.n + shapeCap (routeReaders X) (textLabelCount (routeTDatum X)) (𝐊𝐦𝐑) (𝐃ᵢ𝐑.leafKOR (routeRail X)) (coreDirN Pt)

without_info_trees
/-- **The bound of the labels of the fold at the route lies above the range of the shapes** (Lemma 14.36). -/
theorem routeWitnessNP_shapeCap_le {Λ : Type} [CommGroup Λ] {val : Λ →* (routeLetters X).K.Kˣ}
    (Pt : ProbeTables (routeML X) (routeML_size_pos X) Λ val) :
    shapeCap (routeReaders X) (textLabelCount (routeTDatum X)) (𝐊𝐦𝐑) (𝐃ᵢ𝐑.leafKOR (routeRail X)) (coreDirN Pt) ≤
      routeFoldR X (routeWitnessNP X d Cp finite Pt) :=
  (routeFoldR_add_bounds X Pt.n _).2

without_info_trees
set_option maxHeartbeats 240000 in
/-- **The inputs of the premises of the data of the support witness at the data of the route**: `RouteWitnessOpenIn`
at the fields of `RouteWitnessOpenAt` and the number of labels `routeWitnessNP` of probe tables `Pt`. -/
abbrev RouteWitnessOpenInAt (ET : RouteEnvTables X) {d₀' : ℕ}
    (code₀' : ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).Perms ↪ Fin d₀') {Λ : Type} [CommGroup Λ]
    {val : Λ →* (routeLetters X).K.Kˣ} (Pt : ProbeTables (routeML X) (routeML_size_pos X) Λ val) : Type 1 :=
    RouteWitnessOpenIn X
      (st := (fun x => respellState ((routeDesignAt X d Cp finite).replay.run x).1))
      (p := (fun x => ((routeDesignAt X d Cp finite).replay.run x).1))
      (hpos := routeReaders_pos X (routeML X)) (TP := fun _ => letterSrcTablePieces (transportLabel := (routeTable X
      (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
      (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (ss := routeEnvSs X d Cp finite) (rd := routeEnvRd
      X d Cp finite) (S := routeEnvS X d Cp finite) (hq₀ := routeTD_slotWidth_pos X (routeML X)) (hrd :=
      readerCount_le_textLabelCount (routeTDatum X)) (hrL := routeReaders_le_textLabelCount X) (M := routeML X) (hML
      := routeML_isLine X) (hcol := routeML_col X) (hrow := routeML_row X) (op := (routeLabelledOp_exists X Cp finite
      (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine X) (routeML_col X) (textLabelCode
      (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))).choose) (hop := (routeLabelledOp_exists X Cp
      finite (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine X) (routeML_col X) (textLabelCode
      (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))).choose_spec.fst) (couponOutL := (couponOutLOf
      (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
      (routePerm X) (routeDatumAt X (routeTyping X))) (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _
      _ (routePerm X)) (routeUntyped X (routeTyping X)) (fun b => (routeUntyped_readerCount X (routeTyping X)
      (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) b).symm) (routeCouponImage
      (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite) (routeDatum_rangeSection X
      (routeTyping X)) (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ => rfl)) (kindCouponOut
      (routeTDatum X) (routeTD_readerCount_pos X (routeML X))))) (carries := routeCarry X) (closeL := coreCloseL
      (routeIslandKinds X)) (leafFlag := fun l => ET.leafFlagP.run l) (I := (routeCouponImage (routeTypedCouponsOf X
      (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite) (routeDatum_rangeSection X (routeTyping X))
      (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ => rfl))) (couponOut := kindCouponOut
      (routeTDatum X) (routeTD_readerCount_pos X (routeML X))) (cl := stateCl (routeTD X (routeTyping X)) (tablePerm D
      DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X)) (tr := stateTrT (routeKeyData X (routeTyping X))
      (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X)) (trLabel := (routeTable X (routeTyping
      X)).transportLabel) (Bm := routeTwist X (routeTyping X)) (Tr := routeTable X (routeTyping X)) (NT :=
      (routeTableSide X).NT) (states := {p' | ∃ x, p' = respellState ((routeDesignAt X d Cp finite).replay.run x).1})
      (Dᵢ := routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
      ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)) (coreL := fun l => decide
      (l ≠ (routeTable X (routeTyping X)).transportLabel)) (e₀f := fun x => (routeEnv_closed X d Cp finite x).choose)
      (psf := fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (hEf := fun x => (routeEnv_closed X d Cp
      finite x).choose_spec.choose_spec) (laws₀ := route_laws₀ X) (hcount := (routeTD_readerCount_pos X (routeML X)))
      (hfam := (routeLabelledOp_exists X Cp finite (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine
      X) (routeML_col X) (textLabelCode (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum
      X))).choose_spec.snd.2) (hmal := (routeLabelledOp_exists X Cp finite (routeTD_couponsMem X (routeTyping X))
      (routeML X) (routeML_isLine X) (routeML_col X) (textLabelCode (routeTDatum X)) (readerCount_le_textLabelCount
      (routeTDatum X))).choose_spec.snd.1) (hcoK := by kernel_refl) (hst := routeFamStates_env X d Cp finite) (hc :=
        fun x => by
      kernel_exact routeEnv_hc X d Cp finite x) (htm := by
        kernel_exact routeWitnessOpen_htm X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos
          X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping
          X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping
          X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite)
          (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed X d Cp finite
          x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp
          finite x).choose_spec.choose_spec)) (hsplit := by
            kernel_exact routeWitnessOpen_hsplit X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
              (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X
              (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
              (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d
              Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite)) (hlifts := by
                kernel_exact routeWitnessOpen_hlifts X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
                  (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X
                  (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
                  (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X
                  d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed
                  X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x =>
                  (routeEnv_closed X d Cp finite x).choose_spec.choose_spec)) (Xf := fun _ =>
      routeExtraction X) (hshapes := by
        kernel_exact route_shapes_at X d Cp finite) (hcapR := fun ξ _ _ r _ => routeCapsRead X
      ((routeDesignAt X d Cp finite).replay.run ξ).1 r) (hTin := fun ξ => routeInputUnitG X _ (routeFinal_terminal X d
      Cp finite ξ) (routeFinal_probes X d Cp finite ξ) (routeFinal_typed X d Cp finite ξ) (routeFinal_ownerLabels X d
      Cp finite ξ) (routeFinal_labelComponents X d Cp finite ξ)) (hanc := routeWitnessOpen_hanc) (hfree := fun {_} hT
        typed {_} hv {_} hr => anchorEnd_of_freeEnd_route X
          hT typed hv hr) (hd' := (routeTD X (routeTyping X)).lo_dual_datum (f
      := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) (hcup := fun ρ a =>
      routeTypedCoupon_cup_lo (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite) ρ a)
      (couponLettersT := kindCouponOut_letters (routeTDatum X) (routeTD_readerCount_pos X (routeML X))) (hcoT :=
      couponOutLOf_spec _ _ _ _ _ _ _ (routeUntyped_lo X (routeTyping X) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routePerm X)) (kindCouponOut_letters (routeTDatum X)
      (routeTD_readerCount_pos X (routeML X)))) (hcoL := routeCouponLetters X (routeTD_readerCount_pos X (routeML X)))
      (hA1 := (routeTwist_laws X (routeTyping X)).one) (hact := fun g => copySlotConj_one _ _ g) (htabU :=
      routeTableSide_untwisted X) (forcedT := fun l _ u v e he ρ hU => LiftedLetters.forcedR_typedImage
      (routeCouponImage (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite)
      (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ =>
      rfl)) (routeTD_laws X (routeTyping X)) (routeTwist X (routeTyping X)) (routeTwist_laws X (routeTyping X)).one ρ
      e hU ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
      ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).forced l u v e he)) (lo
      := stateLoT (routeTD X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite)) (tp := stateTpT (routeTD X
      (routeTyping X)) (routeCouponsAt X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf
      X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (RouteCurTD X) (routeM₀
      X)) (tin := routeTpTD_input X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
      X).K.K)) (tout := routeTpTD_output X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd
      (routeLetters X).K.K)) (capG := stateCapG (routeTD X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite)
      (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (cur := RouteCurTD X) (m₀ := routeM₀ X)
      (tablePerm_dual D DL DR C X.fixed X.finite)) (Q := RouteTransportQ X) (natural := natural_stateTpT (routeTD X
        (routeTyping X)) (routeCouponsAt X (routeTyping X))
      (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X (routeTyping X)) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (fun x hx M
      => routeTD_natural_stateTp X (routeTyping X) (routeTD_rangeSection X (routeTyping X)) (routeTD_laws X
      (routeTyping X)) (routeM₀_mem X) x hx M)) (keeps := fun _ N g s₀ s₁ h₀ h₁ => transportKeepsS_typedCouponOut (TD
      := routeTD X (routeTyping X)) (s := tablePerm D DL DR C X.fixed X.finite) (cur := RouteCurTD X) (m₀ := routeM₀
      X) (H := routeCouponsAt X (routeTyping X)) (hTC := routeTypedCouponsOf X (routeTyping X)) (f := rangeSection
      (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)
      (routeCur_perm X (routeTyping X)) (routeCur_tr X (routeTyping X)) (routeM₀_mem X)
      (routeTD_readerCount_pos X (routeML X))
      (routeTD_currentCounts X (routeTyping X) _ _ (routeM₀_mem X)) _ N g s₀ s₁ h₀ h₁) (htrans := fun _ a b e he ρ hU
      i fb hpw => routeTransportNodeT X _ rfl _ _ a b e he ρ hU i fb hpw) (hroot := by
        kernel_exact routeOpen_hroot X (st := (fun x => respellState ((routeDesignAt X d Cp finite).replay.run x).1))
          (p := (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)) (hpos := routeReaders_pos X (routeML X)) (TP
          := fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf :=
          routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide
          X).NT.listOne) (ss := routeEnvSs X d Cp finite) (rd := routeEnvRd X d Cp finite) (S := routeEnvS X d Cp
          finite) (hrd := readerCount_le_textLabelCount (routeTDatum X)) (hrL := routeReaders_le_textLabelCount X) (M
          := routeML X) (carries := routeCarry X) (e₀f := fun x => (routeEnv_closed X d Cp finite x).choose) (psf :=
          fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (hEf := fun x => (routeEnv_closed X d Cp
          finite x).choose_spec.choose_spec) (hcount := (routeTD_readerCount_pos X (routeML X))) (hst :=
          routeFamStates_env X d Cp finite) (hc := routeEnv_hc X d Cp finite) (htm := routeWitnessOpen_htm X (fun x =>
          ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ =>
          letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf
          (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne)
          (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp
          finite) (fun x => (routeEnv_closed X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite
          x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose_spec)) (hsplit :=
          routeWitnessOpen_hsplit X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X
          (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel)
          (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
          (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp
          finite) (routeFamStates_env X d Cp finite)) (hlifts := routeWitnessOpen_hlifts X (fun x => ((routeDesignAt X
          d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel
          := (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X))
          (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite)
          (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x =>
          (routeEnv_closed X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose)
          (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose_spec)) (Xf := fun _ => routeExtraction X)
          (hshapes := route_shapes_at X d Cp finite) (hcapR := fun ξ _ _ r _ => routeCapsRead X ((routeDesignAt X d Cp
          finite).replay.run ξ).1 r) (hTin := fun ξ => routeInputUnitG X _ (routeFinal_terminal X d Cp finite ξ)
          (routeFinal_probes X d Cp finite ξ) (routeFinal_typed X d Cp finite ξ) (routeFinal_ownerLabels X d Cp finite
          ξ) (routeFinal_labelComponents X d Cp finite ξ)) (hanc := routeWitnessOpen_hanc) (hfree := fun {_} hT typed
          {_} hv {_} hr => anchorEnd_of_freeEnd_route X hT typed hv hr) (tp := stateTpT (routeTD X (routeTyping X))
          (routeCouponsAt X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X (routeTyping
          X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (RouteCurTD X) (routeM₀ X)) (Q :=
          RouteTransportQ X) (natural := natural_stateTpT (routeTD X (routeTyping X)) (routeCouponsAt X (routeTyping
          X)) (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X (routeTyping X)) (rangeSection
          (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (fun x hx M => routeTD_natural_stateTp X (routeTyping
          X) (routeTD_rangeSection X (routeTyping X)) (routeTD_laws X (routeTyping X)) (routeM₀_mem X) x hx M)))
          (hO := by
            kernel_exact routeWitnessOpen_hO X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
              (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X
              (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
              (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d
              Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed X d Cp
              finite x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x =>
              (routeEnv_closed X d Cp finite x).choose_spec.choose_spec)) (hQs := by
                kernel_exact routeWitnessOpen_hQs X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
                  (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X
                  (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
                  (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X
                  d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed
                  X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x =>
                  (routeEnv_closed X d Cp finite x).choose_spec.choose_spec) (routeIslandCReplayOld X (routeTwist_laws
                  X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp
                  finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite x).wellFormed.recipes)
                  (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)) (routeIslandCReplayOld_stripL X))
                  (hcore := fun ξ => routeEntry_coreTablesIn X (routeFinal_terminal X d Cp finite ξ) (route_shapes_at X
                    d Cp
                      finite ξ) _ _) (hsc := fun _ h => by
                        kernel_exact routeStripL_ne_transport X h) (hnat := fun _ => routeLeaf_hnat (routeTD X
                          (routeTyping X)) (rangeSection (routeLetters X).K)
                            (starRingEnd (routeLetters X).K.K) (routePerm X) (routeTD_laws X (routeTyping X))
                            (routeDatumAt X (routeTyping X)) (routeTwist X (routeTyping X)) (routeRail X)
                            (routeTableSide X).table (tablePerm_dual D DL DR C X.fixed X.finite) (routeTwist_laws X
                            (routeTyping X)).one (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X
                            (routeTyping X)) (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML
                            X) (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x =>
                            (routeFinal_terminal X d Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite)
                            (route_shapes_at X d Cp finite)).forced _) (hunt := fun _ => routeLeaf_hunt (routeTD X
                              (routeTyping X)) (rangeSection (routeLetters X).K)
                                (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))
                                (routeRail X) (routeTableSide X).table (tablePerm_dual D DL DR C X.fixed X.finite)
                                (routeTableSide_untwisted X) _) (hleaf := by
                                  kernel_exact routeWitnessOpen_hleaf X (fun x => ((routeDesignAt X d Cp
                                    finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ =>
                                    letterSrcTablePieces (transportLabel := (routeTable X (routeTyping
                                    X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X))
                                    (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne)
                                    (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite)
                                    (routeFamStates_env X d Cp finite) (routeEnv_hc X d Cp finite))
          (harity := fun x => by
            kernel_exact textBlockArity_of_expand (routeTD X (routeTyping X)) (routeDatumAt X (routeTyping X))
              (routePerm X) (routeTD_laws X (routeTyping X)) (le_refl _) 𝐗 (EvenDatumCore.routeWordsC (routeCutsOf X)) 𝐞
              (respellState ((routeDesignAt X d Cp finite).replay.run x).1) (routeEnv_hexp X d Cp finite x)
              ((routeEnv_closed X d Cp finite x).choose_spec.choose_spec))
          (WL := routeWL X) (hsize := by
                letI := ET.instΛ
                kernel_exact routeML_size_pos X) (lawsE := ET.lawsE) (ME := ET.ME)
      (hsizeE := ET.hsizeE) (Λ := ET.Λ) (instΛ := ET.instΛ) (val := ET.val) (Tb := ET.Tb) (LB := ET.LB) (Gl := ET.Gl)
      (dE := textLabelCount (routeTDatum X)) (act_e := copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort
      X) (routeCodes X) (routeSort_full X))) (envInP := routeEnvIn X d Cp finite ET) (letterP := (routeNTPrograms
      X).readLetter) (letter_run := readLetter_run_route X (routeNTPrograms X)) (codeE := textLabelCode (routeTDatum
      X)) (d₀ := d₀') (code₀ := code₀') (henv := fun x => by
        letI := ET.instΛ
        kernel_exact routeEnvIn_walks X d Cp finite ET x []) (h₀ := fun _ => by kernel_refl) (islandTokProgram :=
          routeIslandTokP X code₀') (hisl := by
        letI := ET.instΛ
        kernel_exact routeIslandTokP_tokens X code₀')
      (topP := routeFItopP X ((liftKindsProgram (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters
      X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))) ((routeDatumAt X
      (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routeRail
      X) (routeTableSide X).table) ((routeNTPrograms X).readLetter) (readLetter_run_route X (routeNTPrograms X))).comp
      (envTokensWordsProgram (routeEnvIn X d Cp finite ET))) ET.Tb ET.LB ET.Gl (routeEnvIn X d Cp finite ET)
      ((routeNTPrograms X).readLetter) (readLetter_run_route X (routeNTPrograms X)) code₀') (htop := fun x a => by
          letI := ET.instΛ
          refine routeFI_htop (hKD := ?_) (hcz := ?_) (henvY := ?_) (hin := ?_) (hout := ?_) (x := x) (a := a)
            (X := X)
            (M := routeML X)
            (hrd := readerCount_le_textLabelCount (routeTDatum X))
            (hrL := routeReaders_le_textLabelCount X)
            (op := (routeLabelledOp_exists X Cp finite
              (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine X) (routeML_col X) (textLabelCode
              (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))).choose)
            (hop := (routeLabelledOp_exists X Cp
              finite (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine X) (routeML_col X)
                (textLabelCode
              (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))).choose_spec.fst)
            (couponOutL := (couponOutLOf
              (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
                X).K.K)
              (routePerm X) (routeDatumAt X (routeTyping X))) (routeReaders X) (routeTD_readerCount_lifted X
                (routeTyping X) _
              _ (routePerm X)) (routeUntyped X (routeTyping X)) (fun b => (routeUntyped_readerCount X (routeTyping X)
              (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) b).symm) (routeCouponImage
              (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite)
                (routeDatum_rangeSection X
              (routeTyping X)) (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ => rfl)) (kindCouponOut
              (routeTDatum X) (routeTD_readerCount_pos X (routeML X)))))
            (carries := routeCarry X)
            (closeL := coreCloseL
              (routeIslandKinds X))
            (st := (fun x => respellState ((routeDesignAt X d Cp finite).replay.run x).1))
            (RW := routeWitnessWalks X (p := (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)) (hpos :=
              routeReaders_pos X (routeML X)) (TP := fun _ => letterSrcTablePieces (transportLabel := (routeTable X
              (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
              (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (ss := routeEnvSs X d Cp finite) (rd :=
                routeEnvRd
              X d Cp finite) (S := routeEnvS X d Cp finite) (hrd := readerCount_le_textLabelCount (routeTDatum X))
                (hrL := routeReaders_le_textLabelCount X) (M := routeML X) (hML := routeML_isLine X) (hcol :=
                  routeML_col X) (op := (routeLabelledOp_exists X Cp finite
              (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine X) (routeML_col X) (textLabelCode
              (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))).choose) (hop :=
                (routeLabelledOp_exists X Cp
              finite (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine X) (routeML_col X)
                (textLabelCode
              (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))).choose_spec.fst) (couponOutL :=
                (couponOutLOf
              (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
                X).K.K)
              (routePerm X) (routeDatumAt X (routeTyping X))) (routeReaders X) (routeTD_readerCount_lifted X
                (routeTyping X) _
              _ (routePerm X)) (routeUntyped X (routeTyping X)) (fun b => (routeUntyped_readerCount X (routeTyping X)
              (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) b).symm) (routeCouponImage
              (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite)
                (routeDatum_rangeSection X
              (routeTyping X)) (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ => rfl)) (kindCouponOut
              (routeTDatum X) (routeTD_readerCount_pos X (routeML X))))) (carries := routeCarry X) (closeL := coreCloseL
              (routeIslandKinds X)) (leafFlag := fun l => ET.leafFlagP.run l) (I := (routeCouponImage
                (routeTypedCouponsOf X
              (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite) (routeDatum_rangeSection X (routeTyping X))
              (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ => rfl))) (couponOut := kindCouponOut
              (routeTDatum X) (routeTD_readerCount_pos X (routeML X))) (cl := stateCl (routeTD X (routeTyping X))
                (tablePerm D
              DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X)) (tr := stateTrT (routeKeyData X (routeTyping X))
              (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X)) (trLabel := (routeTable X (routeTyping
              X)).transportLabel) (Bm := routeTwist X (routeTyping X)) (Tr := routeTable X (routeTyping X)) (NT :=
                (routeTableSide X).NT) (states := {p' | ∃ x, p' = respellState ((routeDesignAt X d Cp
                  finite).replay.run x).1}) (Dᵢ := routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one
                    (routeML X) (routeML_lineOld X) (fun x =>
              ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
              x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)) (coreL := fun l
                => decide
              (l ≠ (routeTable X (routeTyping X)).transportLabel)) (e₀f := fun x => (routeEnv_closed X d Cp finite
                x).choose) (psf := fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (hEf := fun x =>
                  (routeEnv_closed X d Cp
              finite x).choose_spec.choose_spec) (laws₀ := route_laws₀ X) (hcount := (routeTD_readerCount_pos X
                (routeML X))) (hfam := (routeLabelledOp_exists X Cp finite (routeTD_couponsMem X (routeTyping X))
                  (routeML X) (routeML_isLine
              X) (routeML_col X) (textLabelCode (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum
              X))).choose_spec.snd.2) (hmal := (routeLabelledOp_exists X Cp finite (routeTD_couponsMem X (routeTyping
                X))
              (routeML X) (routeML_isLine X) (routeML_col X) (textLabelCode (routeTDatum X))
                (readerCount_le_textLabelCount
              (routeTDatum X))).choose_spec.snd.1) (hcoK := by kernel_refl) (hst := routeFamStates_env X d Cp finite)
                (hc := fun x => by
              kernel_exact routeEnv_hc X d Cp finite x) (htm := by
                kernel_exact routeWitnessOpen_htm X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
                  (routeReaders_pos
                  X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping
                  X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping
                  X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite)
                  (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed X d Cp finite
                  x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x =>
                    (routeEnv_closed X d Cp
                  finite x).choose_spec.choose_spec)) (hsplit := by
            kernel_exact routeWitnessOpen_hsplit X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
              (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X
              (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
              (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d
              Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite)) (hlifts := by
                kernel_exact routeWitnessOpen_hlifts X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
                  (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X
                  (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
                  (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X
                  d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed
                  X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x =>
                  (routeEnv_closed X d Cp finite x).choose_spec.choose_spec)) (Xf := fun _ =>
              routeExtraction X) (hshapes := by
                kernel_exact route_shapes_at X d Cp finite) (hcapR := fun ξ _ _ r _ => routeCapsRead X
              ((routeDesignAt X d Cp finite).replay.run ξ).1 r) (hTin := fun ξ => routeInputUnitG X _
                (routeFinal_terminal X d
              Cp finite ξ) (routeFinal_probes X d Cp finite ξ) (routeFinal_typed X d Cp finite ξ)
                (routeFinal_ownerLabels X d
              Cp finite ξ) (routeFinal_labelComponents X d Cp finite ξ)) (hanc := routeWitnessOpen_hanc) (hfree :=
                fun {_} hT
                typed {_} hv {_} hr => anchorEnd_of_freeEnd_route X
                  hT typed hv hr) (hd' := (routeTD X (routeTyping X)).lo_dual_datum (f
              := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) (hcup := fun ρ a =>
              routeTypedCoupon_cup_lo (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed
                X.finite) ρ a) (couponLettersT := kindCouponOut_letters (routeTDatum X) (routeTD_readerCount_pos X
                  (routeML X))) (hcoT := couponOutLOf_spec _ _ _ _ _ _ _ (routeUntyped_lo X (routeTyping X)
                    (rangeSection (routeLetters X).K)
              (starRingEnd (routeLetters X).K.K) (routePerm X)) (kindCouponOut_letters (routeTDatum X)
              (routeTD_readerCount_pos X (routeML X)))) (hcoL := routeCouponLetters X (routeTD_readerCount_pos X
                (routeML X))) (hA1 := (routeTwist_laws X (routeTyping X)).one) (hact := fun g => copySlotConj_one _ _
                  g) (htabU := routeTableSide_untwisted X) (forcedT := fun l _ u v e he ρ hU =>
                    LiftedLetters.forcedR_typedImage
              (routeCouponImage (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite)
              (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X (routeTyping X)) (RingHom.id _)
                (fun _ =>
              rfl)) (routeTD_laws X (routeTyping X)) (routeTwist X (routeTyping X)) (routeTwist_laws X (routeTyping
                X)).one ρ
              e hU ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X)
                (fun x =>
              ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
              x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).forced l u v e
                he)) (lo := stateLoT (routeTD X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite)) (tp :=
                  stateTpT (routeTD X
              (routeTyping X)) (routeCouponsAt X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite)
                (routeTypedCouponsOf
              X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (RouteCurTD X)
                (routeM₀
              X)) (tin := routeTpTD_input X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
              X).K.K)) (tout := routeTpTD_output X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd
              (routeLetters X).K.K)) (capG := stateCapG (routeTD X (routeTyping X)) (tablePerm D DL DR C X.fixed
                X.finite)
              (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (cur := RouteCurTD X) (m₀ :=
                routeM₀ X)
              (tablePerm_dual D DL DR C X.fixed X.finite)) (Q := RouteTransportQ X) (natural := natural_stateTpT
                (routeTD X
                (routeTyping X)) (routeCouponsAt X (routeTyping X))
              (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X (routeTyping X)) (rangeSection
                (routeLetters X).K)
              (starRingEnd (routeLetters X).K.K) (fun x hx M
              => routeTD_natural_stateTp X (routeTyping X) (routeTD_rangeSection X (routeTyping X)) (routeTD_laws X
              (routeTyping X)) (routeM₀_mem X) x hx M)) (keeps := fun _ N g s₀ s₁ h₀ h₁ =>
                transportKeepsS_typedCouponOut (TD
              := routeTD X (routeTyping X)) (s := tablePerm D DL DR C X.fixed X.finite) (cur := RouteCurTD X) (m₀ :=
                routeM₀
              X) (H := routeCouponsAt X (routeTyping X)) (hTC := routeTypedCouponsOf X (routeTyping X)) (f :=
                rangeSection
              (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)
              (routeCur_perm X (routeTyping X)) (routeCur_tr X (routeTyping X)) (routeM₀_mem X)
              (routeTD_readerCount_pos X (routeML X))
              (routeTD_currentCounts X (routeTyping X) _ _ (routeM₀_mem X)) _ N g s₀ s₁ h₀ h₁) (htrans := fun _ a b e
                he ρ hU
              i fb hpw => routeTransportNodeT X _ rfl _ _ a b e he ρ hU i fb hpw) (hroot := by
                kernel_exact routeOpen_hroot X (st := (fun x => respellState ((routeDesignAt X d Cp
                  finite).replay.run x).1))
                  (p := (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)) (hpos := routeReaders_pos X
                    (routeML X)) (TP
                  := fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel)
                    (coreOf :=
                  routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide
                  X).NT.listOne) (ss := routeEnvSs X d Cp finite) (rd := routeEnvRd X d Cp finite) (S := routeEnvS X
                    d Cp
                  finite) (hrd := readerCount_le_textLabelCount (routeTDatum X)) (hrL :=
                    routeReaders_le_textLabelCount X) (M
                  := routeML X) (carries := routeCarry X) (e₀f := fun x => (routeEnv_closed X d Cp finite x).choose)
                    (psf :=
                  fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (hEf := fun x => (routeEnv_closed X
                    d Cp
                  finite x).choose_spec.choose_spec) (hcount := (routeTD_readerCount_pos X (routeML X))) (hst :=
                  routeFamStates_env X d Cp finite) (hc := routeEnv_hc X d Cp finite) (htm := routeWitnessOpen_htm X
                    (fun x =>
                  ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ =>
                  letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf :=
                    routeCoreOf
                  (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide
                    X).NT.listOne)
                  (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env
                    X d Cp
                  finite) (fun x => (routeEnv_closed X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite
                  x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose_spec))
                    (hsplit :=
                  routeWitnessOpen_hsplit X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
                    (routeReaders_pos X
                  (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping
                    X)).transportLabel)
                  (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
                  (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp
                  finite) (routeFamStates_env X d Cp finite)) (hlifts := routeWitnessOpen_hlifts X (fun x =>
                    ((routeDesignAt X
                  d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces
                    (transportLabel
                  := (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping
                    X))
                  (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite)
                  (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x =>
                  (routeEnv_closed X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite
                    x).choose_spec.choose)
                  (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose_spec)) (Xf := fun _ =>
                    routeExtraction X)
                  (hshapes := route_shapes_at X d Cp finite) (hcapR := fun ξ _ _ r _ => routeCapsRead X ((routeDesignAt
                    X d Cp
                  finite).replay.run ξ).1 r) (hTin := fun ξ => routeInputUnitG X _ (routeFinal_terminal X d Cp finite ξ)
                  (routeFinal_probes X d Cp finite ξ) (routeFinal_typed X d Cp finite ξ) (routeFinal_ownerLabels X d
                    Cp finite
                  ξ) (routeFinal_labelComponents X d Cp finite ξ)) (hanc := routeWitnessOpen_hanc) (hfree := fun {_}
                    hT typed
                  {_} hv {_} hr => anchorEnd_of_freeEnd_route X hT typed hv hr) (tp := stateTpT (routeTD X
                    (routeTyping X))
                  (routeCouponsAt X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X
                    (routeTyping
                  X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (RouteCurTD X) (routeM₀
                    X)) (Q :=
                  RouteTransportQ X) (natural := natural_stateTpT (routeTD X (routeTyping X)) (routeCouponsAt X
                    (routeTyping
                  X)) (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X (routeTyping X)) (rangeSection
                  (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (fun x hx M => routeTD_natural_stateTp X
                    (routeTyping
                  X) (routeTD_rangeSection X (routeTyping X)) (routeTD_laws X (routeTyping X)) (routeM₀_mem X) x hx
                    M))) (hO := by
            kernel_exact routeWitnessOpen_hO X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
              (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X
              (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
              (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d
              Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed X d Cp
              finite x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x =>
              (routeEnv_closed X d Cp finite x).choose_spec.choose_spec)) (hQs := by
                kernel_exact routeWitnessOpen_hQs X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
                  (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X
                  (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
                  (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X
                  d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed
                  X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x =>
                  (routeEnv_closed X d Cp finite x).choose_spec.choose_spec) (routeIslandCReplayOld X (routeTwist_laws
                  X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp
                  finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite x).wellFormed.recipes)
                  (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)) (routeIslandCReplayOld_stripL X))
                    (hcore := fun ξ => routeEntry_coreTablesIn X (routeFinal_terminal X d Cp finite ξ) (route_shapes_at X
                    d Cp
                      finite ξ) _ _) (hsc := fun _ h => by
                        kernel_exact routeStripL_ne_transport X h) (hnat := fun _ => routeLeaf_hnat (routeTD X
                          (routeTyping X)) (rangeSection (routeLetters X).K)
                            (starRingEnd (routeLetters X).K.K) (routePerm X) (routeTD_laws X (routeTyping X))
                            (routeDatumAt X (routeTyping X)) (routeTwist X (routeTyping X)) (routeRail X)
                            (routeTableSide X).table (tablePerm_dual D DL DR C X.fixed X.finite) (routeTwist_laws X
                            (routeTyping X)).one (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X
                            (routeTyping X)) (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML
                            X) (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x =>
                            (routeFinal_terminal X d Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite)
                            (route_shapes_at X d Cp finite)).forced _) (hunt := fun _ => routeLeaf_hunt (routeTD X
                              (routeTyping X)) (rangeSection (routeLetters X).K)
                                (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))
                                (routeRail X) (routeTableSide X).table (tablePerm_dual D DL DR C X.fixed X.finite)
                                (routeTableSide_untwisted X) _) (hleaf := by
                                  kernel_exact routeWitnessOpen_hleaf X (fun x => ((routeDesignAt X d Cp
                                    finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ =>
                                    letterSrcTablePieces (transportLabel := (routeTable X (routeTyping
                                    X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X))
                                    (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne)
                                    (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite)
                                    (routeFamStates_env X d Cp finite) (routeEnv_hc X d Cp finite)))
            (harity := fun x => by
            kernel_exact textBlockArity_of_expand (routeTD X (routeTyping X)) (routeDatumAt X (routeTyping X))
              (routePerm X) (routeTD_laws X (routeTyping X)) (le_refl _) 𝐗 (EvenDatumCore.routeWordsC (routeCutsOf X)) 𝐞
              (respellState ((routeDesignAt X d Cp finite).replay.run x).1) (routeEnv_hexp X d Cp finite x)
              ((routeEnv_closed X d Cp finite x).choose_spec.choose_spec))
            (KDP := ((liftKindsProgram (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters
              X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))) ((routeDatumAt X
              (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
                (routeRail
              X) (routeTableSide X).table) ((routeNTPrograms X).readLetter) (readLetter_run_route X (routeNTPrograms
                X))).comp
              (envTokensWordsProgram (routeEnvIn X d Cp finite ET))))
            (Tb := ET.Tb)
            (LB := ET.LB)
            (Gl := ET.Gl)
            (envInP := routeEnvIn X d Cp finite ET)
            (letterP := (routeNTPrograms
              X).readLetter)
            (letter_run := readLetter_run_route X (routeNTPrograms X))
            (code₀ := code₀')
          · exact envKindsP_run (fun x => (by letI := ET.instΛ; kernel_exact routeEnvIn_walks X d Cp finite ET x []))
                ((routeNTPrograms X).readLetter) (readLetter_run_route X (routeNTPrograms X))
          · intro _ _
            kernel_refl
          · intro x y
            letI := ET.instΛ
            kernel_exact routeEnvIn_walks X d Cp finite ET x y
          · intro _
            kernel_refl
          · intro _
            kernel_refl) (couponLetters := by
                      kernel_exact routeCouponLetters X (routeTD_readerCount_pos X (routeML X)))
      (couponOutLM := mirrorExt (routeRd X) (couponOutLOf (routeLiftedU (routeTD X (routeTyping X)) (rangeSection
      (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X)))
      (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (routeUntyped X (routeTyping
      X)) (fun b => (routeUntyped_readerCount X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd
      (routeLetters X).K.K) b).symm) (routeCouponImage (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR
      C X.fixed X.finite) (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X (routeTyping X))
      (RingHom.id _) (fun _ => rfl)) (kindCouponOut (routeTDatum X) (routeTD_readerCount_pos X (routeML X)))))
      (hco := fun ρ k g tu => mirrorExt_embedIdx (routeRd X) _ ρ k g tu) (φK := RingHom.id _) (hφ := fun _ => rfl)
        (hexp := by
        kernel_exact routeEnv_hexp X d Cp finite)
      (nP := routeWitnessNP X d Cp finite Pt)

without_info_trees
set_option maxHeartbeats 220000 in
/-- **The premises of the data of the support witness at the route from its inputs** (Lemma 14.36):
`RouteWitnessOpenIn.toOpen` at the data of the route. -/
def routeWitnessOpenRoute (ET : RouteEnvTables X) {d₀' : ℕ}
    (code₀' : ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).Perms ↪ Fin d₀') {Λ : Type} [CommGroup Λ]
    {val : Λ →* (routeLetters X).K.Kˣ} (Pt : ProbeTables (routeML X) (routeML_size_pos X) Λ val)
    (Hin : RouteWitnessOpenInAt X d Cp finite ET code₀' Pt) : RouteWitnessOpenAt X d Cp finite ET code₀' :=
  RouteWitnessOpenIn.toOpen X
    (st := (fun x => respellState ((routeDesignAt X d Cp finite).replay.run x).1))
    (p := (fun x => ((routeDesignAt X d Cp finite).replay.run x).1))
    (hpos := routeReaders_pos X (routeML X))
    (TP := fun _ => letterSrcTablePieces (transportLabel := (routeTable X
      (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
      (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne)
    (ss := routeEnvSs X d Cp finite)
    (rd := routeEnvRd
      X d Cp finite)
    (S := routeEnvS X d Cp finite)
    (hq₀ := routeTD_slotWidth_pos X (routeML X))
    (hrd := readerCount_le_textLabelCount (routeTDatum X))
    (hrL := routeReaders_le_textLabelCount X)
    (M := routeML X)
    (hML := routeML_isLine X)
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
    (leafFlag := fun l => ET.leafFlagP.run l)
    (I := (routeCouponImage (routeTypedCouponsOf X
      (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite) (routeDatum_rangeSection X (routeTyping X))
      (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ => rfl)))
    (couponOut := kindCouponOut
      (routeTDatum X) (routeTD_readerCount_pos X (routeML X)))
    (cl := stateCl (routeTD X (routeTyping X)) (tablePerm D
      DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X))
    (tr := stateTrT (routeKeyData X (routeTyping X))
      (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X))
    (trLabel := (routeTable X (routeTyping
      X)).transportLabel)
    (Bm := routeTwist X (routeTyping X))
    (Tr := routeTable X (routeTyping X))
    (NT := (routeTableSide X).NT)
    (states := {p' | ∃ x, p' = respellState ((routeDesignAt X d Cp finite).replay.run x).1})
    (Dᵢ := routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
      ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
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
    (hcoK := by kernel_refl)
    (hst := routeFamStates_env X d Cp finite)
    (hc := fun x => by
      kernel_exact routeEnv_hc X d Cp finite x)
    (htm := by
        kernel_exact routeWitnessOpen_htm X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos
          X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping
          X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping
          X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite)
          (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed X d Cp finite
          x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp
          finite x).choose_spec.choose_spec))
    (hsplit := by
            kernel_exact routeWitnessOpen_hsplit X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
              (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X
              (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
              (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d
              Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite))
    (hlifts := by
                kernel_exact routeWitnessOpen_hlifts X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
                  (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X
                  (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
                  (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X
                  d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed
                  X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x =>
                  (routeEnv_closed X d Cp finite x).choose_spec.choose_spec))
    (Xf := fun _ =>
      routeExtraction X)
    (hshapes := by
        kernel_exact route_shapes_at X d Cp finite)
    (hcapR := fun ξ _ _ r _ => routeCapsRead X
      ((routeDesignAt X d Cp finite).replay.run ξ).1 r)
    (hTin := fun ξ => routeInputUnitG X _ (routeFinal_terminal X d
      Cp finite ξ) (routeFinal_probes X d Cp finite ξ) (routeFinal_typed X d Cp finite ξ) (routeFinal_ownerLabels X d
      Cp finite ξ) (routeFinal_labelComponents X d Cp finite ξ))
    (hanc := routeWitnessOpen_hanc)
    (hfree := fun {_} hT
        typed {_} hv {_} hr => anchorEnd_of_freeEnd_route X
          hT typed hv hr)
    (hd' := (routeTD X (routeTyping X)).lo_dual_datum (f
      := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
    (hcup := fun ρ a =>
      routeTypedCoupon_cup_lo (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite) ρ a)
    (couponLettersT := kindCouponOut_letters (routeTDatum X) (routeTD_readerCount_pos X (routeML X)))
    (hcoT := couponOutLOf_spec _ _ _ _ _ _ _ (routeUntyped_lo X (routeTyping X) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routePerm X)) (kindCouponOut_letters (routeTDatum X)
      (routeTD_readerCount_pos X (routeML X))))
    (hcoL := routeCouponLetters X (routeTD_readerCount_pos X (routeML X)))
    (hA1 := (routeTwist_laws X (routeTyping X)).one)
    (hact := fun g => copySlotConj_one _ _ g)
    (htabU := routeTableSide_untwisted X)
    (forcedT := fun l _ u v e he ρ hU => LiftedLetters.forcedR_typedImage
      (routeCouponImage (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite)
      (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ =>
      rfl)) (routeTD_laws X (routeTyping X)) (routeTwist X (routeTyping X)) (routeTwist_laws X (routeTyping X)).one ρ
      e hU ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
      ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).forced l u v e he))
    (lo := stateLoT (routeTD X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite))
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
    (natural := natural_stateTpT (routeTD X
        (routeTyping X)) (routeCouponsAt X (routeTyping X))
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
    (hroot := by
        kernel_exact routeOpen_hroot X (st := (fun x => respellState ((routeDesignAt X d Cp finite).replay.run x).1))
          (p := (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)) (hpos := routeReaders_pos X (routeML X)) (TP
          := fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf :=
          routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide
          X).NT.listOne) (ss := routeEnvSs X d Cp finite) (rd := routeEnvRd X d Cp finite) (S := routeEnvS X d Cp
          finite) (hrd := readerCount_le_textLabelCount (routeTDatum X)) (hrL := routeReaders_le_textLabelCount X) (M
          := routeML X) (carries := routeCarry X) (e₀f := fun x => (routeEnv_closed X d Cp finite x).choose) (psf :=
          fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (hEf := fun x => (routeEnv_closed X d Cp
          finite x).choose_spec.choose_spec) (hcount := (routeTD_readerCount_pos X (routeML X))) (hst :=
          routeFamStates_env X d Cp finite) (hc := routeEnv_hc X d Cp finite) (htm := routeWitnessOpen_htm X (fun x =>
          ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ =>
          letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf
          (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne)
          (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp
          finite) (fun x => (routeEnv_closed X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite
          x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose_spec)) (hsplit :=
          routeWitnessOpen_hsplit X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X
          (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel)
          (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
          (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp
          finite) (routeFamStates_env X d Cp finite)) (hlifts := routeWitnessOpen_hlifts X (fun x => ((routeDesignAt X
          d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel
          := (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X))
          (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite)
          (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x =>
          (routeEnv_closed X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose)
          (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose_spec)) (Xf := fun _ => routeExtraction X)
          (hshapes := route_shapes_at X d Cp finite) (hcapR := fun ξ _ _ r _ => routeCapsRead X ((routeDesignAt X d Cp
          finite).replay.run ξ).1 r) (hTin := fun ξ => routeInputUnitG X _ (routeFinal_terminal X d Cp finite ξ)
          (routeFinal_probes X d Cp finite ξ) (routeFinal_typed X d Cp finite ξ) (routeFinal_ownerLabels X d Cp finite
          ξ) (routeFinal_labelComponents X d Cp finite ξ)) (hanc := routeWitnessOpen_hanc) (hfree := fun {_} hT typed
          {_} hv {_} hr => anchorEnd_of_freeEnd_route X hT typed hv hr) (tp := stateTpT (routeTD X (routeTyping X))
          (routeCouponsAt X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X (routeTyping
          X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (RouteCurTD X) (routeM₀ X)) (Q :=
          RouteTransportQ X) (natural := natural_stateTpT (routeTD X (routeTyping X)) (routeCouponsAt X (routeTyping
          X)) (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X (routeTyping X)) (rangeSection
          (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (fun x hx M => routeTD_natural_stateTp X (routeTyping
          X) (routeTD_rangeSection X (routeTyping X)) (routeTD_laws X (routeTyping X)) (routeM₀_mem X) x hx M)))
    (hO := by
            kernel_exact routeWitnessOpen_hO X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
              (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X
              (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
              (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d
              Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed X d Cp
              finite x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x =>
              (routeEnv_closed X d Cp finite x).choose_spec.choose_spec))
    (hQs := by
                kernel_exact routeWitnessOpen_hQs X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
                  (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X
                  (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
                  (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X
                  d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed
                  X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x =>
                  (routeEnv_closed X d Cp finite x).choose_spec.choose_spec) (routeIslandCReplayOld X (routeTwist_laws
                  X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp
                  finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite x).wellFormed.recipes)
                  (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)) (routeIslandCReplayOld_stripL X))
    (hcore := fun ξ => routeEntry_coreTablesIn X (routeFinal_terminal X d Cp finite ξ) (route_shapes_at X
                    d Cp
                      finite ξ) _ _)
    (hsc := fun _ h => by
                        kernel_exact routeStripL_ne_transport X h)
    (hnat := fun _ => routeLeaf_hnat (routeTD X
                          (routeTyping X)) (rangeSection (routeLetters X).K)
                            (starRingEnd (routeLetters X).K.K) (routePerm X) (routeTD_laws X (routeTyping X))
                            (routeDatumAt X (routeTyping X)) (routeTwist X (routeTyping X)) (routeRail X)
                            (routeTableSide X).table (tablePerm_dual D DL DR C X.fixed X.finite) (routeTwist_laws X
                            (routeTyping X)).one (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X
                            (routeTyping X)) (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML
                            X) (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x =>
                            (routeFinal_terminal X d Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite)
                            (route_shapes_at X d Cp finite)).forced _)
    (hunt := fun _ => routeLeaf_hunt (routeTD X
                              (routeTyping X)) (rangeSection (routeLetters X).K)
                                (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))
                                (routeRail X) (routeTableSide X).table (tablePerm_dual D DL DR C X.fixed X.finite)
                                (routeTableSide_untwisted X) _)
    (hleaf := by
                                  kernel_exact routeWitnessOpen_hleaf X (fun x => ((routeDesignAt X d Cp
                                    finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ =>
                                    letterSrcTablePieces (transportLabel := (routeTable X (routeTyping
                                    X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X))
                                    (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne)
                                    (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite)
                                    (routeFamStates_env X d Cp finite) (routeEnv_hc X d Cp finite))
    (harity := fun x => by
            kernel_exact textBlockArity_of_expand (routeTD X (routeTyping X)) (routeDatumAt X (routeTyping X))
              (routePerm X) (routeTD_laws X (routeTyping X)) (le_refl _) 𝐗 (EvenDatumCore.routeWordsC (routeCutsOf X)) 𝐞
              (respellState ((routeDesignAt X d Cp finite).replay.run x).1) (routeEnv_hexp X d Cp finite x)
              ((routeEnv_closed X d Cp finite x).choose_spec.choose_spec))
    (WL := routeWL X)
    (hsize := by
                letI := ET.instΛ
                kernel_exact routeML_size_pos X)
    (lawsE := ET.lawsE)
    (ME := ET.ME)
    (hsizeE := ET.hsizeE)
    (Λ := ET.Λ)
    (instΛ := ET.instΛ)
    (val := ET.val)
    (Tb := ET.Tb)
    (LB := ET.LB)
    (Gl := ET.Gl)
    (dE := textLabelCount (routeTDatum X))
    (act_e := copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort
      X) (routeCodes X) (routeSort_full X)))
    (envInP := routeEnvIn X d Cp finite ET)
    (letterP := (routeNTPrograms
      X).readLetter)
    (letter_run := readLetter_run_route X (routeNTPrograms X))
    (codeE := textLabelCode (routeTDatum
      X))
    (d₀ := d₀')
    (code₀ := code₀')
    (henv := fun x => by
        letI := ET.instΛ
        kernel_exact routeEnvIn_walks X d Cp finite ET x [])
    (h₀ := fun _ => by kernel_refl)
    (islandTokProgram := routeIslandTokP X code₀')
    (hisl := by
        letI := ET.instΛ
        kernel_exact routeIslandTokP_tokens X code₀')
    (topP := routeFItopP X ((liftKindsProgram (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters
      X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))) ((routeDatumAt X
      (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routeRail
      X) (routeTableSide X).table) ((routeNTPrograms X).readLetter) (readLetter_run_route X (routeNTPrograms X))).comp
      (envTokensWordsProgram (routeEnvIn X d Cp finite ET))) ET.Tb ET.LB ET.Gl (routeEnvIn X d Cp finite ET)
      ((routeNTPrograms X).readLetter) (readLetter_run_route X (routeNTPrograms X)) code₀')
    (htop := fun x a => by
          letI := ET.instΛ
          refine routeFI_htop (hKD := ?_) (hcz := ?_) (henvY := ?_) (hin := ?_) (hout := ?_) (x := x) (a := a)
            (X := X)
            (M := routeML X)
            (hrd := readerCount_le_textLabelCount (routeTDatum X))
            (hrL := routeReaders_le_textLabelCount X)
            (op := (routeLabelledOp_exists X Cp finite
              (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine X) (routeML_col X) (textLabelCode
              (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))).choose)
            (hop := (routeLabelledOp_exists X Cp
              finite (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine X) (routeML_col X)
                (textLabelCode
              (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))).choose_spec.fst)
            (couponOutL := (couponOutLOf
              (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
                X).K.K)
              (routePerm X) (routeDatumAt X (routeTyping X))) (routeReaders X) (routeTD_readerCount_lifted X
                (routeTyping X) _
              _ (routePerm X)) (routeUntyped X (routeTyping X)) (fun b => (routeUntyped_readerCount X (routeTyping X)
              (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) b).symm) (routeCouponImage
              (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite)
                (routeDatum_rangeSection X
              (routeTyping X)) (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ => rfl)) (kindCouponOut
              (routeTDatum X) (routeTD_readerCount_pos X (routeML X)))))
            (carries := routeCarry X)
            (closeL := coreCloseL
              (routeIslandKinds X))
            (st := (fun x => respellState ((routeDesignAt X d Cp finite).replay.run x).1))
            (RW := routeWitnessWalks X (p := (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)) (hpos :=
              routeReaders_pos X (routeML X)) (TP := fun _ => letterSrcTablePieces (transportLabel := (routeTable X
              (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
              (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (ss := routeEnvSs X d Cp finite) (rd :=
                routeEnvRd
              X d Cp finite) (S := routeEnvS X d Cp finite) (hrd := readerCount_le_textLabelCount (routeTDatum X))
                (hrL := routeReaders_le_textLabelCount X) (M := routeML X) (hML := routeML_isLine X) (hcol :=
                  routeML_col X) (op := (routeLabelledOp_exists X Cp finite
              (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine X) (routeML_col X) (textLabelCode
              (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))).choose) (hop :=
                (routeLabelledOp_exists X Cp
              finite (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine X) (routeML_col X)
                (textLabelCode
              (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))).choose_spec.fst) (couponOutL :=
                (couponOutLOf
              (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
                X).K.K)
              (routePerm X) (routeDatumAt X (routeTyping X))) (routeReaders X) (routeTD_readerCount_lifted X
                (routeTyping X) _
              _ (routePerm X)) (routeUntyped X (routeTyping X)) (fun b => (routeUntyped_readerCount X (routeTyping X)
              (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) b).symm) (routeCouponImage
              (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite)
                (routeDatum_rangeSection X
              (routeTyping X)) (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ => rfl)) (kindCouponOut
              (routeTDatum X) (routeTD_readerCount_pos X (routeML X))))) (carries := routeCarry X) (closeL := coreCloseL
              (routeIslandKinds X)) (leafFlag := fun l => ET.leafFlagP.run l) (I := (routeCouponImage
                (routeTypedCouponsOf X
              (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite) (routeDatum_rangeSection X (routeTyping X))
              (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ => rfl))) (couponOut := kindCouponOut
              (routeTDatum X) (routeTD_readerCount_pos X (routeML X))) (cl := stateCl (routeTD X (routeTyping X))
                (tablePerm D
              DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X)) (tr := stateTrT (routeKeyData X (routeTyping X))
              (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X)) (trLabel := (routeTable X (routeTyping
              X)).transportLabel) (Bm := routeTwist X (routeTyping X)) (Tr := routeTable X (routeTyping X)) (NT :=
                (routeTableSide X).NT) (states := {p' | ∃ x, p' = respellState ((routeDesignAt X d Cp
                  finite).replay.run x).1}) (Dᵢ := routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one
                    (routeML X) (routeML_lineOld X) (fun x =>
              ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
              x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)) (coreL := fun l
                => decide
              (l ≠ (routeTable X (routeTyping X)).transportLabel)) (e₀f := fun x => (routeEnv_closed X d Cp finite
                x).choose) (psf := fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (hEf := fun x =>
                  (routeEnv_closed X d Cp
              finite x).choose_spec.choose_spec) (laws₀ := route_laws₀ X) (hcount := (routeTD_readerCount_pos X
                (routeML X))) (hfam := (routeLabelledOp_exists X Cp finite (routeTD_couponsMem X (routeTyping X))
                  (routeML X) (routeML_isLine
              X) (routeML_col X) (textLabelCode (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum
              X))).choose_spec.snd.2) (hmal := (routeLabelledOp_exists X Cp finite (routeTD_couponsMem X (routeTyping
                X))
              (routeML X) (routeML_isLine X) (routeML_col X) (textLabelCode (routeTDatum X))
                (readerCount_le_textLabelCount
              (routeTDatum X))).choose_spec.snd.1) (hcoK := by kernel_refl) (hst := routeFamStates_env X d Cp finite)
                (hc := fun x => by
              kernel_exact routeEnv_hc X d Cp finite x) (htm := by
                kernel_exact routeWitnessOpen_htm X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
                  (routeReaders_pos
                  X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping
                  X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping
                  X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite)
                  (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed X d Cp finite
                  x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x =>
                    (routeEnv_closed X d Cp
                  finite x).choose_spec.choose_spec)) (hsplit := by
            kernel_exact routeWitnessOpen_hsplit X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
              (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X
              (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
              (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d
              Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite)) (hlifts := by
                kernel_exact routeWitnessOpen_hlifts X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
                  (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X
                  (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
                  (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X
                  d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed
                  X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x =>
                  (routeEnv_closed X d Cp finite x).choose_spec.choose_spec)) (Xf := fun _ =>
              routeExtraction X) (hshapes := by
                kernel_exact route_shapes_at X d Cp finite) (hcapR := fun ξ _ _ r _ => routeCapsRead X
              ((routeDesignAt X d Cp finite).replay.run ξ).1 r) (hTin := fun ξ => routeInputUnitG X _
                (routeFinal_terminal X d
              Cp finite ξ) (routeFinal_probes X d Cp finite ξ) (routeFinal_typed X d Cp finite ξ)
                (routeFinal_ownerLabels X d
              Cp finite ξ) (routeFinal_labelComponents X d Cp finite ξ)) (hanc := routeWitnessOpen_hanc) (hfree :=
                fun {_} hT
                typed {_} hv {_} hr => anchorEnd_of_freeEnd_route X
                  hT typed hv hr) (hd' := (routeTD X (routeTyping X)).lo_dual_datum (f
              := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) (hcup := fun ρ a =>
              routeTypedCoupon_cup_lo (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed
                X.finite) ρ a) (couponLettersT := kindCouponOut_letters (routeTDatum X) (routeTD_readerCount_pos X
                  (routeML X))) (hcoT := couponOutLOf_spec _ _ _ _ _ _ _ (routeUntyped_lo X (routeTyping X)
                    (rangeSection (routeLetters X).K)
              (starRingEnd (routeLetters X).K.K) (routePerm X)) (kindCouponOut_letters (routeTDatum X)
              (routeTD_readerCount_pos X (routeML X)))) (hcoL := routeCouponLetters X (routeTD_readerCount_pos X
                (routeML X))) (hA1 := (routeTwist_laws X (routeTyping X)).one) (hact := fun g => copySlotConj_one _ _
                  g) (htabU := routeTableSide_untwisted X) (forcedT := fun l _ u v e he ρ hU =>
                    LiftedLetters.forcedR_typedImage
              (routeCouponImage (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite)
              (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X (routeTyping X)) (RingHom.id _)
                (fun _ =>
              rfl)) (routeTD_laws X (routeTyping X)) (routeTwist X (routeTyping X)) (routeTwist_laws X (routeTyping
                X)).one ρ
              e hU ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X)
                (fun x =>
              ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
              x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).forced l u v e
                he)) (lo := stateLoT (routeTD X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite)) (tp :=
                  stateTpT (routeTD X
              (routeTyping X)) (routeCouponsAt X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite)
                (routeTypedCouponsOf
              X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (RouteCurTD X)
                (routeM₀
              X)) (tin := routeTpTD_input X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
              X).K.K)) (tout := routeTpTD_output X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd
              (routeLetters X).K.K)) (capG := stateCapG (routeTD X (routeTyping X)) (tablePerm D DL DR C X.fixed
                X.finite)
              (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (cur := RouteCurTD X) (m₀ :=
                routeM₀ X)
              (tablePerm_dual D DL DR C X.fixed X.finite)) (Q := RouteTransportQ X) (natural := natural_stateTpT
                (routeTD X
                (routeTyping X)) (routeCouponsAt X (routeTyping X))
              (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X (routeTyping X)) (rangeSection
                (routeLetters X).K)
              (starRingEnd (routeLetters X).K.K) (fun x hx M
              => routeTD_natural_stateTp X (routeTyping X) (routeTD_rangeSection X (routeTyping X)) (routeTD_laws X
              (routeTyping X)) (routeM₀_mem X) x hx M)) (keeps := fun _ N g s₀ s₁ h₀ h₁ =>
                transportKeepsS_typedCouponOut (TD
              := routeTD X (routeTyping X)) (s := tablePerm D DL DR C X.fixed X.finite) (cur := RouteCurTD X) (m₀ :=
                routeM₀
              X) (H := routeCouponsAt X (routeTyping X)) (hTC := routeTypedCouponsOf X (routeTyping X)) (f :=
                rangeSection
              (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)
              (routeCur_perm X (routeTyping X)) (routeCur_tr X (routeTyping X)) (routeM₀_mem X)
              (routeTD_readerCount_pos X (routeML X))
              (routeTD_currentCounts X (routeTyping X) _ _ (routeM₀_mem X)) _ N g s₀ s₁ h₀ h₁) (htrans := fun _ a b e
                he ρ hU
              i fb hpw => routeTransportNodeT X _ rfl _ _ a b e he ρ hU i fb hpw) (hroot := by
                kernel_exact routeOpen_hroot X (st := (fun x => respellState ((routeDesignAt X d Cp
                  finite).replay.run x).1))
                  (p := (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)) (hpos := routeReaders_pos X
                    (routeML X)) (TP
                  := fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel)
                    (coreOf :=
                  routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide
                  X).NT.listOne) (ss := routeEnvSs X d Cp finite) (rd := routeEnvRd X d Cp finite) (S := routeEnvS X
                    d Cp
                  finite) (hrd := readerCount_le_textLabelCount (routeTDatum X)) (hrL :=
                    routeReaders_le_textLabelCount X) (M
                  := routeML X) (carries := routeCarry X) (e₀f := fun x => (routeEnv_closed X d Cp finite x).choose)
                    (psf :=
                  fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (hEf := fun x => (routeEnv_closed X
                    d Cp
                  finite x).choose_spec.choose_spec) (hcount := (routeTD_readerCount_pos X (routeML X))) (hst :=
                  routeFamStates_env X d Cp finite) (hc := routeEnv_hc X d Cp finite) (htm := routeWitnessOpen_htm X
                    (fun x =>
                  ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ =>
                  letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf :=
                    routeCoreOf
                  (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide
                    X).NT.listOne)
                  (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env
                    X d Cp
                  finite) (fun x => (routeEnv_closed X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite
                  x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose_spec))
                    (hsplit :=
                  routeWitnessOpen_hsplit X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
                    (routeReaders_pos X
                  (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping
                    X)).transportLabel)
                  (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
                  (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp
                  finite) (routeFamStates_env X d Cp finite)) (hlifts := routeWitnessOpen_hlifts X (fun x =>
                    ((routeDesignAt X
                  d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces
                    (transportLabel
                  := (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping
                    X))
                  (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite)
                  (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x =>
                  (routeEnv_closed X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite
                    x).choose_spec.choose)
                  (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose_spec)) (Xf := fun _ =>
                    routeExtraction X)
                  (hshapes := route_shapes_at X d Cp finite) (hcapR := fun ξ _ _ r _ => routeCapsRead X ((routeDesignAt
                    X d Cp
                  finite).replay.run ξ).1 r) (hTin := fun ξ => routeInputUnitG X _ (routeFinal_terminal X d Cp finite ξ)
                  (routeFinal_probes X d Cp finite ξ) (routeFinal_typed X d Cp finite ξ) (routeFinal_ownerLabels X d
                    Cp finite
                  ξ) (routeFinal_labelComponents X d Cp finite ξ)) (hanc := routeWitnessOpen_hanc) (hfree := fun {_}
                    hT typed
                  {_} hv {_} hr => anchorEnd_of_freeEnd_route X hT typed hv hr) (tp := stateTpT (routeTD X
                    (routeTyping X))
                  (routeCouponsAt X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X
                    (routeTyping
                  X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (RouteCurTD X) (routeM₀
                    X)) (Q :=
                  RouteTransportQ X) (natural := natural_stateTpT (routeTD X (routeTyping X)) (routeCouponsAt X
                    (routeTyping
                  X)) (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X (routeTyping X)) (rangeSection
                  (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (fun x hx M => routeTD_natural_stateTp X
                    (routeTyping
                  X) (routeTD_rangeSection X (routeTyping X)) (routeTD_laws X (routeTyping X)) (routeM₀_mem X) x hx
                    M))) (hO := by
            kernel_exact routeWitnessOpen_hO X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
              (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X
              (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
              (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d
              Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed X d Cp
              finite x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x =>
              (routeEnv_closed X d Cp finite x).choose_spec.choose_spec)) (hQs := by
                kernel_exact routeWitnessOpen_hQs X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
                  (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X
                  (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
                  (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X
                  d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed
                  X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x =>
                  (routeEnv_closed X d Cp finite x).choose_spec.choose_spec) (routeIslandCReplayOld X (routeTwist_laws
                  X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp
                  finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite x).wellFormed.recipes)
                  (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)) (routeIslandCReplayOld_stripL X))
                    (hcore := fun ξ => routeEntry_coreTablesIn X (routeFinal_terminal X d Cp finite ξ) (route_shapes_at X
                    d Cp
                      finite ξ) _ _) (hsc := fun _ h => by
                        kernel_exact routeStripL_ne_transport X h) (hnat := fun _ => routeLeaf_hnat (routeTD X
                          (routeTyping X)) (rangeSection (routeLetters X).K)
                            (starRingEnd (routeLetters X).K.K) (routePerm X) (routeTD_laws X (routeTyping X))
                            (routeDatumAt X (routeTyping X)) (routeTwist X (routeTyping X)) (routeRail X)
                            (routeTableSide X).table (tablePerm_dual D DL DR C X.fixed X.finite) (routeTwist_laws X
                            (routeTyping X)).one (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X
                            (routeTyping X)) (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML
                            X) (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x =>
                            (routeFinal_terminal X d Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite)
                            (route_shapes_at X d Cp finite)).forced _) (hunt := fun _ => routeLeaf_hunt (routeTD X
                              (routeTyping X)) (rangeSection (routeLetters X).K)
                                (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))
                                (routeRail X) (routeTableSide X).table (tablePerm_dual D DL DR C X.fixed X.finite)
                                (routeTableSide_untwisted X) _) (hleaf := by
                                  kernel_exact routeWitnessOpen_hleaf X (fun x => ((routeDesignAt X d Cp
                                    finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ =>
                                    letterSrcTablePieces (transportLabel := (routeTable X (routeTyping
                                    X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X))
                                    (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne)
                                    (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite)
                                    (routeFamStates_env X d Cp finite) (routeEnv_hc X d Cp finite)))
            (harity := fun x => by
            kernel_exact textBlockArity_of_expand (routeTD X (routeTyping X)) (routeDatumAt X (routeTyping X))
              (routePerm X) (routeTD_laws X (routeTyping X)) (le_refl _) 𝐗 (EvenDatumCore.routeWordsC (routeCutsOf X)) 𝐞
              (respellState ((routeDesignAt X d Cp finite).replay.run x).1) (routeEnv_hexp X d Cp finite x)
              ((routeEnv_closed X d Cp finite x).choose_spec.choose_spec))
            (KDP := ((liftKindsProgram (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters
              X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))) ((routeDatumAt X
              (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
                (routeRail
              X) (routeTableSide X).table) ((routeNTPrograms X).readLetter) (readLetter_run_route X (routeNTPrograms
                X))).comp
              (envTokensWordsProgram (routeEnvIn X d Cp finite ET))))
            (Tb := ET.Tb)
            (LB := ET.LB)
            (Gl := ET.Gl)
            (envInP := routeEnvIn X d Cp finite ET)
            (letterP := (routeNTPrograms
              X).readLetter)
            (letter_run := readLetter_run_route X (routeNTPrograms X))
            (code₀ := code₀')
          · exact envKindsP_run (fun x => (by letI := ET.instΛ; kernel_exact routeEnvIn_walks X d Cp finite ET x []))
                ((routeNTPrograms X).readLetter) (readLetter_run_route X (routeNTPrograms X))
          · intro _ _
            kernel_refl
          · intro x y
            letI := ET.instΛ
            kernel_exact routeEnvIn_walks X d Cp finite ET x y
          · intro _
            kernel_refl
          · intro _
            kernel_refl)
    (couponLetters := by
                      kernel_exact routeCouponLetters X (routeTD_readerCount_pos X (routeML X)))
    (couponOutLM := mirrorExt (routeRd X) (couponOutLOf (routeLiftedU (routeTD X (routeTyping X)) (rangeSection
      (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X)))
      (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (routeUntyped X (routeTyping
      X)) (fun b => (routeUntyped_readerCount X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd
      (routeLetters X).K.K) b).symm) (routeCouponImage (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR
      C X.fixed X.finite) (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X (routeTyping X))
      (RingHom.id _) (fun _ => rfl)) (kindCouponOut (routeTDatum X) (routeTD_readerCount_pos X (routeML X)))))
    (hco := fun ρ k g tu => mirrorExt_embedIdx (routeRd X) _ ρ k g tu)
    (φK := RingHom.id _)
    (hφ := fun _ => rfl)
    (hexp := by
        kernel_exact routeEnv_hexp X d Cp finite)
    (nP := routeWitnessNP X d Cp finite Pt)
    Hin

end Route

end SymPlGH.Record.Direct
