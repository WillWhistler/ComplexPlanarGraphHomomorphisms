module

public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessOpenOf
public import SymPlGH.Even.Direct.RouteCore.RouteCoreAtRoute
public import SymPlGH.Even.Direct.RouteCore.RouteCoreCover
public import SymPlGH.Even.Direct.RouteCore.RouteCoreLeafDataT
public import SymPlGH.Even.Direct.RouteCore.RouteCoreVisitCodes
public import SymPlGH.Evaluation.Odd.Record.Core.CoreSegPreFacts
public import SymPlGH.Evaluation.Odd.Record.Row.RowVisitLabelsComap
public import SymPlGH.Evaluation.Odd.Record.Core.CoreLeafSupportDen
public import SymPlGH.Even.Direct.Route.RouteKeptCoords
public import SymPlGH.Even.Direct.Route.RouteKeptLeaves
public import SymPlGH.Evaluation.Odd.Record.OracleFitsSub
public import SymPlGH.Even.Direct.Route.RouteKeyKBounds
public import SymPlGH.Even.Direct.RouteCore.RouteCoreLeafHWFitsMapSig
public import SymPlGH.Even.Direct.Core.CoreVisitPush
public import SymPlGH.Even.Direct.Route.RouteHandleRouteKL
public import SymPlGH.Evaluation.Odd.Record.Core.CoreStripVars
public import SymPlGH.Even.Direct.RouteCore.RouteCoreOffMapSig
public import SymPlGH.Even.Direct.Core.CoreFitsMapSig
public import SymPlGH.Even.Direct.Core.CoreWordsReachedMapSig
public import SymPlGH.Even.Direct.OutLettersMirror
public import SymPlGH.Even.Direct.Route.RouteMirrorExpand
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Util.KernelParts
public import SymPlGH.Even.Direct.Route.Notation
public import SymPlGH.Even.Direct.RouteCore.Notation

/-!
# The data of the block of a visited island core of the walk of the support witness

See Lemma 14.36 (at an island coefficient) and Lemma 14.37.
-/

@[expose] public section

set_option linter.unusedSectionVars false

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

section IslandTable

without_info_trees
/-- **The closure of an island core is a table node.** -/
theorem islandCoreCK_table {n : ℕ} {S : CouponSignature n} {closeL localL stripL leafL : ℕ → Bool} {c U : CExpr S}
    (h : IslandCoreCK closeL localL stripL leafL (.comp c U)) : ∃ l s t, c = CExpr.table l s t := by
  cases c
  all_goals first | exact ⟨_, _, _, rfl⟩ | exact False.elim h

end IslandTable

section Route

open SymPlGH.Source SymPlGH.Record.Direct.CoreProg
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Decision.Even.Exist
open SymPlGH.Algorithm.Bands SymPlGH.Record.Direct.KeyRuns SymPlGH.Record.Direct.CutGraph

set_option quotPrecheck false
set_option hygiene false
without_info_trees
local notation "Recipe" => SymPlGH.Record.Direct.Expr
without_info_trees
local notation "𝐂" => (routeTD X (routeTyping X))
without_info_trees
local notation "𝐂₀" => (routeDatumAt X (routeTyping X))
without_info_trees
local notation "𝐟" => (rangeSection (routeLetters X).K)
without_info_trees
local notation "𝐜" => (starRingEnd (routeLetters X).K.K)
without_info_trees
local notation "𝐗" => (routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table
without_info_trees
local notation "𝐞" => (routeDatumAt X (routeTyping X)).routeCC (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeTable X (routeTyping X)) (routeRail X) (routeTableSide X).table
  (routeTableSide X).NT (routeCutsOf X)
without_info_trees
local notation "𝔞" => (copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X)))
without_info_trees
local notation "𝔱𝔰" => (copySigma (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X)))
without_info_trees
local notation "𝔥𝔄" => (routeTwist_laws X (routeTyping X))
without_info_trees
local notation "𝔥𝔗" => (routeTD_twistsLetters X (routeTyping X) (routePerm X) (fun _ => rfl)
  (tablePerm_dual D DL DR C X.fixed X.finite) (routeTD_laws X (routeTyping X)))
without_info_trees
local notation "𝔪" => (tablePerm_dual D DL DR C X.fixed X.finite)
without_info_trees
local notation "𝔥𝔄₁" => (routeTwist_laws X (routeTyping X)).one
without_info_trees
local notation "𝔣₀" => (routeDatum_rangeSection X (routeTyping X))
without_info_trees
local notation "𝔣₁" => (routeTD_rangeSection X (routeTyping X))
without_info_trees
local notation "LO" => (routeTableSide X).NT.listOne
without_info_trees
local notation "TS" => (letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
without_info_trees
local notation "CR" ξ:max => (cutReadsOf (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
  (routeDeco X (p ξ)) hpos (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
  (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
  (respellState (p ξ)) (TP ξ) (ss ξ) (rd ξ))
without_info_trees
local notation "𝐏𝐟" => (routeFamPf X p hpos TP ss rd S)
without_info_trees
local notation "𝐜𝐟" => (routeFamCf X p hpos S)
without_info_trees
local notation "𝐦𝐤𝐟" => (routeFamMk X p)
without_info_trees
local notation "𝐓𝐦𝐟" => (routeFamTm X p hpos TP ss rd S)
without_info_trees
local notation "𝐖𝐬𝐟" => (routeFamWs X p hpos TP ss rd)
without_info_trees
local notation "𝐖𝐨𝐟" => (routeFamWo X p hpos TP ss rd S)
without_info_trees
local notation "𝐰𝐩𝐟" => (routeFamWp X p hpos TP ss rd S)
without_info_trees
local notation "𝐃₀𝐟" => (routeFamD₀ X p hpos)
without_info_trees
local notation "𝐫𝐎𝐟𝐟" => fun ξ => routeFamRefOff X (p ξ) (CR ξ) (S ξ)
without_info_trees
local notation "PCW[" p ", " S "]" =>
  compactDecoW (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts
without_info_trees
local notation "PHI[" p ", " S "]" =>
  phiTableW (fun _ => routeRecipeDatum X p) (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts
without_info_trees
local notation "𝐭𝐥" => (routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X))
without_info_trees
local notation "𝐥𝐨𝐓" => (routeTD X (routeTyping X)).lo
without_info_trees
local notation "𝐮𝐧" => (routeUntyped X (routeTyping X))
without_info_trees
local notation "𝐡𝐮𝐧" => fun b => (routeUntyped_readerCount X (routeTyping X) 𝐟 𝐜 b).symm
without_info_trees
local notation "𝐡𝐮𝐧𝐥𝐨" => (routeUntyped_lo X (routeTyping X) 𝐟 𝐜 (routePerm X))
without_info_trees
local notation "𝐡𝐜𝐔" => (routeUntyped_readerCount X (routeTyping X) 𝐟 𝐜)
without_info_trees
local notation "𝐡𝐫₀" => (routeTD_readerCount_lifted X (routeTyping X) 𝐟 𝐜 (routePerm X))
without_info_trees
local notation "𝐡𝐥𝐨" => (routeWord_hlo X)
without_info_trees
local notation "𝐡𝐝𝐮" => (routeWord_hdual X)
without_info_trees
local notation "𝐡𝐦𝐚" => (routeWord_hmate X)
without_info_trees
local notation "𝐬𝐭𝐚" ξ:max => (routeStart (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (𝐏𝐟 ξ)) (𝐜𝐟 ξ)
  (𝐦𝐤𝐟 ξ) (labelDefault 𝐗 (𝐏𝐟 ξ)))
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
local notation "𝐡𝐬𝐝" => (routeWord_hsd X)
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
local notation "XE" => (datumExpansionAt (R := 𝐂₀.datum 𝐟 𝐜) 𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X)
  (routeTableSide X).table)
without_info_trees
local notation "TT" => (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀)
without_info_trees
local notation "PTX" => (typedDecoProgram (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀)
  (datumExpansionAt (R := 𝐂₀.datum 𝐟 𝐜) 𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) (routeTableSide
    X).table).letterOf 𝐭𝐥 (𝐏𝐟 ξ))
without_info_trees
local notation "DTX" Y => (rwDT 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
  (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) (datumExpansionAt (R
    := 𝐂₀.datum 𝐟 𝐜)
  𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) (routeTableSide X).table) 𝐥𝐨𝐓 𝐮𝐧
  𝐡𝐜𝐔 (routeSlotTwistR X) (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐦𝐤𝐟 ξ) (𝐖𝐬𝐟 ξ) (𝐃₀𝐟 ξ) Y)
without_info_trees
local notation "RDX" Y => (RouteDom (routeReaders X) (textLabelCode (routeTDatum X)) (fun k ρ => (𝐂.datum 𝐟
  𝐜).LiftNatural (routeTD_laws X (routeTyping X))
  (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).dim (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).σ ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X)
    𝐂₀).passage (routeTD_laws X (routeTyping X)))
  (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) ρ k) (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀)
    (datumExpansionAt (R := 𝐂₀.datum 𝐟 𝐜)
    𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) (routeTableSide X).table)
  (eraseDecorated (𝐏𝐟 ξ))) (𝐜𝐟 ξ) Y)
without_info_trees
local notation "ORX" Y => (rwOr 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
  (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) (datumExpansionAt (R
    := 𝐂₀.datum 𝐟 𝐜)
  𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) (routeTableSide X).table)
  𝐡𝐫₀ (routeSlotTwistR X) (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐓𝐦𝐟 ξ) (𝐖𝐨𝐟 ξ) (𝐰𝐩𝐟 ξ) Y)
without_info_trees
local notation "HCX" Y => (rw_hc 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
  (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) (datumExpansionAt (R
    := 𝐂₀.datum 𝐟 𝐜)
  𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) (routeTableSide X).table) 𝐭𝐥 𝐥𝐨𝐓
  𝐮𝐧 𝐡𝐮𝐧𝐥𝐨 𝐡𝐜𝐔 (routeSlotTwistR X) (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐦𝐤𝐟 ξ) (𝐖𝐬𝐟 ξ) (𝐃₀𝐟 ξ) 𝐡𝐥𝐨 𝐡𝐝𝐮 𝐡𝐦𝐚 Y)
without_info_trees
local notation "HRX" Y => (rw_hr 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
  (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) (datumExpansionAt (R
    := 𝐂₀.datum 𝐟 𝐜)
  𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) (routeTableSide X).table) 𝐭𝐥 𝐥𝐨𝐓
  𝐮𝐧 𝐡𝐮𝐧 𝐡𝐮𝐧𝐥𝐨 𝐡𝐜𝐔 (routeSlotTwistR X) (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐦𝐤𝐟 ξ) (𝐖𝐬𝐟 ξ) (𝐃₀𝐟 ξ) 𝐡𝐥𝐨 𝐡𝐝𝐮 Y)
without_info_trees
local notation "𝐈𝐁" ξ:max Y:max => (routeBaseIr X (𝐏𝐟 ξ) (𝐜𝐟 ξ) (routeFamInputMerged X (p ξ) hpos (CR ξ) (S ξ)) Y)
without_info_trees
local notation "HOX" Y => (tdHoutLR (R₀ := 𝐂₀.datum 𝐟 𝐜) (routeTD_laws X (routeTyping X)) (routeLiftedU 𝐂 𝐟 𝐜 (routePerm
  X) 𝐂₀) (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) 𝐮𝐧 𝐡𝐮𝐧
  𝔞 _ _ 𝐡𝐮𝐧𝐥𝐨 (routeActsOnSortsR X) (HCX Y) I 𝐂₀.lo (routeTableSide X).table (eraseDecorated (𝐏𝐟 ξ)) couponOut cl tr
    trLabel hrd couponOutL (textLabelCode (routeTDatum X))
  (datumExpansionAt (R := 𝐂₀.datum 𝐟 𝐜) 𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) (routeTableSide
    X).table).letterOf (𝐏𝐟 ξ) Dᵢ.stripL
  (routeBaseOr X (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐓𝐦𝐟 ξ) (𝐖𝐨𝐟 ξ) leafFlag Y) (𝐈𝐁 ξ Y))
without_info_trees
local notation "ALX" Y => (rwAL 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
  (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) (datumExpansionAt (R
    := 𝐂₀.datum 𝐟 𝐜)
  𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) (routeTableSide X).table) 𝐭𝐥 𝐥𝐨𝐓
  𝐮𝐧 𝐡𝐮𝐧 𝐡𝐮𝐧𝐥𝐨 (routeActsOnSortsR X) 𝐡𝐜𝐔 (routeSlotTwistR X) (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐦𝐤𝐟 ξ) (𝐖𝐬𝐟 ξ) (𝐃₀𝐟 ξ) 𝐡𝐥𝐨 𝐡𝐝𝐮 𝐡𝐦𝐚 Y)
without_info_trees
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
local notation "𝐈𝐫" ξ:max => (routeFamIr X (p ξ) hpos (CR ξ) (S ξ) 𝐡𝐫₀)
without_info_trees
local notation "𝐇𝐨𝐮𝐭" => fun ξ Y => fun t y off ρ σ => (HOX Y) t y off ρ σ
without_info_trees
local notation "𝐨𝐜𝐜" => fun ξ k hk => routeFam_hocc X (p ξ) hpos _ _ k hk
without_info_trees
local notation "𝐭𝐯𝐘" => (routeFam_htvY X (hrd := hrd) (M := M) (tl := 𝐭𝐥) (loT := 𝐥𝐨𝐓) (un := 𝐮𝐧) (hcount := 𝐡𝐜𝐔)
  (hreaders₀ := 𝐡𝐫₀) (Pf := 𝐏𝐟) (cf := 𝐜𝐟) (mkf := 𝐦𝐤𝐟) (Tmf := 𝐓𝐦𝐟) (Wsf := 𝐖𝐬𝐟) (Wof := 𝐖𝐨𝐟) (wpf := 𝐰𝐩𝐟) (D₀f
    := 𝐃₀𝐟) (refOff := 𝐫𝐎𝐟𝐟) (hext := 𝐡𝐞𝐱𝐭) (hdec := 𝐡𝐝𝐞𝐜) (hbase := 𝐡𝐛𝐚𝐬𝐞) (hsd := 𝐡𝐬𝐝) (htyped := 𝐡𝐭𝐲𝐩𝐞𝐝) (hfit :=
      𝐡𝐟𝐢𝐭) (hstart := 𝐡𝐬𝐭𝐚𝐫𝐭) (hEf := hEf) (hlo := 𝐡𝐥𝐨) (hdual := 𝐡𝐝𝐮))
without_info_trees
local notation "𝐫𝐚𝐢𝐥𝐘" => (routeFam_hrailY X (hrd := hrd) (M := M) (tl := 𝐭𝐥) (loT := 𝐥𝐨𝐓) (un := 𝐮𝐧) (hcount :=
  𝐡𝐜𝐔) (hreaders₀ := 𝐡𝐫₀) (Pf := 𝐏𝐟) (cf := 𝐜𝐟) (mkf := 𝐦𝐤𝐟) (Tmf := 𝐓𝐦𝐟) (Wsf := 𝐖𝐬𝐟) (Wof := 𝐖𝐨𝐟) (wpf :=
    𝐰𝐩𝐟) (D₀f := 𝐃₀𝐟) (refOff := 𝐫𝐎𝐟𝐟) (hext := 𝐡𝐞𝐱𝐭) (hdec := 𝐡𝐝𝐞𝐜) (hbase := 𝐡𝐛𝐚𝐬𝐞) (hsd := 𝐡𝐬𝐝) (htyped := 𝐡𝐭𝐲𝐩𝐞𝐝)
      (hfit := 𝐡𝐟𝐢𝐭) (hunm := 𝐡𝐮𝐧𝐦) (hzero := 𝐡𝐳𝐞𝐫𝐨) (hEf := hEf) (hlo := 𝐡𝐥𝐨) (hdual := 𝐡𝐝𝐮))
without_info_trees
local notation "𝐟𝐢𝐭𝐘" => fun ξ => rwOracleFits_strip (C := 𝐂) (f := 𝐟) (conj := 𝐜) (s := routePerm X) (C₀ := 𝐂₀) (A :=
  routeTwist X (routeTyping X)) (act := 𝔞) (readers := routeReaders X) (hreaders := routeTD_readerCount_lifted X
    (routeTyping X) _ _ (routePerm X)) (code := textLabelCode (routeTDatum X)) (X := 𝐗) (tl := 𝐭𝐥) (loT := 𝐥𝐨𝐓) (un :=
      𝐮𝐧) (hcount := 𝐡𝐜𝐔) (hreaders₀ := 𝐡𝐫₀) (hτ := routeSlotTwistR X) (P := 𝐏𝐟 ξ) (c := 𝐜𝐟 ξ) (mk := 𝐦𝐤𝐟 ξ)
        (Tm := 𝐓𝐦𝐟 ξ) (Ws := 𝐖𝐬𝐟 ξ) (Wo := 𝐖𝐨𝐟 ξ) (wp := 𝐰𝐩𝐟 ξ) (D₀ := 𝐃₀𝐟 ξ) (stripL := routeStripL X) (hE := hEf ξ)
          (hfit := 𝐡𝐟𝐢𝐭 ξ) (Dom := fun Y => RDX Y) (hQw := 𝐡𝐐𝐰 ξ)
without_info_trees
local notation "𝔡𝔣" => (routeFamDflt X
    (Pf := 𝐏𝐟) (cf := 𝐜𝐟) (hEf := hEf) (hpos := hcount))
without_info_trees
local notation "𝔥𝔠𝔩" => (routeFam_hclosed X (hrd := hrd) (M := M) (hop := hop)
    (Pf := 𝐏𝐟) (cf := 𝐜𝐟) (hEf := hEf) (laws₀ := laws₀) (hML := hML) (hcol := hcol)
    (hmal := hmal) (hfam := hfam))
without_info_trees
local notation "𝔥𝔡" => (routeFam_hD X (hrd := hrd) (M := M)
    (Pf := 𝐏𝐟) (cf := 𝐜𝐟) (hEf := hEf) (laws₀ := laws₀) (hML := hML) (hcol := hcol)
    (hmal := hmal) (hfam := hfam))
without_info_trees
local notation "𝔥𝔯𝔡" => (routeFam_hRD X (hrd := hrd) (M := M)
    (Pf := 𝐏𝐟) (cf := 𝐜𝐟) (hEf := hEf))
without_info_trees
local notation "𝔥𝔴𝔟" => (routeFam_hwb X (Pf := 𝐏𝐟) (wpf := 𝐰𝐩𝐟) (hwp := (fun _ => rfl)))
without_info_trees
local notation "𝔥𝔴𝔫" => (routeFam_hwn X (Pf := 𝐏𝐟) (wpf := 𝐰𝐩𝐟) (hwp := (fun _ => rfl)))
without_info_trees
local notation "𝔥𝔠₀" => (routeFam_hcover₀ X (M := M)
    (Pf := 𝐏𝐟) (cf := 𝐜𝐟) (hEf := hEf) (wpf := 𝐰𝐩𝐟) (hwp := (fun _ => rfl)) (hML := hML))
without_info_trees
local notation "𝔥𝔠𝔳" => (routeFam_hcover X (M := M) (Pf := 𝐏𝐟) (wpf := 𝐰𝐩𝐟) (hwp := (fun _ => rfl)) (hML :=
  hML))
without_info_trees
local notation "𝔥𝔠𝔭" => (routeFam_hcoup X (M := M) (un := 𝐮𝐧) (hun := 𝐡𝐮𝐧) (hunlo := 𝐡𝐮𝐧𝐥𝐨)
    (Pf := 𝐏𝐟) (cf := 𝐜𝐟) (hEf := hEf)
    (dflt := 𝔡𝔣) (hpos := hcount) (hco := hcoK) (hocc := 𝐨𝐜𝐜))
without_info_trees
local notation "𝐁" => (routeWitnessLeafFacts X p hpos TP ss rd S hrd hrL M couponOutL carries closeL leafFlag I
  couponOut cl tr trLabel Bm Tr NT states Dᵢ coreL e₀f psf hEf hst hd' hcup couponLettersT hcoT hcoL hA1 hact htabU
  forcedT lo tp tin tout capG Q natural keeps htrans hroot hO hQs hcore hsc hnat hunt hleaf)
without_info_trees
local notation "𝕎" => (routeWitnessWalks X p hpos TP ss rd S hrd hrL M hML hcol op hop couponOutL carries closeL
  leafFlag I couponOut cl tr trLabel Bm Tr NT states Dᵢ coreL e₀f psf hEf laws₀ hcount hfam hmal hcoK hst hc htm
  hsplit hlifts Xf hshapes hcapR hTin hanc hfree hd' hcup couponLettersT hcoT hcoL hA1 hact htabU forcedT lo tp tin
  tout capG Q natural keeps htrans hroot hO hQs hcore hsc hnat hunt hleaf)
without_info_trees
local notation "𝔞𝔯" => fun x => textBlockArity 𝐂 (routePerm X) 𝐂₀ (routeTD_laws X (routeTyping X))
  (RecordCodeLegs.ofSlots (𝐂.datum 𝐟 𝐜) (le_refl _) (routeTD_laws X (routeTyping X))) 𝐗 (EvenDatumCore.routeWordsC
    (routeCutsOf X)) 𝐞
  (st x)
without_info_trees
local notation "𝕔" x => (routeCast 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping
  X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _) (textLabelCode
    (𝐂.datum 𝐟 𝐜)) hrd hrL
  M 𝔱𝔰 𝐗 (SelAlg.explicit (routeTDatum X)) Finset.univ [] op hop couponOutL carries (isIslandC closeL) 𝔞𝔯 𝕎 harity x)
without_info_trees
local notation "𝔸" x => (routeAL 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping X))
  𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _) (textLabelCode
    (𝐂.datum 𝐟 𝐜)) hrd hrL
  M 𝔱𝔰 𝐗 (SelAlg.explicit (routeTDatum X)) Finset.univ [] op hop couponOutL carries (isIslandC closeL) 𝔞𝔯 𝕎 harity x)
without_info_trees
local notation "ℍ" x => (routeHoutL 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping
  X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _) (textLabelCode
    (𝐂.datum 𝐟 𝐜)) hrd hrL
  M 𝔱𝔰 𝐗 (SelAlg.explicit (routeTDatum X)) Finset.univ [] op hop couponOutL carries (isIslandC closeL) 𝔞𝔯 𝕎 harity x)
without_info_trees
local notation "𝕆" x => (routeO 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞
  (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _) (textLabelCode (𝐂.datum
    𝐟 𝐜)) hrd hrL
  M 𝔱𝔰 𝐗 (SelAlg.explicit (routeTDatum X)) Finset.univ [] op hop couponOutL carries (isIslandC closeL) 𝔞𝔯 𝕎 harity x)
without_info_trees
local notation "𝔻" x => (RouteD 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞
  (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _) (textLabelCode (𝐂.datum
    𝐟 𝐜)) hrd hrL
  M 𝔱𝔰 𝐗 (SelAlg.explicit (routeTDatum X)) Finset.univ [] op hop couponOutL carries (isIslandC closeL) 𝔞𝔯 𝕎 harity x)
without_info_trees
local notation "ℝ" x => (routeWalkRoot 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X
  (routeTyping X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _)
    (textLabelCode (𝐂.datum 𝐟 𝐜)) hrd
  hrL M 𝔱𝔰 𝐗 (SelAlg.explicit (routeTDatum X)) Finset.univ [] op hop couponOutL carries (isIslandC closeL) 𝔞𝔯 𝕎 harity
      x)
without_info_trees
local notation "𝒱" => (routeLoopCaps 𝐂 𝐂₀ 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) (routeTwist X (routeTyping
  X)) 𝔪 𝔥𝔄₁ 𝔣₀ 𝔣₁).visibleReached (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) M
    𝔥𝔄 𝔥𝔗 (routeWordTotalLines X M hML hcol hrow)
without_info_trees
local notation "𝕥" => fun x a => topCL (textLabelCode (𝐂.datum 𝐟 𝐜)) 𝔞 (𝕎 x).inProgram (𝕎 x).outP (𝕎 x).c
  (List.ofFn ((𝕎 x).cz ((𝕔 x) a))) 1
without_info_trees
local notation "𝔽" => (Lg.append (Ls.append Dg))
without_info_trees
local notation "𝕃𝔸𝔹" => fun x => labelsLab W K ((𝔽).append (rootSegment (le_refl _) hqr topP 𝕥 htop dfl)) x
without_info_trees
local notation "𝔽𝕀𝔹" => fun x => fibreDefs id (labelsRds W K ((𝔽).append (rootSegment (le_refl _) hqr topP 𝕥 htop dfl))
  x)
without_info_trees
local notation "𝔼" => (routeWalkEnvP Tb LB Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C)) dE (routeLiftedU 𝐂 𝐟
  𝐜 (routePerm X) 𝐂₀) act_e
  (InputBits D) envInP 𝐗 letterP letter_run codeE code₀)
without_info_trees
local notation "𝔈" => (WEnvL Tb Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C)) dE)
without_info_trees
local notation "𝔈𝔅" => (wenvLBits Tb LB Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C)) dE)
without_info_trees
local notation "𝕆𝔽" => (EvenProg.envOffProgram Tb LB Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C)) dE)
without_info_trees
local notation "𝔼𝔓" => (pairEnvProgram (InputBits D) 𝔈𝔅 𝔼)
without_info_trees
local notation "𝔈𝔓" => (Input D) × 𝔈
without_info_trees
local notation "𝔈𝔓𝔅" => (prodBitEncoding (InputBits D) 𝔈𝔅)
without_info_trees
local notation "𝕆𝔓" => (pairProgProgram (InputBits D) 𝔈𝔅 𝕆𝔽)
without_info_trees
/-- The tuples of the text at an input. -/
local notation "𝐓𝐔" ξ:max => (RouteTuples 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (le_refl _) 𝐗 (𝕎
  ξ).ws (𝕎 ξ).hE)
without_info_trees
/-- The codes of a tuple of the text at an input. -/
local notation "𝐘𝐋" ξ:max z:max => (rwY 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (le_refl _)
  (textLabelCode (routeTDatum X)) 𝐗 (𝐏𝐟 ξ) (𝐜𝐟 ξ) (hEf ξ) z)
without_info_trees
/-- The values of the decorations at the codes `Y` at an input. -/
local notation "𝐕𝐋" ξ:max Y:max => fun h => (pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul (𝐖𝐬𝐟 ξ)
  (liftLeaf TT (textLabelCode (routeTDatum X)) (EvenProg.outPC TT 𝐗 (eraseDecorated (𝐏𝐟 ξ))) (𝐜𝐟 ξ) Y) h).left
without_info_trees
/-- The twists of the decorations at an input. -/
local notation "𝐊𝐋" ξ:max => (routeKappaL TT 𝐗 (eraseDecorated (𝐏𝐟 ξ)) (𝐜𝐟 ξ) (𝐦𝐤𝐟 ξ) (𝐖𝐬𝐟 ξ) (𝐏𝐟 ξ))
without_info_trees
/-- The relifting algebra at the codes `Y` at an input. -/
local notation "𝐀𝐋" ξ:max Y:max => (rwAL 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
  (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) 𝐗 𝐭𝐥 𝐥𝐨𝐓 𝐮𝐧 𝐡𝐮𝐧
  𝐡𝐮𝐧𝐥𝐨 (routeActsOnSortsR X) 𝐡𝐜𝐔 (routeSlotTwistR X) (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐦𝐤𝐟 ξ) (𝐖𝐬𝐟 ξ) (𝐃₀𝐟 ξ) 𝐡𝐥𝐨 𝐡𝐝𝐮 𝐡𝐦𝐚 Y)
without_info_trees
/-- The typed program at an input. -/
local notation "𝐏𝐓𝐋" ξ:max => (typedDecoProgram TT 𝐗.letterOf 𝐭𝐥 (𝐏𝐟 ξ))
without_info_trees
/-- The environment of the leaves of the legs at an input, at the codes `y` and the base `bb`. -/
local notation "𝐄𝐋" ξ:max y:max bb:max => (EvenProg.envLP TbL LBL GlL TT 𝐗 letterPL letter_runL (textLabelCode
  (routeTDatum X)) 𝔞 code₀L).run ((((𝕎 ξ).c, 𝐏𝐟 ξ), y), bb)
without_info_trees
/-- The walk facts at the environment of the leaves of the legs. -/
local notation "𝐖𝐋𝐊" => (TDLegWalk TbL LBL GlL (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount
  (routeTDatum X)) TT (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) 𝐮𝐧 𝐡𝐮𝐧 𝔞
  leafRP leafOP islandColP islandTokPL carries 𝐗 (textLabelCode (routeTDatum X)) (moveRtProgram TT (routeReaders X)
  (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) 𝐮𝐧 𝐡𝐮𝐧 𝔞))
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
local notation "𝐖𝐒" => (routeWordTabSegment X 𝔞𝔯 stP cutsP NTP KDP SP st mk letterCup PP MKP WP hpos₀ hMK hWP
  (routeFoldR_slots X nP) (routeFoldR_twists X nP) (routeFoldDfl X nP))
without_info_trees
/-- The segment of the legs. -/
local notation "𝐋𝐆" => (legsSeg 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ 𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X)
  _ _ (routePerm X)) (textLabelCode (routeTDatum X)) 𝐗 carries 𝔞𝔯 TbL LBL GlL 𝐮𝐧 𝐡𝐮𝐧 leafRP leafOP islandColP
  islandTokPL (InputBits D) envInPL letterPL letter_runL code₀L CwL ewL By KdL (routeFoldR X nP)
  (routeFoldR_textLabels X nP) (routeFoldR_readers X nP) (routeFoldDfl X nP) eSl codesP toksL)
without_info_trees
/-- The segment of the last letters. -/
local notation "𝐋𝐒" => (lastSeg 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ 𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X)
  _ _ (routePerm X)) (textLabelCode (routeTDatum X)) 𝐗 carries 𝔞𝔯 TbL LBL GlL 𝐮𝐧 𝐡𝐮𝐧 leafRP leafOP islandColP
  islandTokPL (InputBits D) envInPL letterPL letter_runL code₀L CwL ewL (routeFoldR X nP) (routeFoldR_readers X nP)
  (routeFoldDfl X nP) eSl codesP toksLs)
without_info_trees
/-- The directions followed by the terms. -/
local notation "𝐃𝐆" => (routeFIDg X st (routeFoldR X nP) TSg nb tokP isTrP dirP (routeFoldDfl X nP))
without_info_trees
/-- The root of the walk of the island cores of an input on the tuples of codes. -/
local notation "ℝℤ" x => (routeCoreRootFam 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X
  (routeTyping X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _)
  (textLabelCode (routeTDatum X)) hrd hrL M 𝐗 op hop couponOutL carries (isIslandC closeL) 𝐭𝐥 𝐥𝐨𝐓 𝐮𝐧 𝐡𝐮𝐧 𝐡𝐮𝐧𝐥𝐨
  (routeActsOnSortsR X) 𝐡𝐜𝐔 𝐡𝐫₀ (routeSlotTwistR X) 𝐏𝐟 𝐜𝐟 𝐦𝐤𝐟 𝐓𝐦𝐟 𝐖𝐬𝐟 𝐖𝐨𝐟 𝐰𝐩𝐟 𝐃₀𝐟 hEf 𝐡𝐥𝐨 𝐡𝐝𝐮 𝐡𝐦𝐚 𝐇𝐨𝐮𝐭 𝐐𝐰 𝐁 𝔡𝔣 𝐫𝐎𝐟𝐟 𝔥𝔠𝔩
  𝔥𝔡 𝔥𝔯𝔡 𝔥𝔴𝔟 𝔥𝔴𝔫 (routeReaders_pos X M) 𝐭𝐯𝐘 𝐫𝐚𝐢𝐥𝐘 𝐟𝐢𝐭𝐘 𝔥𝔠₀ 𝔥𝔠𝔳 𝔥𝔠𝔭 x)
without_info_trees
/-- The codes of the cast tuples of an input. -/
local notation "𝕫𝕔" x => fun a => (𝕎 x).cz ((𝕔 x) a)
without_info_trees
/-- The start reading of an input at a tuple of codes. -/
local notation "𝐃₀ℤ" => fun z : Fin (psf x).length → Fin (textLabelCount (routeTDatum X)) => 𝐃₀𝐟 x (List.ofFn z)
without_info_trees
/-- The values of the shared group words of an input at the leaves of a tuple of codes. -/
local notation "𝐯ℤ" => fun (z : Fin (psf x).length → Fin (textLabelCount (routeTDatum X))) (h : ℕ) => (pairValue
  (routeSlotTwistR X).act (routeSlotTwistR X).mul (𝐖𝐬𝐟 x) (liftLeaf TT (textLabelCode (routeTDatum X)) (EvenProg.outPC
  TT 𝐗 (eraseDecorated (𝐏𝐟 x))) (𝐜𝐟 x) (List.ofFn z)) h).left
without_info_trees
/-- The twists of the decorations of an input from the typing table of its start marks. -/
local notation "𝛋ℤ" => (routeKappaL TT 𝐗 (eraseDecorated (𝐏𝐟 x)) (𝐜𝐟 x) (𝐦𝐤𝐟 x) (𝐖𝐬𝐟 x) (𝐏𝐟 x))
without_info_trees
/-- The output handles of the walk of an input at a tuple of codes, retyping their outputs. -/
local notation "𝐇ℤ" => fun z : Fin (psf x).length → Fin (textLabelCount (routeTDatum X)) => rwHO 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀
  (routeTwist X (routeTyping X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X))
  (textLabelCode (routeTDatum X)) 𝐗 𝐭𝐥 𝐥𝐨𝐓 𝐮𝐧 𝐡𝐮𝐧 𝐡𝐮𝐧𝐥𝐨 (routeActsOnSortsR X) 𝐡𝐜𝐔 (routeSlotTwistR X) (𝐏𝐟 x) (𝐜𝐟 x) (𝐦𝐤𝐟
  x) (𝐖𝐬𝐟 x) (𝐃₀𝐟 x) 𝐡𝐥𝐨 𝐡𝐝𝐮 𝐡𝐦𝐚 (List.ofFn z) (𝐇𝐨𝐮𝐭 x (List.ofFn z))
open scoped Notation.CdX Notation.TDX Notation.fdX Notation.cjX Notation.sVX Notation.nmsX Notation.VtX_CL_etc
  Notation.LX Notation.RLX Notation.TABX Notation.RTr Notation.R0r Notation.TL
without_info_trees
/-- The keys of the expansions of the shapes. -/
local notation "EXK" => (expOfKeyU (XR) (fun ξ => eraseDecorated (𝐏𝐟 ξ)))
without_info_trees
/-- The coordinates of the keys of the shapes. -/
local notation "COK" => (coordsOfKeyU (XR) (fun ξ => eraseDecorated (𝐏𝐟 ξ)) (fun ξ => Dᵢ.routeWP (routeRail X) (𝐏𝐟 ξ)))
open scoped Notation.XKm_KR
set_option hygiene false in
local notation "ENVR" => (routeEnvInP TbC LBC GlC (textLabelCode (routeTDatum X)) trPC leafPC LKC cupFbPC capFbPC clPC
  trFbPC FbWC KsC KR (TL) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (XR)
  (nameLetterProgram (nmsX)) (routeLetter_val (CdX)) (routeTypedLetter (nmsX) (sVX)) tlPC htlC 𝔞 slot0C loPC railPC
    hrailC
    leafFlagPC
  (InputBits D) exprPC PcPC phiPC sharedPC origTPC origIPC marksPC trLabelC Sh.stripLP c₀C)
set_option hygiene false in
local notation "FACTS" => (routeEnvIn_facts TbC LBC GlC (textLabelCode (routeTDatum X)) trPC leafPC LKC cupFbPC capFbPC
  clPC trFbPC FbWC KsC KR (TL)
  (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (XR) (nameLetterProgram (nmsX)) (routeLetter_val
    (CdX)) (routeTypedLetter (nmsX) (sVX)) tlPC htlC 𝔞 slot0C
    loPC railPC
  hrailC leafFlagPC (InputBits D) exprPC PcPC phiPC sharedPC origTPC origIPC marksPC trLabelC Sh.stripLP c₀C)
set_option hygiene false in
local notation "TZR" => fun z : Fin (psf x).length → Fin (textLabelCount (routeTDatum X)) => entryTurns railPC
  (InputBits D) exprPC PcPC phiPC sharedPC origTPC trLabelC Sh.stripLP
  (x, List.ofFn z)
set_option hygiene false in
local notation "VZR" => fun z : Fin (psf x).length → Fin (textLabelCount (routeTDatum X)) => entryVals (textLabelCode
  (routeTDatum X)) (TL) (XR) 𝔞 railPC (InputBits D) exprPC PcPC phiPC sharedPC origTPC
  (x, List.ofFn z)
open scoped Notation.KTR_MZR_etc Notation.CAP
set_option hygiene false in
local notation "OZR" => fun z => routeOracleExt (CdX) (fdX) (cjX) (RLX) Dᵢ.keptTable (TL) (routeTD_readerCount_lifted X
  (routeTyping X) _ _ (routePerm X)) (eraseDecorated (𝐏𝐟 x))
  (𝐏𝐟 x)
  ((TZR) z) ((VZR) z) Dᵢ.leafL (𝐜𝐟 x)
open scoped Notation.CUP Notation.KmaxR_UW_etc
set_option hygiene false in
local notation "PT" => (typedDecoProgram (TL) (XR).letterOf (routeTypedLetter (nmsX) (sVX)) (𝐏𝐟 x))
set_option hygiene false in
local notation "DZ" => fun z => tdReading (𝐃₀ℤ z) (TDX).lo 𝐮𝐧 𝐡𝐜𝐔 (𝐯ℤ z) (𝐏𝐟 x) 𝔞 𝛋ℤ
set_option hygiene false in
local notation "HCZ" z => (refCons_typed (TL) 𝐮𝐧 (XR).letterOf (routeTypedLetter (nmsX) (sVX)) (𝐏𝐟 x) (DZ z)
  (routeLifted_σ_lo_dual (TDX) (fdX) (cjX) (sVX) (CdX) mateC) (routeTypedLetter_dual (TDX) (fdX) (cjX) (sVX) (CdX)
    mateC)
  (lo_routeTypedLetter (TDX) (fdX) (cjX) (sVX) (CdX)) 𝐡𝐮𝐧𝐥𝐨)
set_option hygiene false in
local notation "ARZ" => fun z => liftSelReliftTD (XR).letterOf (routeTypedLetter (nmsX) (sVX)) (TDX).lo (routeSlotTwistR
  X) (𝐏𝐟 x) (𝐃₀ℤ z)
  𝐮𝐧 𝐡𝐜𝐔
  (𝐯ℤ z) 𝛋ℤ 𝐡𝐮𝐧 𝐡𝐮𝐧𝐥𝐨 (lo_routeTypedLetter (TDX) (fdX) (cjX) (sVX) (CdX)) (routeTypedLetter_dual (TDX) (fdX) (cjX)
    (sVX) (CdX) mateC)
  (routeLifted_σ_lo_dual (TDX) (fdX) (cjX) (sVX) (CdX) mateC) (routeActsOnSortsR X)
open scoped Notation.ILF_IXF
set_option hygiene false in
local notation "EZ" z => (EvenProg.envLP TbC LBC GlC (TL) (XR) (nameLetterProgram (nmsX)) (routeLetter_val (CdX))
  (textLabelCode (routeTDatum X)) 𝔞
    code₀C).run
  ((((𝐜𝐟 x), (𝐏𝐟 x)), List.ofFn z), Cx.bZ z)
set_option hygiene false in
local notation "SHP" => (EvenProg.routeShapeProgram TbC LBC GlC (R0r) HV (textLabelCount (routeTDatum X)) (KmaxR) (Dᵢ.leafKOR
  (RLX)) code₀C Sh.locLP Sh.stripLP Sh.leafLP
  (routeTurnLU TbC LBC GlC (R0r) HV (textLabelCount (routeTDatum X)) KR UW (Dᵢ.leafKeysR (RLX))
      (Dᵢ.locKeysR (RLX)) (COK)) (routeWordLenProgram TbC LBC GlC (R0r) (textLabelCount (routeTDatum X))))
set_option hygiene false in
local notation "WkR" => (routeCoreWalkR (R0r) (textLabelCount (routeTDatum X)) (TL) (R0r).readerCount
  (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) 𝐮𝐧 𝐡𝐮𝐧 𝔞 (XF)
  (routeTypedLetter (nmsX) (sVX)) (TDX).lo (routeSlotTwistR X) (𝐏𝐟 x) 𝐃₀ℤ 𝐡𝐜𝐔 𝐯ℤ 𝛋ℤ 𝐡𝐮𝐧𝐥𝐨 (lo_routeTypedLetter (TDX)
    (fdX) (cjX) (sVX)
    (CdX))
  (routeTypedLetter_dual (TDX) (fdX) (cjX) (sVX) (CdX) mateC) (routeLifted_σ_lo_dual (TDX) (fdX) (cjX) (sVX) (CdX)
    mateC) (routeActsOnSortsR X) (textLabelCode (routeTDatum X)) 𝐇ℤ)
open scoped Notation.RExpr_LOCP
set_option hygiene false in
local notation "LEAFP" => (EvenProg.leafHPKU TbC LBC GlC (R0r) HV (textLabelCount (routeTDatum X)) Sh.hr Sh.Pt
  (textLabelCode (routeTDatum X)) hrL 𝐮𝐧 𝐡𝐮𝐧 Sh.wt Sh.Cons
  Sh.prowL (Dᵢ.leafKeysR (RLX)) (Dᵢ.leafNVR (RLX)) (Dᵢ.leafNWR (RLX)) (KTR) (Dᵢ.leafKOR (RLX)) KR UW (EXK) (COK))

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

attribute [local irreducible] CExpr.PortsMoved TypedMergedL WordNodesFit RouteOwnerShapes RouteStripFits
  CExpr.CoreTablesIn fieldedCheckerboardReplayProgram Program.restrictInput respellState
attribute [local irreducible] routeLetters


open SymPlGH.Record.Direct.CompileProg (PB NB BB tableB lensOf nameLetterProgram)
open SymPlGH.Evaluation.Odd.Record.EvenProg (NoDupRef)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits WRes
  wgRsBits colBits svColBits letterBits permsBits swBits eBits TDBase)

without_info_trees
variable (M : MoritaLines (routeTDatum X) (routeTD_laws X (routeTyping X)))

without_info_trees
variable {hsizeC : ∀ b, 0 < M.size b} {ΛC : Type} [CommGroup ΛC] {valC : ΛC →* (routeLetters X).K.Kˣ}
  (TbC : EvenTables M hsizeC ΛC valC) (LBC : LedgerOps ΛC) (GlC : List ℕ)

variable
  (leafRPC leafOPC : Program (WEnvL TbC GlC (((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X)) ×
      WFrame (LiftSt (Equiv.Perm (ClassVariant D DL DR C)) (((routeTD X (routeTyping X)).datum (rangeSection
      (routeLetters X).K) (starRingEnd (routeLetters X).K.K))).Perms) (List (Tok (((routeTD X (routeTyping X)).datum
      (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) × ((Equiv.Perm (ClassVariant D DL DR C))
      × (Equiv.Perm (ClassVariant D DL DR C))))))
    (WRes (Fin M.blocks → TbC.Entry) (List (Tok (((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K))) × ((Equiv.Perm (ClassVariant D DL DR C)) × (Equiv.Perm (ClassVariant D DL
        DR C))))))
    (prodBitEncoding (wenvLBits TbC LBC GlC (((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X)))
        (wgFrBits (liftStBits (((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd
        (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C))) (aToksBits (((routeTD X (routeTyping X)).datum
        (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C)))))
    (wgRsBits (aToksBits (((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd
        (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C))) TbC LBC))
  (islandColPC : Program (WEnvL TbC GlC (((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X)) ×
      (WFrame (LiftSt (Equiv.Perm (ClassVariant D DL DR C)) (((routeTD X (routeTyping X)).datum (rangeSection
      (routeLetters X).K) (starRingEnd (routeLetters X).K.K))).Perms) (List (Tok (((routeTD X (routeTyping X)).datum
      (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) × ((Equiv.Perm (ClassVariant D DL DR C))
      × (Equiv.Perm (ClassVariant D DL DR C))))) ×
      List (Tok (((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
          X).K.K))) × ((Equiv.Perm (ClassVariant D DL DR C)) × (Equiv.Perm (ClassVariant D DL DR C)))))) (Fin M.blocks
          → TbC.Entry)
    (prodBitEncoding (wenvLBits TbC LBC GlC (((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X)))
        (prodBitEncoding (wgFrBits (liftStBits (((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C))) (aToksBits (((routeTD X
        (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)))
      (Equiv.Perm (ClassVariant D DL DR C))))
      (aToksBits (((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
          X).K.K))) (Equiv.Perm (ClassVariant D DL DR C))))) (colBits TbC LBC))
  (islandTokPC : Program (List CToken) Bool (listBitEncoding ctokenBits) BB)
  {d₀C : ℕ} (code₀C : (((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd
      (routeLetters X).K.K))).Perms ↪ Fin d₀C)
  (mateC : ∀ x : Letter, (routePerm X) (x.1, !x.2) = ((routePerm X) x)⁻¹)
  (sliceLPC : Program (WEnvL TbC GlC (((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X)) × ℕ)
      (List CToken) (prodBitEncoding (wenvLBits TbC LBC GlC (((routeDatumAt X (routeTyping X)).datum (rangeSection
      (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount
      (routeTDatum X))) NB)
    (listBitEncoding ctokenBits))

without_info_trees
variable (trPC : Program (Letter × ℕ) ℕ (prodBitEncoding letterBits NB) NB)
  (leafPC : Program ((((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
      X).K.K))).Perms × SelWord (((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd
      (routeLetters X).K.K)))) (Fin M.blocks → TbC.Entry) (prodBitEncoding permsBits swBits)
    (colBits TbC LBC)) (LKC : ℕ)
  (cupFbPC : Program (Word × (((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd
      (routeLetters X).K.K))).Perms × SelWord (((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K))) × Fin M.blocks) TbC.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (finBitEncoding M.blocks)))) (eBits TbC LBC))
  (capFbPC : Program (Word × (((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd
      (routeLetters X).K.K))).Perms × SelWord (((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K))) × SelWord (((routeTD X (routeTyping X)).datum (rangeSection (routeLetters
      X).K) (starRingEnd (routeLetters X).K.K))) × Fin M.blocks) TbC.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (prodBitEncoding swBits (finBitEncoding M.blocks))))) (eBits TbC LBC))
  (clPC : Program ℕ (Fin (((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd
      (routeLetters X).K.K))).letters) NB (finBitEncoding (((routeTD X (routeTyping X)).datum (rangeSection
      (routeLetters X).K) (starRingEnd (routeLetters X).K.K))).letters))
  (trFbPC : Program (Word × ℕ × (((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd
      (routeLetters X).K.K))).Perms × SelWord (((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K))) × Fin M.blocks) TbC.Entry
    (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding NB (prodBitEncoding permsBits (prodBitEncoding swBits
      (finBitEncoding M.blocks))))) (eBits TbC LBC)) (FbWC KsC : ℕ)
  (tlPC : Program (Letter × (Equiv.Perm (ClassVariant D DL DR C))) Letter (prodBitEncoding PB (liftBits (Equiv.Perm
      (ClassVariant D DL DR C)))) PB)
  (htlC : ∀ x l, tlPC.run (x, l) = routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X) x l)
  (slot0C : (a : Fin (((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd
      (routeLetters X).K.K))).letters) → Fin ((((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters
      X).K) (starRingEnd (routeLetters X).K.K))).readerCount a))
  (loPC : Program Letter (Fin (((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd
      (routeLetters X).K.K))).letters) letterBits (finBitEncoding (((routeDatumAt X (routeTyping X)).datum
      (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))).letters))
  (railPC : Program (ℕ × Bool) Bool (prodBitEncoding NB BB) BB) (hrailC : ∀ a, railPC.run (dualLetter a) = railPC.run a)
  (leafFlagPC : Program ℕ Bool NB BB)
  (exprPC : Program ((Input D) × List (Fin (textLabelCount (routeTDatum X)))) (CExpr (((routeDatumAt X (routeTyping
      X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))).signature) (entryInBits
      (InputBits D) (textLabelCount (routeTDatum X))) compressBits)
  (PcPC : Program ((Input D) × List (Fin (textLabelCount (routeTDatum X)))) DecoProgram (entryInBits (InputBits D)
      (textLabelCount (routeTDatum X))) decoProgramBits)
  (phiPC : Program ((Input D) × List (Fin (textLabelCount (routeTDatum X)))) (List (ℕ × ℕ)) (entryInBits (InputBits D)
      (textLabelCount (routeTDatum X))) tableB)
  (sharedPC : Program ((Input D) × List (Fin (textLabelCount (routeTDatum X)))) (SharedPositions (((routeDatumAt X
      (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)))) (entryInBits
      (InputBits D) (textLabelCount (routeTDatum X))) (sharedPositionsBits (((routeDatumAt X (routeTyping X)).datum
      (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)))))
  (origTPC origIPC : Program ((Input D) × List (Fin (textLabelCount (routeTDatum X)))) (List (ℕ × List (KeyPiece
      (((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
      X).K.K)))))) (entryInBits (InputBits D) (textLabelCount (routeTDatum X))) (kPSB (((routeDatumAt X (routeTyping
      X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)))))
  (marksPC : Program ((Input D) × List (Fin (textLabelCount (routeTDatum X)))) (List ((ℕ × ℕ) × ℕ)) (entryInBits
      (InputBits D) (textLabelCount (routeTDatum X)))
    (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)))
  (trLabelC : ℕ) (c₀C : CExpr (((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd
      (routeLetters X).K.K))).signature)

without_info_trees
variable {TbC LBC GlC leafRPC leafOPC islandColPC islandTokPC code₀C mateC sliceLPC trPC leafPC LKC cupFbPC capFbPC
  clPC trFbPC FbWC KsC tlPC htlC slot0C loPC railPC hrailC leafFlagPC exprPC PcPC phiPC sharedPC origTPC origIPC marksPC
  trLabelC c₀C}







without_info_trees
/-- The local hooks of the island cores of an input at the tuples of codes. -/
def routeRestLHK
    (p : Input D → MacroState)
    (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (TP : Input D → TablePieces LO TS)
    (ss : Input D → List CEnd)
    (rd : Input D → ℕ → ℕ → List (ℕ × ℕ))
    (S : Input D → KeySLP)
    (hrL : ∀ a, routeReaders X a ≤ textLabelCount (routeTDatum X))
    (Bm : Equiv.Perm (ClassVariant D DL DR C) → Matrix (𝐂.datum 𝐟 𝐜).Reg (𝐂.datum 𝐟 𝐜).Reg (routeLetters X).K.K)
    (Tr : ReplayTable (routeLetters X).K.K)
    (NT : NodeTables (𝐂₀.datum 𝐟 𝐜).signature)
    (states : Set MacroState)
    (Dᵢ : RouteIslandC 𝐂₀ 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) Bm M (routeRail X) (routeTableSide
      X).table Tr NT states)
    (psf : (Input D) → List ℕ)
    {r : ℕ}
    (Sh : RouteCoreShared (TDd := 𝐂) (fd := 𝐟) (cj := 𝐜) (sV := routePerm X) (laws := routeTD_laws X (routeTyping X))
      (Cd := 𝐂₀) (railT := routeRail X) (M := M) (RI := Dᵢ) (Tb := TbC) (LB := LBC) (Gl := GlC) (eI := InputBits D)
      (r := r) (d := textLabelCount (routeTDatum X)))
    (x : Input D)
    :=
  fun z => localHKL (textLabelCode (routeTDatum X)) Sh.hr hrL (eraseDecorated (𝐏𝐟 x)) (Dᵢ.routeWP
    (RLX) (𝐏𝐟 x)) (decoAlg PT (DZ z)) Sh.Pt
      (XR) ((OZR) z) Sh.wt Sh.Cons
    Sh.lift Sh.ty Sh.lmatL

without_info_trees
/-- The leaf hooks of the island cores of an input at the tuples of codes. -/
def routeRestPHK
    (p : Input D → MacroState)
    (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (TP : Input D → TablePieces LO TS)
    (ss : Input D → List CEnd)
    (rd : Input D → ℕ → ℕ → List (ℕ × ℕ))
    (S : Input D → KeySLP)
    (hrL : ∀ a, routeReaders X a ≤ textLabelCount (routeTDatum X))
    (Bm : Equiv.Perm (ClassVariant D DL DR C) → Matrix (𝐂.datum 𝐟 𝐜).Reg (𝐂.datum 𝐟 𝐜).Reg (routeLetters X).K.K)
    (Tr : ReplayTable (routeLetters X).K.K)
    (NT : NodeTables (𝐂₀.datum 𝐟 𝐜).signature)
    (states : Set MacroState)
    (Dᵢ : RouteIslandC 𝐂₀ 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) Bm M (routeRail X) (routeTableSide
      X).table Tr NT states)
    (psf : (Input D) → List ℕ)
    {r : ℕ}
    (Sh : RouteCoreShared (TDd := 𝐂) (fd := 𝐟) (cj := 𝐜) (sV := routePerm X) (laws := routeTD_laws X (routeTyping X))
      (Cd := 𝐂₀) (railT := routeRail X) (M := M) (RI := Dᵢ) (Tb := TbC) (LB := LBC) (Gl := GlC) (eI := InputBits D)
      (r := r) (d := textLabelCount (routeTDatum X)))
    (x : Input D)
    :=
  fun z => leafHKL (textLabelCode (routeTDatum X)) Sh.hr hrL (eraseDecorated (𝐏𝐟 x)) (Dᵢ.routeWP
    (RLX) (𝐏𝐟 x)) (decoAlg PT (DZ z)) Sh.Pt
      (XR) ((OZR) z) Sh.wt Sh.Cons
    (ARZ z) Sh.prowL (KTR)

open scoped Notation.LHK_PHK
set_option hygiene false in
local notation "UNL" => fun x : (Σ a : Fin (RTr).letters, Fin ((RTr).readerCount a)) =>
  (⟨𝐮𝐧 x.1, finCongr (𝐡𝐮𝐧 x.1) x.2⟩ : Σ a : Fin (R0r).letters, Fin ((R0r).readerCount a))
set_option hygiene false in
local notation "EvR" => (routeCoreEval (R0r) (textLabelCount (routeTDatum X)) (TL) (R0r).readerCount
  (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) Sh.Pt WkR Dᵢ.closeL Dᵢ.localL Dᵢ.stripL LHK
    Cx.SHZ PHK)
set_option hygiene false in
local notation "E0" => (EvenProg.envLP TbC LBC GlC (TL) (XR) (nameLetterProgram (nmsX)) (routeLetter_val (CdX))
  (textLabelCode (routeTDatum X)) 𝔞
    code₀C).run ((((𝐜𝐟 x), (𝐏𝐟 x)), []), Cx.b₀)
set_option hygiene false in
local notation "INLP" => (EvenProg.routeInFrLP TbC LBC GlC (R0r) HV (textLabelCount (routeTDatum X)) (aToksBits (RTr)
    HV)
  (routeSitesLP TbC LBC GlC (R0r) (textLabelCount (routeTDatum X)) (TL) 𝐮𝐧 𝔞 code₀C Sh.locLP Sh.stripLP Sh.K1)
  (moveRtProgram (TL) (R0r).readerCount (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) 𝐮𝐧 𝐡𝐮𝐧 𝔞)
    (R0r).readerCount UNL (Dᵢ.leafKOR (RLX)) (termToksProgram (RTr) HV))
set_option hygiene false in
local notation "KLX" => (routeCoreLabelsM TbC LBC GlC (R0r) HV (textLabelCount (routeTDatum X)) (TL) (R0r).readerCount
  (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) 𝐮𝐧 𝐡𝐮𝐧 𝔞
    leafRPC leafOPC
  islandColPC islandTokPC carries (InputBits D) (ENVR) (XR) (nameLetterProgram (nmsX)) (routeLetter_val (CdX))
    (textLabelCode (routeTDatum X)) code₀C (moveRtProgram
    (TL)
    (R0r).readerCount (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) 𝐮𝐧 𝐡𝐮𝐧 𝔞) sliceLPC Sh.Pt
      Sh.locLP Sh.stripLP Sh.leafLP Sh.K0 Sh.K1 Sh.Cw Sh.ew
  LOCP LEAFP Sh.stripVPL Sh.hr (KTR) UNL (termToksProgram (RTr) HV) (INLP) (pos_of_shapeCap_le Sh.hcap) (lt_of_shapeCap_le
    Sh.hcap) (KmaxR) (Dᵢ.leafKOR (RLX))
  (routeTurnLU TbC LBC GlC (R0r) HV (textLabelCount (routeTDatum X)) KR UW (Dᵢ.leafKeysR (RLX))
      (Dᵢ.locKeysR (RLX)) (COK)) (routeWordLenProgram TbC LBC GlC (R0r) (textLabelCount (routeTDatum X))) 1 Sh.σ₀
        CoreShape.inLetter Sh.dD)
set_option hygiene false in
local notation "WS" => (withStrips (KLX) Sh.sP Sh.valsS Cx.stripLab Sh.stripQ Cx.stripRead)
set_option hygiene false in
local notation "P0" => (CoreVisit.armCR WkR (EvenProg.rowCoreVisit WkR Ko.vR) (CL) Ko.U, Ko.tq + (CL).tokens.length, β)
set_option hygiene false in
local notation "TOB" => (tokOfBlock carries (isLeafC Dᵢ.leafL) (fun p : CoreVisit.Of WkR × ℕ × ℕ => p.1.row.node)
  (fun p : CoreVisit.Of WkR × ℕ × ℕ => p.2.1) (fun p : CoreVisit.Of WkR × ℕ × ℕ => p.2.2) (CoreVisit.atCL WkR)
  (CoreVisit.atCR WkR EvR Dᵢ.leafL (𝒱).classes carries) (CoreVisit.atTL WkR) (CoreVisit.atTR WkR EvR Dᵢ.leafL
    (𝒱).classes carries)
  (coreWidth M.blocks (coreDirN Sh.Pt) (𝒱).classes) P0)
set_option hygiene false in
local notation "OUT" => fun z => outOL (textLabelCode (routeTDatum X)) 𝔞 (EvenProg.inPC (TL) (XR) (eraseDecorated (𝐏𝐟
  x)))
  (EvenProg.outPC (TL) (XR) (eraseDecorated (𝐏𝐟 x))) (eraseDecorated (𝐏𝐟 x)) (ARZ z) (𝐇ℤ z) Ko.vR.node (Ko.vR.y z)
    Ko.vR.off Ko.vR.ρ
      (Ko.vR.σ z)
set_option hygiene false in
local notation "EvS" => (routeCoreEval (R0r) (textLabelCount (routeTDatum X)) (TL) (R0r).readerCount
  (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) Sh.Pt WkR Dᵢ.closeL Dᵢ.localL
  (routeStripL X) LHK Cx.SHZ PHK)
set_option hygiene false in
local notation "P0S" => (CoreVisit.armCR WkR (EvenProg.rowCoreVisit WkR Ko.vR) (CL) Ko.U, Ko.tq + (CL).tokens.length, β)
set_option hygiene false in
local notation "TOBS" => (tokOfBlock carries (isLeafC Dᵢ.leafL) (fun p : CoreVisit.Of WkR × ℕ × ℕ => p.1.row.node)
  (fun p : CoreVisit.Of WkR × ℕ × ℕ => p.2.1) (fun p : CoreVisit.Of WkR × ℕ × ℕ => p.2.2) (CoreVisit.atCL WkR)
  (CoreVisit.atCR WkR (EvS) Dᵢ.leafL (𝒱).classes carries) (CoreVisit.atTL WkR)
  (CoreVisit.atTR WkR (EvS) Dᵢ.leafL (𝒱).classes carries) (coreWidth M.blocks (coreDirN Sh.Pt) (𝒱).classes) (P0S))
open scoped Notation.TQ_PC
set_option hygiene false in
local notation "SHAPE" => fun t' ρ' => (SHP).run (E0, (t', ρ'))
set_option hygiene false in
local notation "XIH" => (coreHeadShape CoreShape.inLetter (PC) fun t' => (SHP).run (E0, (t', Ko.vR.ρ)))
open scoped Notation.LOCL
set_option hygiene false in
local notation "TNL" => fun s' off _ z => oracleTurns Sh.hr (decoAlg PT (DZ z)) ((OZR) z) s' off
set_option hygiene false in
local notation "TNP" => fun s' off _ z => oracleTurnsK Sh.hr (decoAlg PT (DZ z)) ((OZR) z) (KTR) s' off
set_option hygiene false in
local notation "LHT" => (coreLTL (textLabelCode (routeTDatum X)) hrL (eraseDecorated (𝐏𝐟 x)) (Dᵢ.routeWP (RLX) (𝐏𝐟 x))
  Sh.Pt (XR) Sh.wt Sh.Cons Sh.lift Sh.ty Sh.lmatL
  (coreTwistOf (textLabelCode (routeTDatum X))))
set_option hygiene false in
local notation "PHT" => (corePTL (textLabelCode (routeTDatum X)) hrL (eraseDecorated (𝐏𝐟 x)) (Dᵢ.routeWP (RLX) (𝐏𝐟 x))
  Sh.Pt (XR) Sh.wt Sh.Cons Sh.prowL
  (coreTwistOf (textLabelCode (routeTDatum X))))
set_option hygiene false in
local notation "POSD" => fun blk col => dirDescPos ((WS).dirP.run x) (PC) ((TOBS) blk) col
set_option hygiene false in
local notation "WkT" => (CoreWalk.comap (WkR) (𝕫𝕔 x))
set_option hygiene false in
local notation "EvT" => (EvS).comap (WkR) (𝕫𝕔 x)
set_option hygiene false in
local notation "KLT" => (KLX).comap 𝔞𝔯 codesP
set_option hygiene false in
local notation "WST" => (withStrips (KLT) Sh.sP Sh.valsS (fun x' p a => (comapQueryProgram codesP Sh.stripQ).run ((x', p),
  List.ofFn a))
  (comapQueryProgram codesP Sh.stripQ) (fun _ _ _ => rfl))

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 200000 in
open Classical in
without_info_trees
/-- **The data of the block of a visited island core of the walk of the support witness at an input**
(Lemmas 14.36 and 14.37, at an island coefficient): `routeCoreLeafDataT` at the facts `Cx` of the
input, the facts `K` of the core with its
closure `.table l s t`, the shared data `Sh` with the in-letter program and shape of the readings, on the tuples of the
record read through the codes of the cast tuples (`𝕫𝕔`), on the domain `𝔻`, at the labels `Kd` of the input. -/
def routeCoreDtW (st p : Input D → MacroState)
    (hpos : inst% ∀ a, 0 < (routeRd X).readerCount a)
    (TP : inst% Input D → TablePieces LO TS)
    (ss : inst% Input D → List CEnd)
    (rd : inst% Input D → ℕ → ℕ → List (ℕ × ℕ))
    (S : inst% Input D → KeySLP)
    (hq₀ : inst% 0 < (routeTDatum X).slotWidth)
    (hrd : inst% ∀ a, (routeTDatum X).readerCount a ≤ textLabelCount (routeTDatum X))
    (hrL : inst% ∀ a, routeReaders X a ≤ textLabelCount (routeTDatum X))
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
      𝐂₀.lo) ρ) → TransportNodeT (R := 𝐂.datum 𝐟 𝐜) 𝐥𝐨𝐓 hd' PTX lo cl tr tp tin tout capG Q i (!fb)
        ⟨_, _, LiftedLetters.typedImage I ρ e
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
    {r : ℕ} {Kd : DescLabels (InputBits D) (routeTDatum X).slotWidth r 𝔞𝔯 (stripDescBits (finTypeBits (CoreShape
      (Dᵢ.leafNVR (routeRail X) + Dᵢ.turnKR (routeRail X) * Dᵢ.leafNWR (routeRail X) +
        Dᵢ.turnKR (routeRail X) + 1) (Dᵢ.leafKOR (routeRail X))))) (dirDescBits M.blocks)}
    (Sh : inst% RouteCoreShared (TDd := 𝐂) (fd := 𝐟) (cj := 𝐜) (sV := routePerm X) (laws := routeTD_laws X
      (routeTyping X))
      (Cd := 𝐂₀) (railT := routeRail X) (M := M) (RI := Dᵢ) (Tb := TbC) (LB := LBC) (Gl := GlC) (eI := InputBits D)
      (r := r))
    {x : Input D} (Cx : RouteCoreAtXCtx (TDd := 𝐂) (fd := 𝐟) (cj := 𝐜) (sV := routePerm X) (laws := routeTD_laws X
        (routeTyping X)) (Cd := 𝐂₀) (railT := routeRail X) (table := (routeTableSide X).table) (A := routeTwist X
        (routeTyping X)) (act := 𝔞) (hreaders := routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (hq
        := le_refl _) (code := textLabelCode (routeTDatum X)) (hrd := hrd) (hrL := hrL) (M := M) (op := op) (hop :=
        hop) (couponOutL := couponOutL) (carries := carries) (island := isIslandC closeL) (un := 𝐮𝐧) (hun := 𝐡𝐮𝐧)
        (hunlo := 𝐡𝐮𝐧𝐥𝐨) (hS := routeActsOnSortsR X) (hcount := 𝐡𝐜𝐔) (hreaders₀ := 𝐡𝐫₀) (hτ := routeSlotTwistR X) (Pf
        := 𝐏𝐟) (cf := 𝐜𝐟) (mkf := 𝐦𝐤𝐟) (Tmf := 𝐓𝐦𝐟) (Wsf := 𝐖𝐬𝐟) (Wof := 𝐖𝐨𝐟) (wpf := 𝐰𝐩𝐟) (D₀f := 𝐃₀𝐟) (hEf := hEf)
        (hlo := 𝐡𝐥𝐨) (hdual := 𝐡𝐝𝐮) (hmate := 𝐡𝐦𝐚) (Hout := 𝐇𝐨𝐮𝐭) (Qw := 𝐐𝐰) (B := 𝐁) (dflt := 𝔡𝔣) (refOff := 𝐫𝐎𝐟𝐟)
        (hclosed := 𝔥𝔠𝔩) (hD := 𝔥𝔡) (hRD := 𝔥𝔯𝔡) (hwb := 𝔥𝔴𝔟) (hwn := 𝔥𝔴𝔫) (hpos := routeReaders_pos X M) (htvY :=
        𝐭𝐯𝐘) (hrailY := 𝐫𝐚𝐢𝐥𝐘) (hfitY := 𝐟𝐢𝐭𝐘) (hcover₀ := 𝔥𝔠₀) (hcover := 𝔥𝔠𝔳) (hcoup := 𝔥𝔠𝔭) (harity := harity) (RI
        := Dᵢ) (Tb := TbC) (LB := LBC) (Gl := GlC) (eI := InputBits D) (leafRP := leafRPC) (leafOP := leafOPC)
        (islandColP := islandColPC) (islandTokProgram := islandTokPC) (code₀ := code₀C) (mate := mateC) (sliceLP :=
        sliceLPC) (trProgram := trPC) (leafP := leafPC) (LK := LKC) (cupFbP := cupFbPC) (capFbP := capFbPC) (clP := clPC)
        (trFbP := trFbPC) (FbW := FbWC) (Ks := KsC) (tlP := tlPC) (htl := htlC) (slot0 := slot0C) (loProgram := loPC) (railP
        := railPC) (hrail := hrailC) (leafFlagP := leafFlagPC) (exprP := exprPC) (PcP := PcPC) (phiP := phiPC)
        (sharedP := sharedPC) (origTP := origTPC) (origIP := origIPC) (marksProgram := marksPC) (trLabel := trLabelC) (c₀ :=
        c₀C) (x := x) (Pt := Sh.Pt) (locLP := Sh.locLP) (stripLP := Sh.stripLP) (leafLP := Sh.leafLP) (K0 := Sh.K0) (K1
        := Sh.K1) (Cw := Sh.Cw) (ew := Sh.ew) (stripVPL := Sh.stripVPL) (hr := Sh.hr) (wt := Sh.wt) (Cons := Sh.Cons)
        (lift := Sh.lift) (ty := Sh.ty) (lmatL := Sh.lmatL) (prowL := Sh.prowL) (inLP := Sh.inLP) (hcap := Sh.hcap) (σ₀
        := Sh.σ₀) (ξIn := Sh.ξIn) (dD := Sh.dD) (sP := Sh.sP) (valsS := Sh.valsS) (stripQ := Sh.stripQ) (hlocL :=
        Sh.hlocL) (hstripL := Sh.hstripL) (hleafL := Sh.hleafL) (ok := Sh.ok) (Kd := Kd))
    (Ko : inst% RouteCoreAtXCore (TDd := 𝐂) (fd := 𝐟) (cj := 𝐜) (sV := routePerm X) (laws := routeTD_laws X
      (routeTyping X))
      (Cd := 𝐂₀) (railT := routeRail X) (table := (routeTableSide X).table) (A := routeTwist X (routeTyping X)) (act :=
      𝔞) (hreaders := routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (hq := le_refl _) (code :=
      textLabelCode (routeTDatum X)) (hrd := hrd) (hrL := hrL) (M := M) (op := op) (hop := hop) (couponOutL :=
      couponOutL) (carries := carries) (island := isIslandC closeL) (un := 𝐮𝐧) (hun := 𝐡𝐮𝐧) (hunlo := 𝐡𝐮𝐧𝐥𝐨) (hS :=
      routeActsOnSortsR X) (hcount := 𝐡𝐜𝐔) (hreaders₀ := 𝐡𝐫₀) (hτ := routeSlotTwistR X) (Pf := 𝐏𝐟) (cf := 𝐜𝐟) (mkf :=
      𝐦𝐤𝐟) (Tmf := 𝐓𝐦𝐟) (Wsf := 𝐖𝐬𝐟) (Wof := 𝐖𝐨𝐟) (wpf := 𝐰𝐩𝐟) (D₀f := 𝐃₀𝐟) (hEf := hEf) (hlo := 𝐡𝐥𝐨) (hdual := 𝐡𝐝𝐮)
      (hmate := 𝐡𝐦𝐚) (Hout := 𝐇𝐨𝐮𝐭) (Qw := 𝐐𝐰) (B := 𝐁) (dflt := 𝔡𝔣) (refOff := 𝐫𝐎𝐟𝐟) (hclosed := 𝔥𝔠𝔩) (hD := 𝔥𝔡) (hRD
      := 𝔥𝔯𝔡) (hwb := 𝔥𝔴𝔟) (hwn := 𝔥𝔴𝔫) (hpos := routeReaders_pos X M) (htvY := 𝐭𝐯𝐘) (hrailY := 𝐫𝐚𝐢𝐥𝐘) (hfitY := 𝐟𝐢𝐭𝐘)
      (hcover₀ := 𝔥𝔠₀) (hcover := 𝔥𝔠𝔳) (hcoup := 𝔥𝔠𝔭) (harity := harity) (RI := Dᵢ) (Tb := TbC) (LB := LBC) (Gl := GlC)
      (eI := InputBits D) (leafRP := leafRPC) (leafOP := leafOPC) (islandColP := islandColPC) (islandTokProgram :=
      islandTokPC) (code₀ := code₀C) (mate := mateC) (sliceLP := sliceLPC) (trProgram := trPC) (leafP := leafPC) (LK := LKC)
      (cupFbP := cupFbPC) (capFbP := capFbPC) (clP := clPC) (trFbP := trFbPC) (FbW := FbWC) (Ks := KsC) (tlP := tlPC)
      (htl := htlC) (slot0 := slot0C) (loProgram := loPC) (railP := railPC) (hrail := hrailC) (leafFlagP := leafFlagPC) (exprP
      := exprPC) (PcP := PcPC) (phiP := phiPC) (sharedP := sharedPC) (origTP := origTPC) (origIP := origIPC) (marksProgram :=
      marksPC) (trLabel := trLabelC) (c₀ := c₀C) (x := x) (Pt := Sh.Pt) (locLP := Sh.locLP) (stripLP := Sh.stripLP)
      (leafLP := Sh.leafLP) (K0 := Sh.K0) (K1 := Sh.K1) (Cw := Sh.Cw) (ew := Sh.ew) (stripVPL := Sh.stripVPL) (hr :=
      Sh.hr) (wt := Sh.wt) (Cons := Sh.Cons) (lift := Sh.lift) (ty := Sh.ty) (lmatL := Sh.lmatL) (prowL := Sh.prowL)
      (inLP := Sh.inLP) (r := r) (hcap := Sh.hcap) (σ₀ := Sh.σ₀) (ξIn := Sh.ξIn) (dD := Sh.dD) (sP := Sh.sP) (valsS :=
      Sh.valsS) (stripLab := Cx.stripLab) (stripQ := Sh.stripQ) (stripRead := Cx.stripRead) (b₀ :=
        Cx.b₀) (henv₀ :=
      Cx.henv₀) (D := Cx.D) (bZ := Cx.bZ) (hisl := Cx.hisl) (frames := Cx.frames) (SHZ := Cx.SHZ) (hties := Cx.hties)
      (hact := Cx.hact) (hc := Cx.hc) (hlocL := Sh.hlocL) (hstripL := Sh.hstripL) (hleafL := Sh.hleafL) (hsv := Cx.hsv)
      (hKn := Cx.hKn) (ok := Sh.ok) (hlen₀ := Cx.hlen₀) (hleafF := Cx.hleafF) (hpure := Cx.hpure) (hcN := Cx.hcN) (htabT
      := Cx.htabT) (hletM := Cx.hletM) (hsplit := Cx.hsplit) (honeM := Cx.honeM) (kindAt := Cx.kindAt) (Kd := Kd) (hKr
      := Cx.hKr) (hKv := Cx.hKv) (hKdir := Cx.hKdir) (hlab := Cx.hlab) (hlabD := Cx.hlabD) (hOr := Cx.hOr) (hDz :=
      Cx.hDz))
    (hInLP : inst% Sh.inLP = (INLP)) (hξ : Sh.ξIn = CoreShape.inLetter)
    (l : inst% ℕ) (s t : ℕ × Bool) (hclT : Ko.cl = CExpr.table l s t) (β : ℕ)
    (valsZ : inst% (Fin (psf x).length → Fin (textLabelCount (routeTDatum X))) → List (RTr).Perms)
    (KsZ : inst% (Fin (psf x).length → Fin (textLabelCount (routeTDatum X))) → ℕ)
    (hB : inst% ∀ z, Cx.D z → EvenProg.BaseOK TbC GlC PT (DZ z) (lensOf PT) (valsZ z) (KsZ z) (Cx.bZ z))
    (hturns : inst% ∀ z, Cx.D z → ∀ off, EvenProg.otAt (Cx.bZ z).2.2.1 off = DecoSel.tokens ((OZR) z off))
    (hOZ : inst% ∀ z off, NoDupRef ((OZR) z off))
    (hstL : inst% Dᵢ.stripL = routeStripL X)
    (codesP : inst% Program ((Input D) × List (Fin (routeTDatum X).slotWidth)) (List (Fin (textLabelCount
      (routeTDatum X))))
      (prodBitEncoding (InputBits D) (listBitEncoding (finBitEncoding (routeTDatum X).slotWidth)))
      (listBitEncoding (finBitEncoding (textLabelCount (routeTDatum X)))))
    (hcodes : inst% ∀ a, (𝔻 x) a → codesP.run (x, List.ofFn a) = List.ofFn ((𝕫𝕔 x) a))
    (W F : inst% LabelSegment (InputBits D) (routeTDatum X).slotWidth r 𝔞𝔯)
    (pre : inst% FoldDefs r)
    (blk : inst% FoldDefs r)
    (hpre : inst% fibreDefs id (labelsRds W Kd.segment F x) <+: pre)
    (Lb : inst% ℕ)
    (hLb : inst% (fibreDefs id (labelsRds W Kd.segment F x)).length ≤ Lb)
    (Tab : inst% EvenTables M hsizeC ΛC valC)
    (Rd : inst% ReadTables Sh.Pt Tab)
    (hroot₀ : inst% ∃ E ps, CExpr.expandVars (routeEx X) (WkR).ws (ℝℤ x).node = some (E, ps))
    (houtP : inst% ∀ (c : CExpr (routeRd X).signature) {E : Σ u v, OExpr (routeRd X).signature u v} {ps : List ℕ},
      CExpr.expandVars (routeEx X) (WkR).ws c = some (E, ps) → (WkR).outP c = wordPerm (routeTL X).σ E.2.1)
    (hinP : inst% ∀ (c : CExpr (routeRd X).signature) {E : Σ u v, OExpr (routeRd X).signature u v} {ps : List ℕ},
      CExpr.expandVars (routeEx X) (WkR).ws c = some (E, ps) → (WkR).inProgram c = wordPerm (routeTL X).σ E.1)
    (hcR : inst% ∀ v, RowVisits (WkR).code (WkR).act (WkR).inProgram (WkR).outP (WkR).ws (WkR).AL (WkR).HoutL carries (fun
      _ =>
      false) (ℝℤ x) v → ∀ f g, v.node =
      .comp f g → ∀ z, Cx.D z → v.CompRelift (R0r).readerCount (WkR).code (WkR).act (WkR).inProgram (WkR).outP (WkR).ws
        (WkR).AL (WkR).HoutL f g z)
    (hTv : inst% ∀ v, RowVisits (WkR).code (WkR).act (WkR).inProgram (WkR).outP (WkR).ws (WkR).AL (WkR).HoutL carries (fun
      _ =>
      false) (ℝℤ x) v → ∀ f g, v.node =
      .tensor f g → ∀ z, Cx.D z → v.TensorMoves (R0r).readerCount (WkR).code (WkR).act (WkR).inProgram (WkR).outP (WkR).ws
        (WkR).AL f g z)
    (hletv : inst% ∀ v, RowVisits (WkR).code (WkR).act (WkR).inProgram (WkR).outP (WkR).ws (WkR).AL (WkR).HoutL carries
      (fun _ =>
      false) (ℝℤ x) v → ∀ z, Cx.D z → ∀
      {E : Σ u v, OExpr (routeRd X).signature u v} {ps : List ℕ}, CExpr.expandVars (routeEx X) (WkR).ws v.node = some
        (E,
      ps) → TSel.letters (v.outSel (R0r).readerCount (WkR).code (WkR).act (WkR).inProgram (WkR).outP (WkR).ws (WkR).AL
        (WkR).HoutL z) = E.2.1)
    (hZ : inst% ∀ Z ∈ Dᵢ.Zs, ∀ y ∈ Z, y.1 ∈ (routeTable X (routeTyping X)).oldLetters)
    (hL : inst% Lb ≤ β)
    (idIdx : inst% CExpr (routeRd X).signature → ℕ → (Equiv.Perm (ClassVariant D DL DR C)) → (Equiv.Perm (ClassVariant D
      DL DR C)) → Fin M.blocks → Fin (𝒱).classes → ℕ)
    (wtIdx : inst% CExpr (routeRd X).signature → ℕ → (Equiv.Perm (ClassVariant D DL DR C)) → (Equiv.Perm (ClassVariant D
      DL DR C)) → Fin M.blocks → Fin (𝒱).classes → ℕ)
    (repB : inst% Fin (𝒱).classes → Fin M.blocks)
    (cls : inst% (Equiv.Perm (ClassVariant D DL DR C)) → Fin M.blocks → Option (Fin (𝒱).classes))
    (colMap : inst% CoreVisit.Of (WkT) → (Fin (𝔞𝔯 x) → Fin (routeTDatum X).slotWidth) → Fin M.blocks → Option (Fin
      M.blocks))
    (dg : inst% CoreVisit.Of (WkT) → (Fin (𝔞𝔯 x) → Fin (routeTDatum X).slotWidth) → Prop)
    (Hn : inst% CoreNative (WkT) (EvT) (fun l c => (routeTL X).Reached M l c) (𝔻 x) (LOCL) (routeStripL X) Dᵢ.leafL
      carries
      op cls colMap dg (CoreVisit.armCR (WkT) (CoreVisit.ofRow (WkT) (Ko.vR.comap (𝕫𝕔 x))) (.table l s t) Ko.U))
    (HW : inst% CoreSegWordTables (WkT) (EvT) (fun l c => (routeTL X).Reached M l c) (𝔻 x) (LOCL) (routeStripL X)
      Dᵢ.leafL
      (𝒱).classes carries (coreOutCls (routeTL X) (R0r).readerCount (routeTD_readerCount_lifted X (routeTyping X) _ _
        (routePerm X)) 𝒱 (WkT) (𝔻 x) (LOCL) (routeStripL X)
      Dᵢ.leafL) (FoldRel (𝔻 x) (fun _ _ => False) (labelsLab W Kd.segment F x) pre) Lb idIdx wtIdx repB cls colMap
      dg (CoreVisit.armCR (WkT) (CoreVisit.ofRow (WkT) (Ko.vR.comap (𝕫𝕔 x))) (.table l s t) Ko.U, (TQ), β))
    (hreach : inst% ∀ w tv st' f g, CoreReachedAt (WkT) (EvT) Dᵢ.leafL (𝒱).classes carries (CoreVisit.armCR (WkT)
      (CoreVisit.ofRow (WkT) (Ko.vR.comap (𝕫𝕔 x))) (.table l s t) Ko.U, (TQ), β) (w, tv, st') → w.row.node = .tensor f g
      → coreKind (LOCL) (routeStripL X) Dᵢ.leafL (.tensor f g) = .tensor
        → ∀ col z
      g₂ r', (fun l c => (routeTL X).Reached M l c) w.row.ρ col → (𝔻 x) z → CoreVisit.entryOf (WkT) (EvT)
      (CoreVisit.armTR (WkT) w f g) z col = some (some (g₂, r')) → (fun l c => (routeTL X).Reached M l c) (permLift
      ((WkT).outP g) w.row.ρ) ((EvT).P.outLeft r'))
    (hrefs : inst% ∀ i (h : i < pre.length), ∀ pc ∈ pre[i].1, pc.1 = [] ∧ ∀ j ∈ pc.2, j < i)
    (hfib : inst% ∀ i (h : i < pre.length), ∀ ref ∈ pre[i].2, ref.1 < i)
    (hplace : inst% (pre.drop β).take (walkRels carries (isLeafC Dᵢ.leafL) (CoreVisit.armCL (WkT)) (CoreVisit.armCR
      (WkT))
      (CoreVisit.armTL (WkT)) (CoreVisit.armTR (WkT)) M.blocks (coreDirN (EvT).P) (𝒱).classes (CoreVisit.NzF (WkT) (EvT)
      (fun l c => (routeTL X).Reached M l c) (𝔻 x) (LOCL) (routeStripL X) Dᵢ.leafL) (CoreVisit.DrF (WkT) (EvT) (fun l c
      => (routeTL X).Reached M l c) (𝔻 x) (LOCL) (routeStripL X) Dᵢ.leafL) (CoreVisit.OcF (WkT) (LOCL) (routeStripL X)
      Dᵢ.leafL (coreOutCls (routeTL X) (R0r).readerCount (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm
        X)) 𝒱 (WkT) (𝔻 x) (LOCL) (routeStripL X) Dᵢ.leafL)) Ko.U
      (CoreVisit.armCR (WkT) (CoreVisit.ofRow (WkT) (Ko.vR.comap (𝕫𝕔 x))) (.table l s t) Ko.U)).length = siteDefs
        (coreWidth
      M.blocks (coreDirN (EvT).P) (𝒱).classes) (WkT).inProgram (WkT).outP carries (isLeafC Dᵢ.leafL) (coreBlkC (LOCL)
      (routeStripL X) Dᵢ.leafL M.blocks (coreDirN (EvT).P) (𝒱).classes (coreLocSup (R0r).readerCount (textLabelCount
        (routeTDatum X)) (WkT) (EvT)
      ((secondFibreBaseProgram W).run x) (Kd.segment.rdsProgram.run x) (descPos (Kd.readP.run x) (PC)) (XIH) (TOBS) (LHT))
      (coreLocDir (R0r).readerCount (textLabelCount (routeTDatum X)) (WkT) (EvT) ((secondFibreBaseProgram W).run x)
        (Kd.segment.rdsProgram.run x) (descPos
      (Kd.readP.run x) (PC)) (XIH) (TOBS) (LHT)) wtIdx repB (coreSLab (routeRd X).signature (Equiv.Perm (ClassVariant
      D DL DR C)) (W.lenP.run x) (Kd.readP.run x).length (POSD)) (coreDCode (WkT) (EvT) (lt_of_shapeCap_le Sh.hcap)))
        (coreBlkT (r₀ := r)
      (LOCL) (routeStripL X) Dᵢ.leafL M.blocks (coreDirN (EvT).P) (𝒱).classes (fun c' _ ρ _ => tensPairsOf (EvT).P
      ((WkT).act (coreTensTwist (R0r).readerCount (textLabelCount (routeTDatum X)) (WkT) c' ρ))) (fun c' _ ρ _ =>
        tensDirOf (EvT).P ((WkT).act
      (coreTensTwist (R0r).readerCount (textLabelCount (routeTDatum X)) (WkT) c' ρ))) (coreDirOutLeft (EvT).P) (fun K =>
        ((𝒱).rep K).2)) (coreBlkL (r₀
      := r) (LOCL) (routeStripL X) Dᵢ.leafL M.blocks (coreDirN (EvT).P) (𝒱).classes (coreLSup (R0r).readerCount
        (textLabelCount (routeTDatum X)) (WkT)
      (EvT) ((secondFibreBaseProgram W).run x) (Kd.segment.rdsProgram.run x) (descPos (Kd.readP.run x) (PC)) (XIH) (fun l c =>
      (routeTL X).Reached M l c) (PHT)) (coreLDir (R0r).readerCount (textLabelCount (routeTDatum X)) (WkT) (EvT)
        ((secondFibreBaseProgram W).run x)
      (Kd.segment.rdsProgram.run x) (descPos (Kd.readP.run x) (PC)) (XIH) (fun l c => (routeTL X).Reached M l c) (PHT))
      (coreLOut (R0r).readerCount (textLabelCount (routeTDatum X)) ((secondFibreBaseProgram W).run x) (Kd.segment.rdsProgram.run x)
        (descPos (Kd.readP.run x)
      (PC)) (XIH) (fun l c => (routeTL X).Reached M l c) (coreOutT (routeTL X) (R0r).readerCount
        (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) 𝒱 (WkT)))
      idIdx) Ko.U (TQ) ((CoreVisit.ofRow (WkT) (Ko.vR.comap (𝕫𝕔 x))).row.off + nWord (CExpr.table (S := (routeRd
        X).signature) l s
      t)) (CoreVisit.ofRow (WkT) (Ko.vR.comap (𝕫𝕔 x))).row.ρ 1 β)
    (hlen : inst% β + (walkRels carries (isLeafC Dᵢ.leafL) (CoreVisit.armCL (WkT)) (CoreVisit.armCR (WkT))
      (CoreVisit.armTL
      (WkT)) (CoreVisit.armTR (WkT)) M.blocks (coreDirN (EvT).P) (𝒱).classes (CoreVisit.NzF (WkT) (EvT) (fun l c =>
      (routeTL X).Reached M l c) (𝔻 x) (LOCL) (routeStripL X) Dᵢ.leafL) (CoreVisit.DrF (WkT) (EvT) (fun l c => (routeTL
      X).Reached M l c) (𝔻 x) (LOCL) (routeStripL X) Dᵢ.leafL) (CoreVisit.OcF (WkT) (LOCL) (routeStripL X) Dᵢ.leafL
      (coreOutCls (routeTL X) (R0r).readerCount (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) 𝒱 (WkT)
        (𝔻 x) (LOCL) (routeStripL X) Dᵢ.leafL)) Ko.U
      (CoreVisit.armCR (WkT) (CoreVisit.ofRow (WkT) (Ko.vR.comap (𝕫𝕔 x))) (.table l s t) Ko.U)).length ≤ pre.length)
    (hblk : inst% blk = (coreLeafBlock (r₀ := r) M.blocks (coreDirN (EvT).P) (𝒱).classes (coreTriples (EvT).P Rd
      (shapeValues
      (R0r).readerCount (textLabelCount (routeTDatum X)) ((XIH) ((TQ) - 1))) (coreReadIdx (R0r).readerCount
        (textLabelCount (routeTDatum X)) ((secondFibreBaseProgram W).run x)
      (Kd.segment.rdsProgram.run x) (descPos (Kd.readP.run x) (PC)) (XIH) ((TQ) - 1)) (fun a => (LHT) (.table l s t)
      (CoreVisit.ofRow (WkT) (Ko.vR.comap (𝕫𝕔 x))).row.off (CoreVisit.ofRow (WkT) (Ko.vR.comap (𝕫𝕔 x))).row.ρ 1 (a.1,
        ((WkT).code 1 :
      ℕ), [])) (readerSlotList (R0r).readerCount) (fun s' => coreReadIdx (R0r).readerCount (textLabelCount (routeTDatum
        X)) ((secondFibreBaseProgram W).run
      x) (Kd.segment.rdsProgram.run x) (descPos (Kd.readP.run x) (PC)) (XIH) (PC) (coreInValue s')) (fun x' => typedSlot
      (routeTL X) (R0r).readerCount (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (leftLift (routeTL
        X).σ [x'.1] (CoreVisit.ofRow (WkT) (Ko.vR.comap (𝕫𝕔 x))).row.ρ)
      x')) (β + (walkRels carries (isLeafC Dᵢ.leafL) (CoreVisit.armCL (WkT)) (CoreVisit.armCR (WkT)) (CoreVisit.armTL
      (WkT)) (CoreVisit.armTR (WkT)) M.blocks (coreDirN (EvT).P) (𝒱).classes (CoreVisit.NzF (WkT) (EvT) (fun l c =>
      (routeTL X).Reached M l c) (𝔻 x) (LOCL) (routeStripL X) Dᵢ.leafL) (CoreVisit.DrF (WkT) (EvT) (fun l c => (routeTL
      X).Reached M l c) (𝔻 x) (LOCL) (routeStripL X) Dᵢ.leafL) (CoreVisit.OcF (WkT) (LOCL) (routeStripL X) Dᵢ.leafL
      (coreOutCls (routeTL X) (R0r).readerCount (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) 𝒱 (WkT)
        (𝔻 x) (LOCL) (routeStripL X) Dᵢ.leafL)) Ko.U
      (CoreVisit.armCR (WkT) (CoreVisit.ofRow (WkT) (Ko.vR.comap (𝕫𝕔 x))) (.table l s t) Ko.U)).length - coreWidth
        M.blocks
      (coreDirN (EvT).P) (𝒱).classes)))
    (s₀ : inst% Σ a : Fin (routeRd X).letters, Fin ((R0r).readerCount a))
    (ovR : inst% Fin M.blocks → Fin (𝒱).classes → (Fin (𝔞𝔯 x) → Fin (routeTDatum X).slotWidth) → Prop)
    (hov : inst% ∀ col K a, ovR col K a ↔ (Ko.vR.comap (𝕫𝕔 x)).outCls (TL) (R0r).readerCount
      (routeTD_readerCount_lifted X
      (routeTyping X) _ _ (routePerm X)) (WkT).code (WkT).act
      (WkT).inProgram (WkT).outP (WkT).ws (WkT).AL (WkT).HoutL 𝒱 (𝔻 x) col K a)
    (CLr : inst% RecordCodeLegs (𝐂.datum 𝐟 𝐜) (routeTD_laws X (routeTyping X)) (routeTDatum X).slotWidth)
    (hlabS : inst% (Ko.vR.comap (𝕫𝕔 x)).Labelled (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X
      (routeTyping X)) 𝔞 CLr (textLabelCode (𝐂.datum 𝐟 𝐜)) hrd hrL op 𝐗 (𝕎 x).ws (𝕎 x).wp (SelAlg.explicit (routeTDatum
      X)) (𝕆 x) (𝔸 x) (𝔻 x))
    (MLr : inst% MultLines M hsizeC)
    (QZ : inst% (z : Fin (psf x).length → Fin (textLabelCount (routeTDatum X))) → CExpr (routeRd X).signature →
      (decoAlg PT (DZ z)).Sel → Prop)
    (HPz : inst% ∀ a, (𝔻 x) a → ProbeHypsL (textLabelCode (𝐂.datum 𝐟 𝐜)) hrd hrL (𝕎 x).outP (𝕎 x).ws
      (Dᵢ.routeWP (RLX) (𝐏𝐟 x)) (decoAlg PT (DZ ((𝕫𝕔 x) a))) (TT).σ ((𝔸 x) a) (EvT).P (isLocalC Dᵢ.closeL (LOCL))
      (isStripC (routeStripL X)) (isLeafC Dᵢ.leafL) ((EvT).LH a) ((EvT).SH a) ((EvT).PH a) (XR) ((OZR) ((𝕫𝕔 x) a))
      (QZ ((𝕫𝕔 x) a)) (KR) ((TT).consTL (routeTD_laws X (routeTyping X)) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping
        X)) 𝔞 (routeReaders X))
      ((TT).outSelL (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) couponOutL) (fun w
        l' => (TT).word w l')
      (fun tw l' => (TT).selWord (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) tw
        l')
      ((TT).prowTL (routeTD_laws X (routeTyping X)) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) (routeReaders X)
        (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) MLr)
      ((TT).lmatTL (routeTD_laws X (routeTyping X)) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) (routeReaders X)
        (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) MLr))
    (hfitR : inst% ∀ a, (𝔻 x) a → OracleFits (Dᵢ.routeWP (RLX) (𝐏𝐟 x)) (decoAlg PT (DZ ((𝕫𝕔 x) a))) ((OZR) ((𝕫𝕔 x) a))
      (QZ ((𝕫𝕔 x) a)) (𝐜𝐟 x) 0)
    (htop_t : inst% ∀ c : CExpr (routeRd X).signature, IsLeafC c → (∀ k, c ≠ .occ k) →
      ∀ {E : Σ u v, OExpr (routeRd X).signature u v} {ps : List ℕ}, CExpr.expandVars 𝐗 (𝕎 x).ws c = some (E, ps) →
      ∀ (ρ : Equiv.Perm (ClassVariant D DL DR C)) (ℓ : Expr.Labels (𝐂.datum 𝐟 𝐜).Perms (routeReaders X) E.2.2),
        (𝐂.datum 𝐟 𝐜).LiftConsistentNode (routeTD_laws X (routeTyping X)) (TT).dim (TT).σ ((TT).passage (routeTD_laws X
          (routeTyping X))) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) 𝔞
          (routeReaders X) ρ E.2.2 ℓ → Expr.top E.2.2 ℓ = 1)
    (hreadT : inst% ∀ (z : Σ a : Fin (𝐂.datum 𝐟 𝐜).letters, Fin ((𝐂.datum 𝐟 𝐜).readerCount a)) (c' : Fin M.blocks)
      (r' : Fin (EvT).P.n), InLines Tab.rep (M.readRow hsizeC [z] rfl c' ((EvT).P.rep r')))
    (inL : inst% (Fin (𝔞𝔯 x) → Fin (routeTDatum X).slotWidth) → Σ a : Fin (routeRd X).letters, Fin (routeReaders X a))
    (hinL : inst% ∀ a, (𝔻 x) a → ((WkT).AL a).den ((Ko.vR.comap (𝕫𝕔 x)).σ a) = [inL a])
    (hxL : inst% ∀ a, (𝔻 x) a → ∀ (E : Σ u v, OExpr (routeRd X).signature u v) (ps : List ℕ),
      CExpr.expandVars 𝐗 (𝕎 x).ws (Ko.vR.comap (𝕫𝕔 x)).node = some (E, ps) →
        [inL a].map Sigma.fst = E.1 ∧ M.isLine ((TT).lo (leftLift (TT).σ E.1 Ko.vR.ρ) (inL a).1))
    (hsvO : inst% ∀ a, (𝔻 x) a → ∀ (E : Σ u v, OExpr (routeRd X).signature u v) (ps : List ℕ),
      CExpr.expandVars 𝐗 (𝕎 x).ws (Ko.vR.comap (𝕫𝕔 x)).node = some (E, ps) →
      ∀ ℓ : Expr.Labels (𝐂.datum 𝐟 𝐜).Perms (routeReaders X) E.2.2,
        (𝐂.datum 𝐟 𝐜).LiftConsistentNode (routeTD_laws X (routeTyping X)) (TT).dim (TT).σ ((TT).passage (routeTD_laws X
          (routeTyping X))) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) 𝔞
          (routeReaders X) Ko.vR.ρ E.2.2 ℓ →
        Agrees (textLabelCode (𝐂.datum 𝐟 𝐜)) hrL E.2.2 ℓ ps ((Ko.vR.comap (𝕫𝕔 x)).y a) →
        Agrees (textLabelCode (𝐂.datum 𝐟 𝐜)) hrL E.2.2 ℓ (wordCoords (𝕎 x).ws 𝐗 (𝕎 x).wp (Ko.vR.comap (𝕫𝕔 x)).node)
          (oracleTurns hrd (SelAlg.explicit (routeTDatum X)) ((𝕆 x) a) (Ko.vR.comap (𝕫𝕔 x)).node Ko.vR.off) →
        ((WkT).AL a).den ((CoreVisit.ofRow (WkT) (Ko.vR.comap (𝕫𝕔 x))).sv a) = (TT).outSelL (routeReaders X)
          (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) couponOutL
            Ko.vR.ρ E.2.2 ℓ ((TT).moveSel (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm
              X)) 1 (leftLift (TT).σ E.1 Ko.vR.ρ) [inL a]) ∧
          ∀ x' ∈ (TT).selWord (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X))
            (((WkT).AL
            a).den ((CoreVisit.ofRow (WkT) (Ko.vR.comap (𝕫𝕔 x))).sv a))
            (leftLift (TT).σ E.2.1 Ko.vR.ρ), M.isLine x'.1):
    CoreLeafData (hsize := hsizeC) (Λ := ΛC) (val := valC) (n := (R0r).letters) (S := (R0r).signature) (H := HV)
      (readers := (R0r).readerCount) (d := (textLabelCount (routeTDatum X))) (mv := (TL).moveSel (R0r).readerCount
        (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X))) W F Kd (fun x => 𝔻 x) x pre
      (𝒱).classes (fun col z => (Ko.vR.comap (𝕫𝕔 x)).suppAt WL (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (routeReaders X)
        (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping
        X)) 𝔞 couponOutL hsizeC (textLabelCode (𝐂.datum 𝐟 𝐜)) hrd hrL 𝐗 (𝕎 x).ws (𝕎 x).wp (SelAlg.explicit (routeTDatum
        X)) (𝕆 x) (𝔸 x) (𝔻 x) col z) ovR blk := by
  have hcl : Dᵢ.closeL l = true := by
    have h := Ko.hcoreK
    rw [hclT] at h
    unfold IslandCoreCK at h
    exact h.1
  have hLN : LeafNodesAt Dᵢ.leafL Dᵢ.Zs (WkR).ws Ko.U := by
    obtain ⟨vb, hs⟩ := Ko.hv.subAt
    obtain ⟨Er, psr, hEr⟩ := Cx.hc
    have hK := LeafNodesAt.subAt (Dᵢ.leafNodesAt_of_kept (RLX) (eraseDecorated (𝐏𝐟 x)) _ hEr) hs
    rw [Ko.hn] at hK
    exact hK.2
  have hU : EnlargedC (LOCL) (routeStripL X) Dᵢ.leafL Ko.U := by
    have h := Ko.hcoreK
    rw [hclT] at h
    unfold IslandCoreCK at h
    have h' : EnlargedC (LOCL) Dᵢ.stripL Dᵢ.leafL Ko.U :=
      EnlargedC.mono (fun l' hl' => by simp [hl']) (EvenProg.enlargedC_of_enlargedCK h.2)
    exact cast (congrArg (fun s => EnlargedC (LOCL) s Dᵢ.leafL Ko.U) hstL) h'
  have hp : ProbeWords (WkR).ws (isLocalC Dᵢ.closeL (LOCL)) (isStripC (routeStripL X)) Ko.U := by
    have h := Ko.hpw
    rw [hclT] at h
    have h' : ProbeWords (WkR).ws (isLocalC Dᵢ.closeL (LOCL)) (isStripC Dᵢ.stripL) Ko.U := by
      rw [isLocalC_or_self]
      exact (SymPlGH.Record.Direct.probeWords_comp_local (WkR).ws (by simp [isLocalC, hcl])).1 h
    exact cast (congrArg (fun s => ProbeWords (WkR).ws (isLocalC Dᵢ.closeL (LOCL)) (isStripC s) Ko.U) hstL) h'
  have hJ : (Ko.vR.comap (𝕫𝕔 x)).node = .comp (.table l s t) Ko.U := by
    rw [← hclT]
    exact Ko.hn
  have hJc : IslandCoreC Dᵢ.closeL (LOCL) (routeStripL X) Dᵢ.leafL (Ko.vR.comap (𝕫𝕔 x)).node := by
    rw [hJ]
    exact ⟨hcl, hU⟩
  have hpwc : ProbeWords (𝕎 x).ws (isLocalC Dᵢ.closeL (LOCL)) (isStripC (routeStripL X)) (Ko.vR.comap (𝕫𝕔 x)).node := by
    rw [hJ]
    exact (SymPlGH.Record.Direct.probeWords_comp_local (𝕎 x).ws (by simp [isLocalC, hcl])).2 hp
  have hexK := rowVisits_expands (X := XR) (wx := eraseDecorated (𝐏𝐟 x))
    (hv := Ko.hv.row_visits) (h₀ := Cx.hc)
  have hXc : ∀ (E : Σ u v, OExpr (routeRd X).signature u v) (ps : List ℕ),
      CExpr.expandVars 𝐗 (𝕎 x).ws (Ko.vR.comap (𝕫𝕔 x)).node = some (E, ps) → CExpr.expandVars (XR) (𝕎 x).ws (Ko.vR.comap
        (𝕫𝕔 x)).node = some (E, ps) := by
    intro E ps hE
    obtain ⟨EK, psK, hEK⟩ := hexK
    have hEK' := Dᵢ.expandVars_kept_of_some (RLX) (eraseDecorated (𝐏𝐟 x)) _ hEK
    have h3 : (E, ps) = (EK, psK) := Option.some.inj (hE.symm.trans hEK')
    rw [h3]
    exact hEK
  have hwc : wordCoords (𝕎 x).ws 𝐗 (𝕎 x).wp (Ko.vR.comap (𝕫𝕔 x)).node = wordCoords (𝕎 x).ws (XR) (Dᵢ.routeWP (RLX) (𝐏𝐟
    x)) (Ko.vR.comap (𝕫𝕔 x)).node := by
    obtain ⟨EK, psK, hEK⟩ := hexK
    exact (Dᵢ.wordCoords_kept_of_some (RLX) (eraseDecorated (𝐏𝐟 x)) _ hEK).symm
  have h0 : (ℝℤ x).off = 0 := by first | rfl | simp [h₀]
  have hb : Ko.vR.off + nWord Ko.vR.node ≤ (ℝℤ x).off + nWord (ℝℤ x).node := Ko.hv.off_add_nWord_le
  have hden : ∀ a, (𝔻 x) a → ∀ k, (Ko.vR.comap (𝕫𝕔 x)).off ≤ k → k < (Ko.vR.comap (𝕫𝕔 x)).off + nWord (Ko.vR.comap (𝕫𝕔
    x)).node →
      (decoAlg PT (DZ ((𝕫𝕔 x) a))).den ((OZR) ((𝕫𝕔 x) a) k) = (SelAlg.explicit (routeTDatum X)).den ((𝕆 x) a k) := by
    intro a _ k _ hk
    have hk' : k < nWord (𝐜𝐟 x) := by
      have hb' : Ko.vR.off + nWord Ko.vR.node ≤ nWord (𝐜𝐟 x) := by
        rw [h0, Nat.zero_add] at hb
        exact hb
      exact lt_of_lt_of_le hk hb'
    rw [Cx.hOr ((𝕫𝕔 x) a) k hk']
    rfl
  have hfitc : ∀ a, (𝔻 x) a → OracleFits (Dᵢ.routeWP (RLX) (𝐏𝐟 x)) (decoAlg PT (DZ ((𝕫𝕔 x) a)))
      ((OZR) ((𝕫𝕔 x) a)) (QZ ((𝕫𝕔 x) a)) (Ko.vR.comap (𝕫𝕔 x)).node (Ko.vR.comap (𝕫𝕔 x)).off := by
    intro a ha
    obtain ⟨vb, hs⟩ := Ko.hv.subAt
    have hf := EvenProg.oracleFits_of_subAt (hfitR a ha) hs
    have e : Ko.vR.off = (((ℝℤ x).node.tokens.take Ko.tq).map EvenProg.wordInd).sum := by
      kernel_exact Ko.hv.off_tokens.trans (Nat.zero_add _)
    show OracleFits _ _ _ _ Ko.vR.node Ko.vR.off
    rw [e]
    exact hf
  have hrepS := RowVisit.representsRows_islandHPL_den (TT) (routeReaders X) (routeTD_readerCount_lifted X (routeTyping
    X) _ _ (routePerm X)) 𝔞 (textLabelCode (𝐂.datum 𝐟 𝐜))
    (𝕎 x).inProgram (𝕎 x).outP (𝕎 x).ws (𝔸 x) Tab (EvT).P Rd WL MLr (routeTwist_laws X (routeTyping X))
    (routeTD_twistsLetters X (routeTyping X) (routePerm X) (fun _ => rfl) 𝔪 (routeTD_laws X (routeTyping X)))
      (routeActsOnSortsR X) couponOutL
    couponLetters hrL (A₀ := fun a => decoAlg PT (DZ ((𝕫𝕔 x) a))) (O₀ := fun a => (OZR) ((𝕫𝕔 x) a))
    (Q₀ := fun a => QZ ((𝕫𝕔 x) a)) HPz
    (fun c _ _ hE => (congrFun (inPC_congr (𝕎 x).ws (TT) (X := 𝐗) (X' := XR) rfl) c).trans
      (inPC_eq_wordPerm (TT) (XR) (𝕎 x).ws c hE))
    (fun c _ _ hE => (congrFun (outPC_congr (𝕎 x).ws (TT) (X := 𝐗) (X' := XR) rfl) c).trans
      (outPC_eq_wordPerm (TT) (XR) (𝕎 x).ws c hE))
    (fun c hc hne _ _ hE ρ ℓ hcn => htop_t c hc hne (Dᵢ.expandVars_kept_of_some (RLX) (eraseDecorated (𝐏𝐟 x)) c hE) ρ ℓ
      hcn)
    (Dᵢ.one_le_keyK (RLX))
    (fun l' hl' => by
      have h2 := Dᵢ.strip_disj l' (by rw [hstL]; exact hl')
      exact ⟨h2.1, by simp [h2.1, h2.2]⟩)
    hreadT (Ko.vR.comap (𝕫𝕔 x)) (fun a => (CoreVisit.ofRow (WkT) (Ko.vR.comap (𝕫𝕔 x))).sv a) hJc hpwc hXc hwc hden hfitc
      inL (by kernel_exact hinL) hxL (by kernel_exact hsvO)
  have hsvS₀ := RowVisit.coreLeaf_hsv (W := WL) (T := routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (readers := routeReaders X)
    (hreaders := (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X))) (mat := routeMat 𝐂₀ 𝐟 𝐜) (A :=
    routeTwist X (routeTyping X)) (act := 𝔞) (couponOutL := couponOutL) (hsize := hsizeC) («CL» := CLr) (code :=
    textLabelCode (𝐂.datum 𝐟 𝐜)) (hr := hrd) (hrL := hrL) (op := op) (X := 𝐗) (ws := (𝕎 x).ws) (wp := (𝕎 x).wp) (Asel :=
    SelAlg.explicit (routeTDatum X)) (O := 𝕆 x) (AL := 𝔸 x) (D := 𝔻 x) (v := (Ko.vR.comap (𝕫𝕔 x))) (Pt := (EvT).P) (Tb
    := Tab) (Rd := Rd) (inProgram := (𝕎 x).inProgram) (outP := (𝕎 x).outP) (closeL := Dᵢ.closeL) (localL := LOCL) (stripL :=
    routeStripL X) (LH := (EvT).LH) (SH := (EvT).SH) (PH := (EvT).PH) (sv := (CoreVisit.ofRow (WkT) (Ko.vR.comap (𝕫𝕔
    x))).sv) (hJ := hJ) (hlab := hlabS) (hrep := by kernel_exact hrepS)
  clear hexK
  rcases Sh with ⟨Pt, locLP, stripLP, leafLP, K0, K1, Cw, ew, stripVPL, hr, wt, Cons, lift, ty, lmatL, prowL, inLP,
    hcap, σ₀, ξIn,
    dD, sP, valsS, stripQ, hlocL, hstripL, hleafL, ok⟩
  dsimp only at hInLP hξ
  subst hInLP hξ
  rcases Ko with @⟨vR, tq, hv, clK, U, hn, hI, hslice, βK, nC, hcoreK, hpw, hlenY, hsvR, y, hy, hKP, hkind, hin, hcl⟩
  dsimp only at hclT
  subst hclT
  let v₀ := ℝℤ x
  kernel_exact routeCoreLeafDataT
    (X := X) (RI := Dᵢ) (Tb := TbC) (LB := LBC) (Gl := GlC) (d := textLabelCount (routeTDatum X))
    (hreaders := routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (un := 𝐮𝐧) (hun := 𝐡𝐮𝐧) (act := 𝔞)
    (leafRP := leafRPC) (leafOP := leafOPC) (islandColP := islandColPC) (islandTokProgram := islandTokPC)
    (carriesC := carries) (eI := InputBits D) (code := textLabelCode (routeTDatum X)) (code₀ := code₀C)
    (hτ := routeSlotTwistR X) (D₀Z := 𝐃₀ℤ) (hcountR := 𝐡𝐜𝐔) (vZ := 𝐯ℤ) (κ := 𝛋ℤ) (hunlo := 𝐡𝐮𝐧𝐥𝐨)
    (hS := routeActsOnSortsR X) (mate := mateC) (sliceLP := sliceLPC) (trProgram := trPC) (leafP := leafPC) (LK := LKC)
    (cupFbP := cupFbPC) (capFbP := capFbPC) (clP := clPC) (trFbP := trFbPC) (FbW := FbWC) (Ks := KsC) (tlP := tlPC)
    (htl := htlC) (slot0 := slot0C) (loProgram := loPC) (railP := railPC) (hrail := hrailC) (leafFlagP := leafFlagPC)
    (exprP := exprPC) (PcP := PcPC) (phiP := phiPC) (sharedP := sharedPC) (origTP := origTPC) (origIP := origIPC)
    (marksProgram := marksPC) (trLabel := trLabelC) (c₀ := c₀C) (l := l) (s := s) (t := t) (hML := hML) (VC := 𝒱) (Pt := Pt)
    (locLP := locLP) (stripLP := stripLP) (leafLP := leafLP) (K0 := K0) (K1 := K1) (Cw := Cw) (ew := ew)
    (stripVPL := stripVPL) (hr := hr) (hrL := hrL) (wt := wt) (Cons := Cons) (lift := lift) (ty := ty)
    (lmatL := lmatL) (prowL := prowL) (r := r) (hr0 := pos_of_shapeCap_le hcap) (hdir := lt_of_shapeCap_le hcap)
    (σ₀ := σ₀) (dD := dD) (sP := sP) (valsS := valsS) (stripLab := Cx.stripLab) (stripQ := stripQ)
    (stripRead := Cx.stripRead) (x := x) (c := 𝐜𝐟 x) (P₀ := 𝐏𝐟 x) (b₀ := Cx.b₀) (henv₀ := Cx.henv₀)
      (D := Cx.D)
    (bZ := Cx.bZ) (HoutL := 𝐇ℤ) (isIslandC := isIslandC closeL) (hisl := Cx.hisl) (frames := Cx.frames) (v₀ := v₀)
    (hv₀ := rfl) (hoff₀ := rfl) (hρ₀ := rfl) (hy₀ := fun _ => rfl) (hσ₀ := fun _ => rfl) (vR := vR) (q := tq)
    (hv := hv) (U := U) (hn := hn) (hI := hI) (hslice := hslice) (SHZ := Cx.SHZ) (β := β) (hcoreK := hcoreK)
    (hpw := hpw) (hties := Cx.hties) (hwalk := islandCoreCK_walk carries hcoreK) (hact := Cx.hact) (hc := Cx.hc)
    (hlocL := hlocL) (hstripL := hstripL) (hleafL := hleafL) (hsv := Cx.hsv) (hKn := Cx.hKn)
    (hcount := shapeCount_le_of_shapeCap_le hcap) (hlen₀ := Cx.hlen₀) (hlenY := hlenY) (hsvR := hsvR)
    (hleafF := Cx.hleafF) (hpure := Cx.hpure) (hcN := Cx.hcN) (htabT := Cx.htabT) (hletM := Cx.hletM)
    (hsplit := Cx.hsplit) (honeM := Cx.honeM) (arity := 𝔞𝔯) (qa := (routeTDatum X).slotWidth) (φ := 𝕫𝕔 x)
    (Dr := fun x => 𝔻 x) (hDr := Cx.hDz) (Kd := Kd) (hKr := kcast% Cx.hKr) (hKv := Cx.hKv)
    (hKdir := Cx.hKdir) (hlabK := Cx.hlab) (hlabDK := Cx.hlabD) (expK := EXK) (coordsK := COK)
    (hexp := expOfKeyU_shapeKey (XR) (fun ξ => eraseDecorated (𝐏𝐟 ξ)) x)
    (hco := coordsOfKeyU_shapeKey (XR) (fun ξ => eraseDecorated (𝐏𝐟 ξ)) (fun ξ => Dᵢ.routeWP (routeRail X) (𝐏𝐟 ξ))
      (turnCoords_hwpU (XR) (CUP) (fun ξ => eraseDecorated (𝐏𝐟 ξ))) x)
    (hclose := by unfold IslandCoreCK at hcoreK; exact hcoreK.1)
    (hdisj := fun l' hl' => by
      have h2 := Dᵢ.strip_disj l' (by rw [hstL]; exact hl')
      exact ⟨h2.1, by simp [h2.1, h2.2]⟩)
    (op := op)
    (hvis := fun _ _ hc => (routeLoopCaps 𝐂 𝐂₀ 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) (routeTwist X
      (routeTyping X)) 𝔪 𝔥𝔄₁ 𝔣₀ 𝔣₁).visibleReached_classOf_isSome (routeReaders X) (routeTD_readerCount_lifted X
      (routeTyping X) _ _ (routePerm X)) M 𝔥𝔄 𝔥𝔗 (routeWordTotalLines X M hML hcol hrow) hc)
    (hrep := fun _ _ Kc _ _ => (routeLoopCaps 𝐂 𝐂₀ 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) (routeTwist X
      (routeTyping X)) 𝔪 𝔥𝔄₁ 𝔣₀ 𝔣₁).visibleReached_rep_reached (routeReaders X) (routeTD_readerCount_lifted X
      (routeTyping X) _ _ (routePerm X)) M 𝔥𝔄 𝔥𝔗 (routeWordTotalLines X M hML hcol hrow) Kc)
    (sv := fun col z => (vR.comap (𝕫𝕔 x)).suppAt WL (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (routeReaders X)
      (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X))
      𝔞 couponOutL hsizeC (textLabelCode (𝐂.datum 𝐟 𝐜)) hrd hrL 𝐗 (𝕎 x).ws (𝕎 x).wp (SelAlg.explicit (routeTDatum X)) (𝕆
      x) (𝔸 x) (𝔻 x) col z)
    (hsvS := hsvS₀) (h₀ := RowVisits.mono (fun _ h => absurd h Bool.false_ne_true) hv.row_visits)
    (hocc := by
      have h := islandCoreCK_walk carries hcoreK
      first | exact (Bool.or_eq_false_iff.mp h).2 | simp_all)
    (hone := fun a ha => ⟨_, (Classical.choose_spec hin).1 a ha⟩) (valsZ := valsZ) (KsZ := KsZ) (hB := hB)
    (hturns := hturns) (hO := hOZ) (hst := hstL) (codesP := codesP) (hcodes := hcodes) (W := W) (F := F) (pre := pre)
    (blk := blk) (hpre := hpre) (Lb := Lb) (hLb := hLb) (Tab := Tab) (Rd := Rd) (Zs := Dᵢ.Zs) (hroot := hroot₀)
    (houtP := houtP) (hinP := hinP) (hcR := hcR) (hTv := hTv) (hletv := hletv) (hZ := hZ) (hLN := hLN) (hp := hp)
    (hU := hU) (hL := hL) (idIdx := idIdx) (wtIdx := wtIdx) (repB := repB) (cls := cls) (colMap := colMap) (dg := dg)
    (Hn := Hn) (HW := HW) (hreach := hreach) (hrefs := hrefs) (hfib := hfib) (hplace := hplace) (hlen := hlen)
    (hblk := hblk) (s₀ := s₀) (ovR := ovR) (hov := hov)

end Route

end SymPlGH.Record.Direct
