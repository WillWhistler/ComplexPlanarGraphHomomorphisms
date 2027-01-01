module

public import SymPlGH.Even.Direct.Route.RouteRestHDataHnHW
public import SymPlGH.Even.Direct.Route.Notation
public import SymPlGH.Even.Direct.RouteCore.Notation

/-!
# The data of the block of a visited island core at the route

See Lemma 14.36 (at an island coefficient) and Lemma 14.37.
-/

@[expose] public section

set_option linter.unusedSectionVars false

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

attribute [local irreducible] CExpr.PortsMoved TypedMergedL WordNodesFit RouteOwnerShapes RouteStripFits
  CExpr.CoreTablesIn fieldedCheckerboardReplayProgram Program.restrictInput respellState
attribute [local irreducible] routeLetters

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
/-- The directions followed by the terms. -/
local notation "𝐃𝐆" => (routeFIDg X st (routeFoldR X nP) TSg nb tokP isTrP dirP (routeFoldDfl X nP))

open SymPlGH.Record.Direct.CompileProg (PB NB BB tableB lensOf nameLetterProgram)
open SymPlGH.Evaluation.Odd.Record.EvenProg (NoDupRef)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits WRes
  wgRsBits colBits svColBits letterBits permsBits swBits eBits TDBase)

variable (M : MoritaLines (routeTDatum X) (routeTD_laws X (routeTyping X)))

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

variable {TbC LBC GlC leafRPC leafOPC islandColPC islandTokPC code₀C mateC sliceLPC trPC leafPC LKC cupFbPC capFbPC
  clPC trFbPC FbWC KsC tlPC htlC slot0C loPC railPC hrailC leafFlagPC exprPC PcPC phiPC sharedPC origTPC origIPC marksPC
  trLabelC c₀C}

set_option hygiene false in
/-- The root of the walk of the island cores of an input on the tuples of codes. -/
local notation "ℝℤ" x => (routeCoreRootFam 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X
  (routeTyping X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _)
  (textLabelCode (routeTDatum X)) hrd hrL M 𝐗 op hop couponOutL carries (isIslandC closeL) 𝐭𝐥 𝐥𝐨𝐓 𝐮𝐧 𝐡𝐮𝐧 𝐡𝐮𝐧𝐥𝐨
  (routeActsOnSortsR X) 𝐡𝐜𝐔 𝐡𝐫₀ (routeSlotTwistR X) 𝐏𝐟 𝐜𝐟 𝐦𝐤𝐟 𝐓𝐦𝐟 𝐖𝐬𝐟 𝐖𝐨𝐟 𝐰𝐩𝐟 𝐃₀𝐟 hEf 𝐡𝐥𝐨 𝐡𝐝𝐮 𝐡𝐦𝐚 𝐇𝐨𝐮𝐭 𝐐𝐰 𝐁 𝔡𝔣 𝐫𝐎𝐟𝐟 𝔥𝔠𝔩
  𝔥𝔡 𝔥𝔯𝔡 𝔥𝔴𝔟 𝔥𝔴𝔫 (routeReaders_pos X M) 𝐭𝐯𝐘 𝐫𝐚𝐢𝐥𝐘 𝐟𝐢𝐭𝐘 𝔥𝔠₀ 𝔥𝔠𝔳 𝔥𝔠𝔭 x)

set_option hygiene false in
/-- The codes of the cast tuples of an input. -/
local notation "𝕫𝕔" x => fun a => (𝕎 x).cz ((𝕔 x) a)

set_option hygiene false in
/-- The start reading of an input at a tuple of codes. -/
local notation "𝐃₀ℤ" => fun z : Fin (psf x).length → Fin (textLabelCount (routeTDatum X)) => 𝐃₀𝐟 x (List.ofFn z)

set_option hygiene false in
/-- The values of the shared group words of an input at the leaves of a tuple of codes. -/
local notation "𝐯ℤ" => fun (z : Fin (psf x).length → Fin (textLabelCount (routeTDatum X))) (h : ℕ) => (pairValue
  (routeSlotTwistR X).act (routeSlotTwistR X).mul (𝐖𝐬𝐟 x) (liftLeaf TT (textLabelCode (routeTDatum X)) (EvenProg.outPC
  TT 𝐗 (eraseDecorated (𝐏𝐟 x))) (𝐜𝐟 x) (List.ofFn z)) h).left

set_option hygiene false in
/-- The twists of the decorations of an input from the typing table of its start marks. -/
local notation "𝛋ℤ" => (routeKappaL TT 𝐗 (eraseDecorated (𝐏𝐟 x)) (𝐜𝐟 x) (𝐦𝐤𝐟 x) (𝐖𝐬𝐟 x) (𝐏𝐟 x))

set_option hygiene false in
/-- The output handles of the walk of an input at a tuple of codes, retyping their outputs. -/
local notation "𝐇ℤ" => fun z : Fin (psf x).length → Fin (textLabelCount (routeTDatum X)) => rwHO 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀
  (routeTwist X (routeTyping X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X))
  (textLabelCode (routeTDatum X)) 𝐗 𝐭𝐥 𝐥𝐨𝐓 𝐮𝐧 𝐡𝐮𝐧 𝐡𝐮𝐧𝐥𝐨 (routeActsOnSortsR X) 𝐡𝐜𝐔 (routeSlotTwistR X) (𝐏𝐟 x) (𝐜𝐟 x) (𝐦𝐤𝐟
  x) (𝐖𝐬𝐟 x) (𝐃₀𝐟 x) 𝐡𝐥𝐨 𝐡𝐝𝐮 𝐡𝐦𝐚 (List.ofFn z) (𝐇𝐨𝐮𝐭 x (List.ofFn z))

open scoped Notation.CdX Notation.TDX Notation.fdX Notation.cjX Notation.sVX Notation.nmsX Notation.VtX_CL_etc
  Notation.LX Notation.RLX Notation.TABX Notation.RTr Notation.R0r Notation.TL
set_option hygiene false in
/-- The keys of the expansions of the shapes. -/
local notation "EXK" => (expOfKeyU (XR) (fun ξ => eraseDecorated (𝐏𝐟 ξ)))
set_option hygiene false in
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

section CoreDtWHnHW

local notation "𝔗ₘ" => (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd
  (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X)))

local notation "𝔏ₘ" => (routeLifted (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd
  (routeLetters X).K.K) (routePerm X))

local notation "𝔛ₘ" => (routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K) (starRingEnd
  (routeLetters X).K.K) (routeRail X) (routeTableSide X).table

local notation "𝔊ₘ" => (routeTDatum X).Perms ⋊[actHom (routeSlotTwistR X).act (routeSlotTwistR X).mul] Equiv.Perm
  (ClassVariant D DL DR C)

local notation "𝔎ₘ" => (routeLoopCaps (routeTD X (routeTyping X)) (routeDatumAt X (routeTyping X)) (rangeSection
  (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (routeTD_laws X (routeTyping X)) (routeTwist X
  (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite) (routeTwist_laws X (routeTyping X)).one
  (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X (routeTyping X)))

local notation "𝔱ₘ" => (routeTD_twistsLetters X (routeTyping X) (routePerm X) (fun _ => rfl) (tablePerm_dual D DL DR C
  X.fixed X.finite) (routeTD_laws X (routeTyping X)))

local notation "𝔙ₘ" => (routeLoopCaps (routeTD X (routeTyping X)) (routeDatumAt X (routeTyping X)) (rangeSection
  (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (routeTD_laws X (routeTyping X)) (routeTwist X
  (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite) (routeTwist_laws X (routeTyping X)).one
  (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X (routeTyping X))).visibleClasses (routeReaders X)
  (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) M (routeTwist_laws X (routeTyping X))
  (routeTD_twistsLetters X (routeTyping X) (routePerm X) (fun _ => rfl) (tablePerm_dual D DL DR C X.fixed X.finite)
  (routeTD_laws X (routeTyping X))) (routeWordTotalLines X M hML hcol hrow)

local notation "𝔴ₘ" => fun x => EvenDatumCore.routeWordsC (routeCutsOf X) (st x)

local notation "𝔠ₘ" => fun x => (routeDatumAt X (routeTyping X)).routeCC (rangeSection (routeLetters X).K) (starRingEnd
  (routeLetters X).K.K) (routeTable X (routeTyping X)) (routeRail X) (routeTableSide X).table (routeTableSide X).NT
  (routeCutsOf X) (st x)

local notation "𝔚ₘ" => (routeWordTabSegment X 𝔞𝔯 stPₘ cutsPₘ NTPₘ KDPₘ Sₘ st mkₘ letterCupₘ PPₘ MKPₘ WPₘ hpos₀ₘ hMKₘ
    hWPₘ
  hrSₘ hrGₘ dfltₘ)

local notation "𝔭ₘ" => (routeWordPV X 𝔞𝔯 stPₘ cutsPₘ NTPₘ KDPₘ Sₘ)

local notation "𝔡ₘ" => (routeWordStarts X 𝔞𝔯 stPₘ cutsPₘ NTPₘ KDPₘ Sₘ st mkₘ letterCupₘ hpos₀ₘ)

local notation "𝔇ₘ" => (routeWordTabsDefs X M hML hcol hrow 𝔞𝔯 stPₘ cutsPₘ NTPₘ KDPₘ Sₘ st mkₘ letterCupₘ PPₘ MKPₘ WPₘ
  hpos₀ₘ hMKₘ hWPₘ hrSₘ hrGₘ dfltₘ e₀ₘ psₘ hEₘ Kd.segment F)

local notation "ξ𝟙ₘ" => (CoreShape.closure 1 : CoreShape (Dᵢ.leafNVR (routeRail X) + Dᵢ.turnKR (routeRail X) *
  Dᵢ.leafNWR (routeRail X) + Dᵢ.turnKR (routeRail X) + 1) (Dᵢ.leafKOR (routeRail X)))

local notation "𝔐ₘ" => ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd
  (routeLetters X).K.K)).withMirrors

local notation "𝕚ₘ" => (EvenProg.inPC (R₀ := (R0r).withMirrors) (TL) ((XKm)) (WkT).ws)

local notation "𝕠ₘ" => (EvenProg.outPC (R₀ := (R0r).withMirrors) (TL) ((XKm)) (WkT).ws)

local notation "𝕎𝕜ₘ" => (CoreWalk.mapSigWith (R0r).embedIdx (WkT) (𝕚ₘ) (𝕠ₘ))

local notation "𝔼𝕧ₘ" => (CoreEval.mapSigWith (f := (R0r).embedIdx) (EvT) (𝕚ₘ) (𝕠ₘ))

local notation "𝕡₀ₘ" => (coreAtMapSigWith (R0r).embedIdx (𝕚ₘ) (𝕠ₘ) (CoreVisit.armCR (WkT) (CoreVisit.ofRow (WkT)
  (Ko.vR.comap (𝕫𝕔 x))) (CL) Ko.U, TQ,
  β))

local notation "𝕧₀ₘ" => (CoreVisit.mapSigWith (R0r).embedIdx (WkT) (𝕚ₘ) (𝕠ₘ) (CoreVisit.ofRow (WkT) (Ko.vR.comap (𝕫𝕔
    x))))

local notation "𝕔𝕝ₘ" => (CExpr.mapSig (R0r).embedIdx (CL))

local notation "𝕌ₘ" => (CExpr.mapSig (R0r).embedIdx Ko.U)

local notation "𝔰ₘ" => (stripColMap (M := M) (routePerm X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm
  X)) (𝕎𝕜ₘ) id (fun w => coreStripLen (𝕎𝕜ₘ).ws w.row.node))

local notation "𝔡𝔤ₘ" => (stripDiag (routePerm X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (𝕎𝕜ₘ)
  id (fun w => coreStripLen (𝕎𝕜ₘ).ws w.row.node))

local notation "𝔯ₘ" => (RouteVisitRows (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd
  (routeLetters X).K.K) (routePerm X) (routeTD_laws X (routeTyping X)) CLₘ (routeDatumAt X (routeTyping X)) (routeTwist
  X (routeTyping X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) codeₘ hrcₘ 𝔎ₘ
  MLₘ (𝕎𝕜ₘ) (𝔼𝕧ₘ) (fun l c => (routeTL X).Reached M l c) ((𝔻 x)) op id)

local notation "𝔖ₘ" => (RouteStripRows (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd
  (routeLetters X).K.K) (routePerm X) (routeTD_laws X (routeTyping X)) CLₘ (routeDatumAt X (routeTyping X)) (routeTwist
  X (routeTyping X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) codeₘ hrcₘ 𝔎ₘ
  MLₘ (𝕎𝕜ₘ) (𝔼𝕧ₘ) (fun l c => (routeTL X).Reached M l c) ((𝔻 x)) op id farₘ dualLₘ nextPortₘ gateₘ couponOutLₘ goodₘ
  (fun w => coreStripLen (𝕎𝕜ₘ).ws w.row.node))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
/-- **The data of the block of a visited island core of the walk of the support witness, with its word tables and
native facts** (Lemmas 14.36 and 14.37): `routeCoreDtW` at the fields `Hn` and `HW` of `routeCoreDtW_HnHW`,
the expansion, the word coordinates and the text of the walk with mirrors being the maps of those of the text,
the word coordinates of the tables their reader slots (`turnCoords_table`) and the outer words of the reached
word subdivisions those of the core (`stripWords_coreReachedAt_armCR`). -/
def routeCoreDtW_route
    (st p : inst% Input D → MacroState)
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
    {r : ℕ}
    {Kd : DescLabels (InputBits D) (routeTDatum X).slotWidth r 𝔞𝔯 (stripDescBits (finTypeBits (CoreShape
      (Dᵢ.leafNVR (routeRail X) + Dᵢ.turnKR (routeRail X) * Dᵢ.leafNWR (routeRail X) +
        Dᵢ.turnKR (routeRail X) + 1) (Dᵢ.leafKOR (routeRail X))))) (dirDescBits M.blocks)}
    (Sh : inst% RouteCoreShared (TDd := 𝐂) (fd := 𝐟) (cj := 𝐜) (sV := routePerm X) (laws := routeTD_laws X
      (routeTyping X))
      (Cd := 𝐂₀) (railT := routeRail X) (M := M) (RI := Dᵢ) (Tb := TbC) (LB := LBC) (Gl := GlC) (eI := InputBits D)
      (r := r))
    {x : Input D}
    (Cx : inst% RouteCoreAtXCtx (TDd := 𝐂) (fd := 𝐟) (cj := 𝐜) (sV := routePerm X) (laws := routeTD_laws X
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
    (hInLP : inst% Sh.inLP = (INLP))
    (hξ : inst% Sh.ξIn = CoreShape.inLetter)
    (l : inst% ℕ)
    (s t : inst% ℕ × Bool)
    (hclT : inst% Ko.cl = CExpr.table l s t)
    (β : inst% ℕ)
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
            (leftLift (TT).σ E.2.1 Ko.vR.ρ), M.isLine x'.1)
    (stPₘ : inst% Program (Input D) MacroState (InputBits D) macroStateBits)
    (cutsPₘ : inst% Program (Input D) (List (ℕ × ℕ)) (InputBits D) (listBitEncoding (prodBitEncoding NB NB)))
    {bₘ : ℕ}
    (NTPₘ : inst% CompileProg.NodeTablePrograms (routeTableSide X).NT bₘ)
    (KDPₘ : inst% Program (Input D) (List (Fin ((routeTDatum X).letters + 1))) (InputBits D) (kindListBits (routeTDatum
      X).letters))
    (Sₘ : inst% (Input D) → SharedPositions R0r)
    (mkₘ : inst% (Input D) → StartMarks)
    (letterCupₘ : inst% ∀ a : Letter, OExpr (R0r).signature [] [(𝔛ₘ).letterOf a, (𝔛ₘ).letterOf (dualLetter a)])
    (PPₘ : inst% Program (Input D) DecoProgram (InputBits D) decoProgramBits)
    (MKPₘ : inst% Program (Input D) (List ((ℕ × ℕ) × ℕ)) (InputBits D) (listBitEncoding (prodBitEncoding
      (prodBitEncoding NB
      NB) NB)))
    (WPₘ : inst% Program (Input D) (List GroupWordNode) (InputBits D) (listBitEncoding EvenProg.gwBits))
    (hpos₀ₘ : inst% ∀ a, 0 < (R0r).readerCount a)
    (hMKₘ : inst% ∀ x, MKPₘ.run x = (mkₘ x).1)
    (hWPₘ : inst% ∀ x, WPₘ.run x = (Sₘ x).words)
    (hrSₘ : inst% Fintype.card (Σ a : Fin (routeTDatum X).letters, Fin ((routeTDatum X).readerCount a)) ≤ r)
    [Fintype 𝔊ₘ]
    (hrGₘ : inst% Fintype.card 𝔊ₘ ≤ r)
    (dfltₘ : inst% Fin r)
    (e₀ₘ : inst% (Input D) → OExpr (R0r).signature [] [])
    (psₘ : inst% (Input D) → List ℕ)
    (hEₘ : inst% ∀ x, CExpr.expandVars 𝔛ₘ (𝔴ₘ x) (𝔠ₘ x) = some (⟨[], [], e₀ₘ x⟩, psₘ x))
    (hstₘ : inst% ∀ x, stPₘ.run x = st x)
    (hcutsPₘ : inst% ∀ x, cutsPₘ.run x = routeCutsOf X (st x))
    (hbₘ : inst% 1 ≤ bₘ)
    (hpvΓₘ : inst% ∀ z h, (𝔻 x) z → 𝔭ₘ x z h ∈ routeWordGroup X M st e₀ₘ psₘ hEₘ x)
    (restₘ : inst% FoldDefs r)
    (posSₘ : inst% ℕ → ℕ → Bool → ℕ)
    (idIdxₘ : inst% CExpr (𝔐ₘ).signature → ℕ → Equiv.Perm (ClassVariant D DL DR C) → Equiv.Perm (ClassVariant D DL DR
      C) → Fin
      M.blocks → Fin (routeWordClasses X M hML hcol hrow).classes → ℕ)
    (identLtₘ : inst% ∀ cₘ off ρ sᵦ col K', coreKind (LOCL) (routeStripL X) Dᵢ.leafL cₘ = .ident → idIdxₘ cₘ off ρ sᵦ
      col K' <
      Lb)
    (identOₘ : inst% ∀ w tv st', CoreReachedAt (𝕎𝕜ₘ) (𝔼𝕧ₘ) Dᵢ.leafL (routeWordClasses X M hML hcol hrow).classes
      (mirrorCarries (R0r) carries) (𝕡₀ₘ) (w, tv, st') → coreKind (LOCL) (routeStripL X) Dᵢ.leafL w.row.node = .ident →
      ∀ col K' z, (PushVisit (R0r).embedIdx (WkT) (coreOutCls (routeTL X) (R0r).readerCount (routeTD_readerCount_lifted
      X (routeTyping X) _ _ (routePerm X)) 𝒱 (WkT) (𝔻 x) (LOCL) (routeStripL X) Dᵢ.leafL)) w col K' z ↔ (𝔻 x) z ∧
      FoldRel ((𝔻 x)) (fun _ _ => False) (labelsLab 𝔚ₘ Kd.segment F x) (fibreDefs id (labelsRds 𝔚ₘ Kd.segment F x) ++ 𝔇ₘ
      x ++ restₘ) (idIdxₘ w.row.node w.row.off w.row.ρ w.s col K') z)
    (sitesₘ : inst% List (ℕ × Equiv.Perm (ClassVariant D DL DR C) × (ℕ × Bool) × ℕ))
    (ρ₀ₘ : inst% Equiv.Perm (ClassVariant D DL DR C))
    {lawsEₘ : (routeTDatum X).Laws}
    {MEₘ : MoritaLines (routeTDatum X) lawsEₘ}
    {hsizeEₘ : ∀ bₘ, 0 < MEₘ.size bₘ}
    {ΛEₘ : Type}
    [CommGroup ΛEₘ]
    {valEₘ : ΛEₘ →* (routeLetters X).K.Kˣ}
    {Tbₘ : EvenTables MEₘ hsizeEₘ ΛEₘ valEₘ}
    {LBₘ : EvenProg.LedgerOps ΛEₘ}
    {Glₘ : List ℕ}
    {dEₘ : ℕ}
    {actEₘ : Equiv.Perm (ClassVariant D DL DR C) → (routeTDatum X).Perms → (routeTDatum X).Perms}
    {XEₘ : CompressedExpansion (𝔐ₘ).signature}
    {letterPₘ : Program (ℕ × Bool) ℕ CompileProg.PB NB}
    {letter_runₘ : ∀ a, letterPₘ.run a = (XEₘ.letterOf a).val}
    {codeEₘ : (routeTDatum X).Perms ↪ Fin dEₘ}
    {d₀ₘ : ℕ}
    {code₀ₘ : (𝔐ₘ).Perms ↪ Fin d₀ₘ}
    {P₀ₘ : DecoProgram}
    {yEₘ : List (Fin dEₘ)}
    {TEₘ : LiftedLetters (routeTDatum X) (𝔐ₘ).letters (Equiv.Perm (ClassVariant D DL DR C))}
    {bEₘ : EvenProg.TDBase Tbₘ Glₘ}
    {eₘ : EvenProg.WEnvL Tbₘ Glₘ 𝔐ₘ (Equiv.Perm (ClassVariant D DL DR C)) dEₘ}
    (heₘ : inst% (EvenProg.envLP Tbₘ LBₘ Glₘ TEₘ XEₘ letterPₘ letter_runₘ codeEₘ actEₘ code₀ₘ).run ((((CExpr.mapSig
      (R0r).embedIdx (𝐜𝐟 x)), P₀ₘ), yEₘ), bEₘ) =
      eₘ)
    (pcₘ wUₘ : inst% ℕ)
    (hUₘ : inst% EvenProg.SubAt (CExpr.mapSig (R0r).embedIdx (𝐜𝐟 x)) 0 0 (𝕌ₘ) (TQ) wUₘ)
    (jbAtₘ : inst% ℕ → ℕ × Bool)
    (hsitesₘ : inst% sitesₘ = coreStripSites (𝕎𝕜ₘ).inProgram (𝕎𝕜ₘ).outP (mirrorCarries (R0r) carries) (isLeafC Dᵢ.leafL)
      (fun tᵦ =>
      (EvenProg.routeKindP Tbₘ LBₘ Glₘ 𝔐ₘ (Equiv.Perm (ClassVariant D DL DR C)) dEₘ code₀ₘ Sh.locLP Sh.stripLP
      Sh.leafLP).run (eₘ, tᵦ)) (EvenProg.routeOffAt (LB := LBₘ) eₘ) jbAtₘ (fun _ => 0) (pcₘ, (𝕌ₘ), (TQ),
      (CoreVisit.armCR (𝕎𝕜ₘ) (𝕧₀ₘ) (𝕔𝕝ₘ) (𝕌ₘ)).row.ρ))
    (mWₘ : inst% ℕ)
    (bWₘ : inst% ℕ)
    (hpreₘ : inst% CoreWtPlaced (fibreDefs id (labelsRds 𝔚ₘ Kd.segment F x) ++ 𝔇ₘ x ++ restₘ) mWₘ (shapeCount
      (routeReaders X)
      (textLabelCount (routeTDatum X)) (ξ𝟙ₘ)) (M.blocks * (routeWordClasses X M hML hcol hrow).classes) (fun eₘ =>
      eₘ.2.2.2) (coreWtBF 𝔚ₘ Kd x posSₘ false) (coreWtBF 𝔚ₘ Kd x posSₘ true) (fun eₘ tᵦ =>
          match coreWtSplit (nb := M.blocks)
            (nC := (routeWordClasses X M hML hcol hrow).classes) tᵦ with
          | some (col, K') =>
              tabIdx (routeWordClasses X M hML hcol hrow) (Fintype.equivFin (Equiv.Perm (ClassVariant D DL DR C)))
              (Fintype.equivFin 𝔊ₘ) ((labelsFibreLenProgram 𝔚ₘ Kd.segment F).run x) (typedAddr eₘ.2.2.1.1 (stripLift 𝔗ₘ
              (𝔛ₘ).letterOf (PPₘ.run x) eₘ.2.2.1.1 eₘ.2.2.1.2 eₘ.2.1)) eₘ.2.2.1.2 eₘ.2.1 1 col K'
          | none => 0) (coreWtKeys sitesₘ ρ₀ₘ) bWₘ)
    (hLbₘ : inst% bWₘ + (coreWtKeys sitesₘ ρ₀ₘ).length * coreWtWidth mWₘ (M.blocks * (routeWordClasses X M hML hcol
      hrow).classes) ≤ Lb)
    (hb₀ₘ : inst% (fibreDefs id (labelsRds 𝔚ₘ Kd.segment F x)).length ≤ bWₘ)
    (hcountₘ : inst% shapeCount (routeReaders X) (textLabelCount (routeTDatum X)) (ξ𝟙ₘ) ≤ r)
    (vₘ : inst% ℕ → Fin r)
    (hvₘ : inst% ∀ j < shapeCount (routeReaders X) (textLabelCount (routeTDatum X)) (ξ𝟙ₘ), (vₘ j : ℕ) = j)
    (htabLtₘ : inst% ∀ eₘ ∈ coreWtKeys sitesₘ ρ₀ₘ, ∀ (col : Fin M.blocks) (K' : Fin (routeWordClasses X M hML hcol
      hrow).classes), tabIdx (routeWordClasses X M hML hcol hrow) (Fintype.equivFin (Equiv.Perm (ClassVariant D DL DR
      C))) (Fintype.equivFin 𝔊ₘ) ((labelsFibreLenProgram 𝔚ₘ Kd.segment F).run x) (typedAddr eₘ.2.2.1.1 (stripLift 𝔗ₘ
      (𝔛ₘ).letterOf (PPₘ.run x) eₘ.2.2.1.1 eₘ.2.2.1.2 eₘ.2.1)) eₘ.2.2.1.2 eₘ.2.1 1 col K' < bWₘ)
    {dcₘ : ℕ}
    (codeₘ : inst% (routeTDatum X).Perms ↪ Fin dcₘ)
    (hrcₘ : inst% ∀ a, routeReaders X a ≤ dcₘ)
    (CLₘ : inst% RecordCodeLegs (routeTDatum X) (routeTD_laws X (routeTyping X)) (routeTDatum X).slotWidth)
    (MLₘ : inst% MultLines M hsizeC)
    {farₘ dualLₘ : Fin (2 * (routeKeyData X (routeTyping X)).names.length) → Fin (2 * (routeKeyData X (routeTyping
      X)).names.length)}
    {nextPortₘ : Fin (2 * (routeKeyData X (routeTyping X)).names.length) → List (Fin (2 * (routeKeyData X (routeTyping
      X)).names.length)) → List (Fin (2 * (routeKeyData X (routeTyping X)).names.length))}
    {gateₘ : ∀ (a : Fin (2 * (routeKeyData X (routeTyping X)).names.length)) (Q : List (Fin (2 * (routeKeyData X
      (routeTyping X)).names.length))), SymPlGH.Evaluation.Odd.Record.Expr (𝔐ₘ).signature Q ([farₘ a] ++ (nextPortₘ a Q
      ++ [dualLₘ a]))}
    {couponOutLₘ : Equiv.Perm (ClassVariant D DL DR C) → Fin (𝔐ₘ).signature.coupons → (routeTDatum X).Perms → TSel
      (routeReaders X) → TSel (routeReaders X)}
    {goodₘ : Fin (2 * (routeKeyData X (routeTyping X)).names.length) → List (Fin (2 * (routeKeyData X (routeTyping
      X)).names.length)) → Prop}
    (couponLettersₘ : inst% ∀ ρ k g (tu : TSel (routeReaders X)), tu.letters = (𝔐ₘ).signature.input k → (couponOutLₘ
      ρ k g
      tu).letters = (𝔐ₘ).signature.output k)
    (hgRₘ : inst% ∀ a Q, readSlots (gateₘ a Q) = [])
    (hrowsₘ : inst% ∀ w tv st' lᵦ a bₘ w₁ Cc w₂, CoreReachedAt (𝕎𝕜ₘ) (𝔼𝕧ₘ) Dᵢ.leafL (routeWordClasses X M hML hcol
      hrow).classes (mirrorCarries (R0r) carries) (𝕡₀ₘ) (w, tv, st') → w.row.node = .comp (.table lᵦ a bₘ) (.tensor
      (.identity w₁) (.tensor Cc (.identity w₂))) → (routeStripL X) lᵦ = true → ∃ (Rw : 𝔯ₘ w) (Rc : 𝔯ₘ (stripChildOf
      (𝕎𝕜ₘ) w)) (E : Σ u vₘ, OExpr (𝔐ₘ).signature u vₘ) (ps' : List ℕ), 𝔖ₘ w Rw Rc ∧ CExpr.expandVars
        ((XKm)) (𝕎𝕜ₘ).ws
      (.comp (.table lᵦ a bₘ) (.tensor (.identity w₁) (.tensor Cc (.identity w₂)))) = some (E, ps') ∧ Rw.u = E.1 ∧ Rw.v
      = E.2.1 ∧ HEq Rw.eN E.2.2 ∧ ∀ z, (𝔻 x) z → Agrees (𝕎𝕜ₘ).code hrL Rw.eN (Rw.ℓ₀ z) (wordCoords (𝕎𝕜ₘ).ws
        ((XKm)) (pushSig
          (R0r).embedIdx (Dᵢ.routeWP (RLX) (𝐏𝐟 x)))
      (.comp (.table lᵦ a bₘ) (.tensor (.identity w₁) (.tensor Cc (.identity w₂))))) (oracleTurns Sh.hr
        ((fun a => decoAlg PT (DZ ((𝕫𝕔 x) a))) z) ((fun a => (OZR) ((𝕫𝕔 x) a)) z)
      (.comp (.table lᵦ a bₘ) (.tensor (.identity w₁) (.tensor Cc (.identity w₂)))) w.row.off))
    (hkeyₘ : inst% ∀ w tv st' f g, CoreReachedAt (𝕎𝕜ₘ) (𝔼𝕧ₘ) Dᵢ.leafL (routeWordClasses X M hML hcol hrow).classes
      (mirrorCarries (R0r) carries) (𝕡₀ₘ) (w, tv, st') → w.row.node = .comp f g → coreKind (LOCL) (routeStripL X)
      Dᵢ.leafL (.comp f g) = .strip → ∀ jb, jb = jbAtₘ (EvenProg.rootAt tv (.comp f g)) → jb.1 < (PPₘ.run x).length ∧
      TypesNode 𝔗ₘ (𝔛ₘ).letterOf (routeWordLabelStarts X st mkₘ PPₘ x) (routeWordTwists X Sₘ st x) (PPₘ.run x) jb.1
      (stripLift 𝔗ₘ (𝔛ₘ).letterOf (PPₘ.run x) jb.1 jb.2 w.row.ρ) ∧ TabNodeLines 𝔗ₘ (𝔛ₘ).letterOf (PPₘ.run x) (M := M)
      jb.1 ∧ TabNodeSorts 𝔗ₘ (𝔛ₘ).letterOf (routeWordLabelStarts X st mkₘ PPₘ x) (PPₘ.run x) jb.1 ∧ (∀ z, (𝔻 x) z → ∀
      col, M.leftOf (DecoSel.den (typedDecoProgram 𝔗ₘ (𝔛ₘ).letterOf (routeTypedLetter (routeKeyData X (routeTyping
      X)).names (routePerm X)) (PPₘ.run x)) (typedRd (routeTD X (routeTyping X)).lo (routeSlotTwistR X) (PPₘ.run x)
      (routeUntyped X (routeTyping X)) (routeUntyped_readerCount X (routeTyping X) _ _) (routeWordKappa X Sₘ st mkₘ PPₘ
      x) (𝔡ₘ x) (𝔭ₘ x) z) (.ref (typedAddr jb.1 (stripLift 𝔗ₘ (𝔛ₘ).letterOf (PPₘ.run x) jb.1 jb.2 w.row.ρ)) 1 jb.2)) col
      = 𝔰ₘ w z col) ∧ tabNodeLift (𝔗ₘ).σ (fun y => routeUntyped X (routeTyping X) ((routeTD X (routeTyping X)).lo y))
      (typedDecoProgram 𝔗ₘ (𝔛ₘ).letterOf (routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X))
      (PPₘ.run x)) (typedAddr jb.1 (stripLift 𝔗ₘ (𝔛ₘ).letterOf (PPₘ.run x) jb.1 jb.2 w.row.ρ)) jb.2 w.row.ρ =
      (CoreVisit.stripChild (𝕎𝕜ₘ) (CoreVisit.armCR (𝕎𝕜ₘ) w f g)).row.ρ)
    (hQₘ : inst% ∀ z J σ, (fun a => QZ ((𝕫𝕔 x) a)) z J σ → StripPairW (WkT).ws (routeStripL X) J (((fun a => decoAlg
      PT (DZ
      ((𝕫𝕔 x) a))) z).den σ))
    (Hn₀ₘ : inst% CoreNative (𝕎𝕜ₘ) (𝔼𝕧ₘ) (fun l c => (routeTL X).Reached M l c) ((𝔻 x)) (LOCL) (routeStripL X) Dᵢ.leafL
      (mirrorCarries (R0r) carries) op (fun ρ bₘ => ((𝔎ₘ).visibleClasses (routeReaders X) (routeTD_readerCount_lifted X
      (routeTyping X) _ _ (routePerm X)) M (routeTwist_laws X (routeTyping X)) 𝔱ₘ (routeWordTotalLines X M hML hcol
      hrow)).classOf ρ bₘ) 𝔰ₘ 𝔡𝔤ₘ (CoreVisit.armCR (𝕎𝕜ₘ) (𝕧₀ₘ) (𝕔𝕝ₘ) (𝕌ₘ)))
    (hW : inst% W = 𝔚ₘ)
    (hpreEq : inst% pre = fibreDefs id (labelsRds W Kd.segment F x) ++ 𝔇ₘ x ++ restₘ)
    (hidIdx : inst% idIdx = fun c => idIdxₘ (CExpr.mapSig (R0r).embedIdx c))
    (hwtIdx : inst% wtIdx = fun c => coreWtIdx (routeWordClasses X M hML hcol hrow) bWₘ mWₘ (M.blocks *
      (routeWordClasses X M
      hML hcol hrow).classes) (coreWtKeyOf sitesₘ) coreWtTOf (CExpr.mapSig (R0r).embedIdx c))
    (hrepB : inst% repB = fun K' => ((routeWordClasses X M hML hcol hrow).rep K').2)
    (hcls : inst% cls = (routeWordClasses X M hML hcol hrow).classOf)
    (hcolMap : inst% colMap = fun w => 𝔰ₘ (CoreVisit.mapSigWith (R0r).embedIdx (WkT) (𝕚ₘ) (𝕠ₘ) w))
    (hdg : inst% dg = fun w => 𝔡𝔤ₘ (CoreVisit.mapSigWith (R0r).embedIdx (WkT) (𝕚ₘ) (𝕠ₘ) w))
    : CoreLeafData (hsize := hsizeC) (Λ := ΛC) (val := valC) (n := (R0r).letters) (S := (R0r).signature) (H := HV)
      (readers := (R0r).readerCount) (d := (textLabelCount (routeTDatum X))) (mv := (TL).moveSel (R0r).readerCount
        (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X))) W F Kd (fun x => 𝔻 x) x pre
      (𝒱).classes (fun col z => (Ko.vR.comap (𝕫𝕔 x)).suppAt WL (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (routeReaders X)
        (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping
        X)) 𝔞 couponOutL hsizeC (textLabelCode (𝐂.datum 𝐟 𝐜)) hrd hrL 𝐗 (𝕎 x).ws (𝕎 x).wp (SelAlg.explicit (routeTDatum
        X)) (𝕆 x) (𝔸 x) (𝔻 x) col z) ovR blk :=
  routeCoreDtW
    (st := st) (p := p) (hpos := hpos) (TP := TP) (ss := ss) (rd := rd) (S := S) (hq₀ := hq₀) (hrd := hrd) (hrL := hrL)
    (M := M) (hML := hML) (hcol := hcol) (hrow := hrow) (op := op) (hop := hop) (couponOutL := couponOutL)
    (carries := carries) (closeL := closeL) (leafFlag := leafFlag) (I := I) (couponOut := couponOut) (cl := cl)
    (tr := tr) (trLabel := trLabel) (Bm := Bm) (Tr := Tr) (NT := NT) (states := states) (Dᵢ := Dᵢ) (coreL := coreL)
    (e₀f := e₀f) (psf := psf) (hEf := hEf) (laws₀ := laws₀) (hcount := hcount) (hfam := hfam) (hmal := hmal)
    (hcoK := hcoK) (hst := hst) (hc := hc) (htm := htm) (hsplit := hsplit) (hlifts := hlifts) (Xf := Xf)
    (hshapes := hshapes) (hcapR := hcapR) (hTin := hTin) (hanc := hanc) (hfree := hfree) (hd' := hd') (hcup := hcup)
    (couponLettersT := couponLettersT) (hcoT := hcoT) (hcoL := hcoL) (hA1 := hA1) (hact := hact) (htabU := htabU)
    (forcedT := forcedT) (lo := lo) (tp := tp) (tin := tin) (tout := tout) (capG := capG) (Q := Q) (natural := natural)
    (keeps := keeps) (htrans := htrans) (hroot := hroot) (hO := hO) (hQs := hQs) (hcore := hcore) (hsc := hsc)
    (hnat := hnat) (hunt := hunt) (hleaf := hleaf) (harity := harity) (WL := WL) (hsize := hsize) (lawsE := lawsE)
    (ME := ME) (hsizeE := hsizeE) (Λ := Λ) (instΛ := instΛ) (val := val) (Tb := Tb) (LB := LB) (Gl := Gl) (dE := dE)
    (act_e := act_e) (envInP := envInP) (letterP := letterP) (letter_run := letter_run) (codeE := codeE) (d₀ := d₀)
    (code₀ := code₀) (henv := henv) (h₀ := h₀) (islandTokProgram := islandTokProgram) (hisl := hisl) (topP := topP) (htop := htop)
    (couponLetters := couponLetters) (couponOutLM := couponOutLM) (hco := hco) (φK := φK) (hφ := hφ) (hexp := hexp)
    (r := r) (Kd := Kd) (Sh := Sh) (x := x) (Cx := Cx) (Ko := Ko) (hInLP := hInLP) (hξ := hξ) (l := l) (s := s) (t := t)
    (hclT := hclT) (β := β) (valsZ := valsZ) (KsZ := KsZ) (hB := hB) (hturns := hturns) (hOZ := hOZ) (hstL := hstL)
    (codesP := codesP) (hcodes := hcodes) (W := W) (F := F) (pre := pre) (blk := blk) (hpre := hpre) (Lb := Lb)
    (hLb := hLb) (Tab := Tab) (Rd := Rd) (hroot₀ := hroot₀) (houtP := houtP) (hinP := hinP) (hcR := hcR) (hTv := hTv)
    (hletv := hletv) (hZ := hZ) (hL := hL) (idIdx := idIdx) (wtIdx := wtIdx) (repB := repB) (cls := cls)
    (colMap := colMap) (dg := dg) (hreach := hreach) (hrefs := hrefs) (hfib := hfib) (hplace := hplace) (hlen := hlen)
    (hblk := hblk) (s₀ := s₀) (ovR := ovR) (hov := hov) (CLr := CLr) (hlabS := hlabS) (MLr := MLr) (QZ := QZ)
    (HPz := HPz) (hfitR := hfitR) (htop_t := htop_t) (hreadT := hreadT) (inL := inL) (hinL := hinL) (hxL := hxL)
    (hsvO := hsvO)
    (Hn := (routeCoreDtW_HnHW
      (st := st) (p := p) (hpos := hpos) (TP := TP) (ss := ss) (rd := rd) (S := S) (hrd := hrd) (hrL := hrL) (M := M)
      (hML := hML) (hcol := hcol) (hrow := hrow) (op := op) (hop := hop) (couponOutL := couponOutL) (carries := carries)
      (closeL := closeL) (leafFlag := leafFlag) (I := I) (couponOut := couponOut) (cl := cl) (tr := tr)
      (trLabel := trLabel) (Bm := Bm) (Tr := Tr) (NT := NT) (states := states) (Dᵢ := Dᵢ) (coreL := coreL) (e₀f := e₀f)
      (psf := psf) (hEf := hEf) (laws₀ := laws₀) (hcount := hcount) (hfam := hfam) (hmal := hmal) (hcoK := hcoK)
      (hst := hst) (hc := hc) (htm := htm) (hsplit := hsplit) (hlifts := hlifts) (Xf := Xf) (hshapes := hshapes)
      (hcapR := hcapR) (hTin := hTin) (hanc := hanc) (hfree := hfree) (hd' := hd') (hcup := hcup)
      (couponLettersT := couponLettersT) (hcoT := hcoT) (hcoL := hcoL) (hA1 := hA1) (hact := hact) (htabU := htabU)
      (forcedT := forcedT) (lo := lo) (tp := tp) (tin := tin) (tout := tout) (capG := capG) (Q := Q)
      (natural := natural) (keeps := keeps) (htrans := htrans) (hroot := hroot) (hO := hO) (hQs := hQs) (hcore := hcore)
      (hsc := hsc) (hnat := hnat) (hunt := hunt) (hleaf := hleaf) (harity := harity) (lawsE := lawsE) (ME := ME)
      (hsizeE := hsizeE) (Λ := Λ) (instΛ := instΛ) (val := val) (Tb := Tb) (LB := LB) (Gl := Gl) (dE := dE)
      (act_e := act_e) (envInP := envInP) (letterP := letterP) (letter_run := letter_run) (codeE := codeE) (d₀ := d₀)
      (code₀ := code₀) (islandTokProgram := islandTokProgram) (hisl := hisl) (couponLetters := couponLetters)
      (couponOutLM := couponOutLM) (hco := hco) (r := r) (Kd := Kd) (Sh := Sh) (x := x) (Cx := Cx) (Ko := Ko) (l := l)
      (s := s) (t := t) (hclT := hclT) (β := β) (hstL := hstL) (W := W) (F := F) (pre := pre) (Lb := Lb)
      (idIdx := idIdx) (wtIdx := wtIdx) (repB := repB) (cls := cls) (colMap := colMap) (dg := dg) (stPₘ := stPₘ)
      (cutsPₘ := cutsPₘ) (bₘ := bₘ) (NTPₘ := NTPₘ) (KDPₘ := KDPₘ) (Sₘ := Sₘ) (mkₘ := mkₘ) (letterCupₘ := letterCupₘ)
      (PPₘ := PPₘ) (MKPₘ := MKPₘ) (WPₘ := WPₘ) (hpos₀ₘ := hpos₀ₘ) (hMKₘ := hMKₘ) (hWPₘ := hWPₘ) (hrSₘ := hrSₘ)
      (hrGₘ := hrGₘ) (dfltₘ := dfltₘ) (e₀ₘ := e₀ₘ) (psₘ := psₘ) (hEₘ := hEₘ) (hstₘ := hstₘ) (hcutsPₘ := hcutsPₘ)
      (hbₘ := hbₘ) (hpvΓₘ := hpvΓₘ) (restₘ := restₘ) (posSₘ := posSₘ) (idIdxₘ := idIdxₘ) (identLtₘ := identLtₘ)
      (identOₘ := identOₘ) (sitesₘ := sitesₘ) (ρ₀ₘ := ρ₀ₘ) (lawsEₘ := lawsEₘ) (MEₘ := MEₘ) (hsizeEₘ := hsizeEₘ)
      (ΛEₘ := ΛEₘ) (valEₘ := valEₘ) (Tbₘ := Tbₘ) (LBₘ := LBₘ) (Glₘ := Glₘ) (dEₘ := dEₘ) (actEₘ := actEₘ) (XEₘ := XEₘ)
      (letterPₘ := letterPₘ) (letter_runₘ := letter_runₘ) (codeEₘ := codeEₘ) (d₀ₘ := d₀ₘ) (code₀ₘ := code₀ₘ)
      (cₘ := (CExpr.mapSig (R0r).embedIdx (𝐜𝐟 x))) (hcₘ := rfl) (P₀ₘ := P₀ₘ) (yEₘ := yEₘ) (TEₘ := TEₘ) (bEₘ := bEₘ)
      (eₘ := eₘ) (heₘ := heₘ) (pcₘ := pcₘ) (wUₘ := wUₘ) (hUₘ := hUₘ) (jbAtₘ := jbAtₘ) (hsitesₘ := hsitesₘ) (mWₘ := mWₘ)
      (bWₘ := bWₘ) (hpreₘ := hpreₘ) (hLbₘ := hLbₘ) (hb₀ₘ := hb₀ₘ) (hcountₘ := hcountₘ) (vₘ := vₘ) (hvₘ := hvₘ)
      (htabLtₘ := htabLtₘ) (dcₘ := dcₘ) (codeₘ := codeₘ) (hrcₘ := hrcₘ) (CLₘ := CLₘ) (MLₘ := MLₘ) (farₘ := farₘ)
      (dualLₘ := dualLₘ) (nextPortₘ := nextPortₘ) (gateₘ := gateₘ) (couponOutLₘ := couponOutLₘ) (goodₘ := goodₘ)
      (couponLettersₘ := couponLettersₘ) (hgRₘ := hgRₘ) (hr₁ₘ := hrL)
      (Xdₘ := ((XKm)))
      (wpₘ := (pushSig (R0r).embedIdx (Dᵢ.routeWP (RLX) (𝐏𝐟 x)))) (hXdₘ := rfl) (hwpₘ := rfl)
      (R''ₘ := (RTr)) (hrTₘ := Sh.hr)
      (AZₘ := (fun a => decoAlg PT (DZ ((𝕫𝕔 x) a)))) (OZₘ := (fun a => (OZR) ((𝕫𝕔 x) a))) (hrowsₘ := hrowsₘ)
      (hkeyₘ := hkeyₘ) (Qₘ := (fun a => QZ ((𝕫𝕔 x) a))) (hQₘ := hQₘ) (hfitR := hfitR)
      (hswV := (stripWords_coreReachedAt_armCR (stripL := routeStripL X) (fun l h => Dᵢ.strip_disj l
        (by rw [hstL]; exact h))
      (WkT) (EvT) (routeWordClasses X M hML hcol hrow).classes carries (CoreVisit.ofRow (WkT) (Ko.vR.comap (𝕫𝕔 x)))
      (TQ) β (by have h := Ko.hcoreK; simp only [hstL, hclT] at h; exact h)
      (by have h := Ko.hpw; simp only [hstL, hclT] at h; exact h)))
      (Hn₀ₘ := Hn₀ₘ) (hW := hW) (hpreEq := hpreEq) (hidIdx := hidIdx) (hwtIdx := hwtIdx) (hrepB := hrepB) (hcls := hcls)
      (hcolMap := hcolMap) (hdg := hdg)).1)
    (HW := (routeCoreDtW_HnHW
      (st := st) (p := p) (hpos := hpos) (TP := TP) (ss := ss) (rd := rd) (S := S) (hrd := hrd) (hrL := hrL) (M := M)
      (hML := hML) (hcol := hcol) (hrow := hrow) (op := op) (hop := hop) (couponOutL := couponOutL) (carries := carries)
      (closeL := closeL) (leafFlag := leafFlag) (I := I) (couponOut := couponOut) (cl := cl) (tr := tr)
      (trLabel := trLabel) (Bm := Bm) (Tr := Tr) (NT := NT) (states := states) (Dᵢ := Dᵢ) (coreL := coreL) (e₀f := e₀f)
      (psf := psf) (hEf := hEf) (laws₀ := laws₀) (hcount := hcount) (hfam := hfam) (hmal := hmal) (hcoK := hcoK)
      (hst := hst) (hc := hc) (htm := htm) (hsplit := hsplit) (hlifts := hlifts) (Xf := Xf) (hshapes := hshapes)
      (hcapR := hcapR) (hTin := hTin) (hanc := hanc) (hfree := hfree) (hd' := hd') (hcup := hcup)
      (couponLettersT := couponLettersT) (hcoT := hcoT) (hcoL := hcoL) (hA1 := hA1) (hact := hact) (htabU := htabU)
      (forcedT := forcedT) (lo := lo) (tp := tp) (tin := tin) (tout := tout) (capG := capG) (Q := Q)
      (natural := natural) (keeps := keeps) (htrans := htrans) (hroot := hroot) (hO := hO) (hQs := hQs) (hcore := hcore)
      (hsc := hsc) (hnat := hnat) (hunt := hunt) (hleaf := hleaf) (harity := harity) (lawsE := lawsE) (ME := ME)
      (hsizeE := hsizeE) (Λ := Λ) (instΛ := instΛ) (val := val) (Tb := Tb) (LB := LB) (Gl := Gl) (dE := dE)
      (act_e := act_e) (envInP := envInP) (letterP := letterP) (letter_run := letter_run) (codeE := codeE) (d₀ := d₀)
      (code₀ := code₀) (islandTokProgram := islandTokProgram) (hisl := hisl) (couponLetters := couponLetters)
      (couponOutLM := couponOutLM) (hco := hco) (r := r) (Kd := Kd) (Sh := Sh) (x := x) (Cx := Cx) (Ko := Ko) (l := l)
      (s := s) (t := t) (hclT := hclT) (β := β) (hstL := hstL) (W := W) (F := F) (pre := pre) (Lb := Lb)
      (idIdx := idIdx) (wtIdx := wtIdx) (repB := repB) (cls := cls) (colMap := colMap) (dg := dg) (stPₘ := stPₘ)
      (cutsPₘ := cutsPₘ) (bₘ := bₘ) (NTPₘ := NTPₘ) (KDPₘ := KDPₘ) (Sₘ := Sₘ) (mkₘ := mkₘ) (letterCupₘ := letterCupₘ)
      (PPₘ := PPₘ) (MKPₘ := MKPₘ) (WPₘ := WPₘ) (hpos₀ₘ := hpos₀ₘ) (hMKₘ := hMKₘ) (hWPₘ := hWPₘ) (hrSₘ := hrSₘ)
      (hrGₘ := hrGₘ) (dfltₘ := dfltₘ) (e₀ₘ := e₀ₘ) (psₘ := psₘ) (hEₘ := hEₘ) (hstₘ := hstₘ) (hcutsPₘ := hcutsPₘ)
      (hbₘ := hbₘ) (hpvΓₘ := hpvΓₘ) (restₘ := restₘ) (posSₘ := posSₘ) (idIdxₘ := idIdxₘ) (identLtₘ := identLtₘ)
      (identOₘ := identOₘ) (sitesₘ := sitesₘ) (ρ₀ₘ := ρ₀ₘ) (lawsEₘ := lawsEₘ) (MEₘ := MEₘ) (hsizeEₘ := hsizeEₘ)
      (ΛEₘ := ΛEₘ) (valEₘ := valEₘ) (Tbₘ := Tbₘ) (LBₘ := LBₘ) (Glₘ := Glₘ) (dEₘ := dEₘ) (actEₘ := actEₘ) (XEₘ := XEₘ)
      (letterPₘ := letterPₘ) (letter_runₘ := letter_runₘ) (codeEₘ := codeEₘ) (d₀ₘ := d₀ₘ) (code₀ₘ := code₀ₘ)
      (cₘ := (CExpr.mapSig (R0r).embedIdx (𝐜𝐟 x))) (hcₘ := rfl) (P₀ₘ := P₀ₘ) (yEₘ := yEₘ) (TEₘ := TEₘ) (bEₘ := bEₘ)
      (eₘ := eₘ) (heₘ := heₘ) (pcₘ := pcₘ) (wUₘ := wUₘ) (hUₘ := hUₘ) (jbAtₘ := jbAtₘ) (hsitesₘ := hsitesₘ) (mWₘ := mWₘ)
      (bWₘ := bWₘ) (hpreₘ := hpreₘ) (hLbₘ := hLbₘ) (hb₀ₘ := hb₀ₘ) (hcountₘ := hcountₘ) (vₘ := vₘ) (hvₘ := hvₘ)
      (htabLtₘ := htabLtₘ) (dcₘ := dcₘ) (codeₘ := codeₘ) (hrcₘ := hrcₘ) (CLₘ := CLₘ) (MLₘ := MLₘ) (farₘ := farₘ)
      (dualLₘ := dualLₘ) (nextPortₘ := nextPortₘ) (gateₘ := gateₘ) (couponOutLₘ := couponOutLₘ) (goodₘ := goodₘ)
      (couponLettersₘ := couponLettersₘ) (hgRₘ := hgRₘ) (hr₁ₘ := hrL)
      (Xdₘ := ((XKm)))
      (wpₘ := (pushSig (R0r).embedIdx (Dᵢ.routeWP (RLX) (𝐏𝐟 x)))) (hXdₘ := rfl) (hwpₘ := rfl)
      (R''ₘ := (RTr)) (hrTₘ := Sh.hr)
      (AZₘ := (fun a => decoAlg PT (DZ ((𝕫𝕔 x) a)))) (OZₘ := (fun a => (OZR) ((𝕫𝕔 x) a))) (hrowsₘ := hrowsₘ)
      (hkeyₘ := hkeyₘ) (Qₘ := (fun a => QZ ((𝕫𝕔 x) a))) (hQₘ := hQₘ) (hfitR := hfitR)
      (hswV := (stripWords_coreReachedAt_armCR (stripL := routeStripL X) (fun l h => Dᵢ.strip_disj l
        (by rw [hstL]; exact h))
      (WkT) (EvT) (routeWordClasses X M hML hcol hrow).classes carries (CoreVisit.ofRow (WkT) (Ko.vR.comap (𝕫𝕔 x)))
      (TQ) β (by have h := Ko.hcoreK; simp only [hstL, hclT] at h; exact h)
      (by have h := Ko.hpw; simp only [hstL, hclT] at h; exact h)))
      (Hn₀ₘ := Hn₀ₘ) (hW := hW) (hpreEq := hpreEq) (hidIdx := hidIdx) (hwtIdx := hwtIdx) (hrepB := hrepB) (hcls := hcls)
      (hcolMap := hcolMap) (hdg := hdg)).2)

end CoreDtWHnHW

end Route

end SymPlGH.Record.Direct
