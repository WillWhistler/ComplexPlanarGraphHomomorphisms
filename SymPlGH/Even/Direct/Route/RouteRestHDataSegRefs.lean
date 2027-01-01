module

public import SymPlGH.Even.Direct.Route.RouteRestHDataSegHyps
public import SymPlGH.Even.Direct.Route.Notation
public import SymPlGH.Even.Direct.RouteCore.Notation

/-!
# The references of the segment of a visited island core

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

end Route

end SymPlGH.Record.Direct
