module

public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessOpenInSharedA

/-!
# The rest of the remaining inputs at an entry of the route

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

theorem RouteWitnessOpenInSharedRest.env_pair_of_fst {A B D : Type} (e : ((A × DecoProgram) × B) × D)
    {x : A} {p : DecoProgram} {y : B} (h : e.1 = ((x, p), y)) :
    ∃ (P₀ : DecoProgram) (b : D), e = (((x, P₀), y), b) ∧ eraseDecorated P₀ = eraseDecorated p :=
  ⟨p, e.2, Prod.ext h rfl, rfl⟩
open RouteWitnessOpenInSharedRest

/-- **The directions of the bent strips at an entry of the route** (Lemma 14.36): `routeDirP` at the tables of the
ledger, the leg programs of the entry, the move of the relifting algebra (`moveRtProgram`), the transport label, the
codes of the tuples, the probe tables with their gates and identities, a default slot and the codes of the
probes among the labels of the fold. -/
def routeWitnessDirP {Γ : Type} [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] {k : ℕ}
    {val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ} (LT : RouteEntryLedgerTables X Γ k val) {d₀' : ℕ}
    (code₀' : inst% ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).Perms ↪ Fin d₀')
    (O : inst% RouteEntryLedgerOpen X d Cp finite LT.env code₀' Γ k val LT) :=
  fun c => routeDirP LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))
    (textLabelCount (routeTDatum X)) TT (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm
    X)) 𝐮𝐧 𝐡𝐮𝐧 𝔞 O.legLeafRP O.legLeafOP O.legIslandColProgram (routeIslandTokP X code₀') (routeCarry X) (InputBits D)
    (routeEnvIn X d Cp finite LT.env) 𝐗 (routeNTPrograms X).readLetter (readLetter_run_route X (routeNTPrograms X))
    (textLabelCode (routeTDatum X)) code₀' (moveRtProgram TT (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X)
    _ _ (routePerm X)) 𝐮𝐧 𝐡𝐮𝐧 𝔞) O.legCw O.legEw (routeTable X (routeTyping X)).transportLabel (routeWordCodesProgram X
    ((liftKindsProgram (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd
    (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))) ((routeDatumAt X (routeTyping
    X)).routeExpansion (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routeRail X)
    (routeTableSide X).table) ((routeNTPrograms X).readLetter) (readLetter_run_route X (routeNTPrograms X))).comp
    (envTokensWordsProgram (routeEnvIn X d Cp finite LT.env)))) LT.Pt LT.clP LT.trProgram (routeGateEPT X
    (EvenProg.scalarLedgerOps Γ k) LT.Pt) (routeIdEPT X (EvenProg.scalarLedgerOps Γ k) LT.Pt) O.s₀ (routeGateWBT X
    (EvenProg.scalarLedgerOps Γ k) LT.Pt) (routeIdWBT X (EvenProg.scalarLedgerOps Γ k) LT.Pt) (Fin.castLE
    ((Nat.succ_le_succ (Nat.le_add_right _ _)).trans (routeFoldR_extra X (routeWitnessNP X d Cp finite LT.Pt)))) c

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- The rest of the remaining inputs at an entry of the route, at the labels of the word offsets and the directions
of the route. -/
abbrev RouteWitnessRestR {Γ : Type} [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] {k : ℕ}
    {val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ} (LT : RouteEntryLedgerTables X Γ k val) {d₀' : ℕ}
    (code₀' : inst% ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).Perms ↪ Fin d₀')
    (O : inst% RouteEntryLedgerOpen X d Cp finite LT.env code₀' Γ k val LT)
    (TSg : inst% RouteWitnessTSgR X d Cp finite LT code₀' O) : Type 1 :=
  (attach_walk% routeWitnessOpenIn_hE routeWitnessOpenIn_dom
      (RouteWitnessOpenRestAt X (st := (fun x => respellState ((routeDesignAt X d Cp
      finite).replay.run x).1)) (p := (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)) (hpos :=
      routeReaders_pos X (routeML X)) (TP := fun _ => letterSrcTablePieces (transportLabel := (routeTable X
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
      (routeIslandKinds X)) (leafFlag := fun l => (LT.env).leafFlagP.run l) (I := (routeCouponImage
      (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite) (routeDatum_rangeSection X
      (routeTyping X)) (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ => rfl))) (couponOut :=
      kindCouponOut (routeTDatum X) (routeTD_readerCount_pos X (routeML X))) (cl := stateCl (routeTD X (routeTyping
      X)) (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X)) (tr := stateTrT (routeKeyData X
      (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X)) (trLabel := (routeTable X
      (routeTyping X)).transportLabel) (Bm := routeTwist X (routeTyping X)) (Tr := routeTable X (routeTyping X)) (NT
      := (routeTableSide X).NT) (states := {p' | ∃ x, p' = respellState ((routeDesignAt X d Cp finite).replay.run
      x).1}) (Dᵢ := routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X)
      (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)) (coreL := fun l => decide
      (l ≠ (routeTable X (routeTyping X)).transportLabel)) (e₀f := fun x => (routeEnv_closed X d Cp finite x).choose)
      (psf := fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (hEf := fun x => (routeEnv_closed X d Cp
      finite x).choose_spec.choose_spec) (laws₀ := route_laws₀ X) (hcount := (routeTD_readerCount_pos X (routeML X)))
      (hfam := (routeLabelledOp_exists X Cp finite (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine
      X) (routeML_col X) (textLabelCode (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum
      X))).choose_spec.snd.2) (hmal := (routeLabelledOp_exists X Cp finite (routeTD_couponsMem X (routeTyping X))
      (routeML X) (routeML_isLine X) (routeML_col X) (textLabelCode (routeTDatum X)) (readerCount_le_textLabelCount
      (routeTDatum X))).choose_spec.snd.1) (hcoK := by kernel_refl) (hst := routeFamStates_env X d Cp finite) (hc :=
          @routeEnv_hc _ _ _ _ _ _ _ _ _ _ _ _ X _ _ d _ _ _ Cp finite) (htm :=
              by kernel_exact (routeWitnessOpen_htm X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
      (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping
      X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping
      X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS
      X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed X d Cp finite x).choose) (fun x =>
      (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp finite
      x).choose_spec.choose_spec))) (hsplit :=
          by kernel_exact (routeWitnessOpen_hsplit X (fun x => ((routeDesignAt X d Cp
      finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel :=
      (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable
      X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp
      finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite))) (hlifts :=
          by kernel_exact (routeWitnessOpen_hlifts X (fun
      x => ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ =>
      letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf
      (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne)
      (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp
      finite) (fun x => (routeEnv_closed X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite
      x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose_spec))) (Xf := fun _ =>
      routeExtraction X) (hshapes := by kernel_exact (route_shapes_at X d Cp finite)) (hcapR := fun ξ _ _ r _ =>
          routeCapsRead X
      ((routeDesignAt X d Cp finite).replay.run ξ).1 r) (hTin := fun ξ => routeInputUnitG X _ (routeFinal_terminal X d
      Cp finite ξ) (routeFinal_probes X d Cp finite ξ) (routeFinal_typed X d Cp finite ξ) (routeFinal_ownerLabels X d
      Cp finite ξ) (routeFinal_labelComponents X d Cp finite ξ)) (hanc := routeWitnessOpen_hanc) (hfree := fun {_} hT
        typed {_} hv {_} hr => anchorEnd_of_freeEnd_route X hT typed hv hr) (hd' := (routeTD X (routeTyping
            X)).lo_dual_datum (f
      := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) (hcup := fun ρ a =>
      routeTypedCoupon_cup_lo (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite) ρ a)
      (couponLettersT := kindCouponOut_letters (routeTDatum X) (routeTD_readerCount_pos X (routeML X))) (hcoT :=
      couponOutLOf_spec _ _ _ _ _ _ _ (routeUntyped_lo X (routeTyping X) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routePerm X)) (kindCouponOut_letters (routeTDatum X)
      (routeTD_readerCount_pos X (routeML X)))) (hcoL := routeCouponLetters X (routeTD_readerCount_pos X (routeML X)))
      (hA1 := (routeTwist_laws X (routeTyping X)).one) (hact := fun g => by kernel_exact ((copySlotConj_one (routeSort
      X) (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X)) g))) (htabU :=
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
      i fb hpw => routeTransportNodeT X _ rfl _ _ a b e he ρ hU i fb hpw) (hroot := routeOpen_hroot X (st := (fun x =>
      respellState ((routeDesignAt X d Cp finite).replay.run x).1)) (p := (fun x => ((routeDesignAt X d Cp
      finite).replay.run x).1)) (hpos := routeReaders_pos X (routeML X)) (TP := fun _ => letterSrcTablePieces
      (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X
      (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (ss := routeEnvSs X
      d Cp finite) (rd := routeEnvRd X d Cp finite) (S := routeEnvS X d Cp finite) (hrd :=
      readerCount_le_textLabelCount (routeTDatum X)) (hrL := routeReaders_le_textLabelCount X) (M := routeML X)
      (carries := routeCarry X) (e₀f := fun x => (routeEnv_closed X d Cp finite x).choose) (psf := fun x =>
      (routeEnv_closed X d Cp finite x).choose_spec.choose) (hEf := fun x => (routeEnv_closed X d Cp finite
      x).choose_spec.choose_spec) (hcount := (routeTD_readerCount_pos X (routeML X))) (hst := routeFamStates_env X d
      Cp finite) (hc := @routeEnv_hc _ _ _ _ _ _ _ _ _ _ _ _ X _ _ d _ _ _ Cp finite) (htm :=
          by kernel_exact (routeWitnessOpen_htm X (fun x => ((routeDesignAt X d Cp
      finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel :=
      (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable
      X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp
      finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed X d Cp finite
      x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp
      finite x).choose_spec.choose_spec))) (hsplit :=
          by kernel_exact (routeWitnessOpen_hsplit X (fun x => ((routeDesignAt X d Cp
      finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel :=
      (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable
      X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp
      finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite))) (hlifts :=
          by kernel_exact (routeWitnessOpen_hlifts X (fun
      x => ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ =>
      letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf
      (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne)
      (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp
      finite) (fun x => (routeEnv_closed X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite
      x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose_spec))) (Xf := fun _ =>
      routeExtraction X) (hshapes := by kernel_exact (route_shapes_at X d Cp finite)) (hcapR := fun ξ _ _ r _ =>
          routeCapsRead X
      ((routeDesignAt X d Cp finite).replay.run ξ).1 r) (hTin := fun ξ => routeInputUnitG X _ (routeFinal_terminal X d
      Cp finite ξ) (routeFinal_probes X d Cp finite ξ) (routeFinal_typed X d Cp finite ξ) (routeFinal_ownerLabels X d
      Cp finite ξ) (routeFinal_labelComponents X d Cp finite ξ)) (hanc := routeWitnessOpen_hanc) (hfree := fun {_} hT
        typed {_} hv {_} hr => anchorEnd_of_freeEnd_route X hT typed hv hr) (tp := stateTpT (routeTD X (routeTyping X))
      (routeCouponsAt X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X (routeTyping
      X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (RouteCurTD X) (routeM₀ X)) (Q :=
      RouteTransportQ X) (natural := natural_stateTpT (routeTD X
        (routeTyping X)) (routeCouponsAt X (routeTyping X))
      (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X (routeTyping X)) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (fun x hx M
      => routeTD_natural_stateTp X (routeTyping X) (routeTD_rangeSection X (routeTyping X)) (routeTD_laws X
      (routeTyping X)) (routeM₀_mem X) x hx M))) (hO :=
      routeWitnessOpen_hO X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X))
      (fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf :=
      routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide
      X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite)
      (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed X d Cp finite x).choose) (fun x =>
      (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp finite
      x).choose_spec.choose_spec)) (hQs := routeWitnessOpen_hQs X (fun x => ((routeDesignAt X d Cp finite).replay.run
      x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X
      (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
      (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp
      finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed X d Cp finite
      x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp
      finite x).choose_spec.choose_spec) (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X)
      (routeML_lineOld X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d
      Cp finite x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite))
      (routeIslandCReplayOld_stripL X)) (hcore := fun ξ => routeEntry_coreTablesIn X (routeFinal_terminal X d Cp
      finite ξ) (route_shapes_at X d Cp finite ξ) _ _) (hsc := fun _ h => routeStripL_ne_transport X h) (hnat := fun _
      => routeLeaf_hnat (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
      X).K.K) (routePerm X) (routeTD_laws X (routeTyping X)) (routeDatumAt X (routeTyping X)) (routeTwist X
      (routeTyping X)) (routeRail X) (routeTableSide X).table (tablePerm_dual D DL DR C X.fixed X.finite)
      (routeTwist_laws X (routeTyping X)).one (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X
      (routeTyping X)) (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld
      X) (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).forced _) (hunt := fun _
      => routeLeaf_hunt (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
      X).K.K) (routePerm X) (routeDatumAt X (routeTyping X)) (routeRail X) (routeTableSide X).table (tablePerm_dual D
      DL DR C X.fixed X.finite) (routeTableSide_untwisted X) _) (hleaf := routeWitnessOpen_hleaf X (fun x =>
      ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces
      (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X
      (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp
      finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (routeEnv_hc X d
      Cp finite)) (harity := fun x => textBlockArity_of_expand _ _ _ _ _ _ _ _ (respellState ((routeDesignAt X d Cp
      finite).replay.run x).1) (routeEnv_hexp X d Cp finite x) ((routeEnv_closed X d Cp finite
      x).choose_spec.choose_spec)) (WL := routeWL X) (hsize := routeML_size_pos X) (lawsE := (LT.env).lawsE) (ME :=
      (LT.env).ME) (hsizeE := (LT.env).hsizeE) (Λ := (LT.env).Λ) (instΛ := (LT.env).instΛ) (val := (LT.env).val) (Tb
      := (LT.env).Tb) (LB := (LT.env).LB) (Gl := (LT.env).Gl) (dE := textLabelCount (routeTDatum X)) (act_e :=
      copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X))) (envInP
      := routeEnvIn X d Cp finite (LT.env)) (letterP := (routeNTPrograms X).readLetter) (letter_run :=
      readLetter_run_route X (routeNTPrograms X)) (codeE := textLabelCode (routeTDatum X)) (d₀ := d₀') (code₀ :=
      code₀') (henv := fun x => by kernel_exact (env_pair_of_fst
        ((routeEnvIn X d Cp finite LT.env).run (x, [])) (routeEnvIn_fst X d Cp finite LT.env x []))) (h₀
        := fun _
      => by kernel_refl) (islandTokProgram := routeIslandTokP X code₀') (hisl := routeIslandTokP_tokens X code₀') (topP :=
          routeFItopP
      X ((liftKindsProgram (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd
      (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))) ((routeDatumAt X (routeTyping
      X)).routeExpansion (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routeRail X)
      (routeTableSide X).table) ((routeNTPrograms X).readLetter) (readLetter_run_route X (routeNTPrograms X))).comp
      (envTokensWordsProgram (routeEnvIn X d Cp finite (LT.env)))) (LT.env).Tb (LT.env).LB (LT.env).Gl (routeEnvIn X d Cp
      finite (LT.env)) ((routeNTPrograms X).readLetter) (readLetter_run_route X (routeNTPrograms X)) code₀') (htop :=
          fun x a => by
          letI := (LT.env).instΛ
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
              (routeIslandKinds X)) (leafFlag := fun l => (LT.env).leafFlagP.run l) (I := (routeCouponImage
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
                (routeML X))) (hA1 := (routeTwist_laws X (routeTyping X)).one) (hact := fun g => by kernel_exact
      ((copySlotConj_one (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X)) g)))
      (htabU := routeTableSide_untwisted X) (forcedT := fun l _ u v e he ρ hU =>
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
                  routeFamStates_env X d Cp finite) (hc := @routeEnv_hc _ _ _ _ _ _ _ _ _ _ _ _ X _ _ d _ _ _ Cp
                      finite) (htm := by kernel_exact (routeWitnessOpen_htm X
                    (fun x =>
                  ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ =>
                  letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf :=
                    routeCoreOf
                  (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide
                    X).NT.listOne)
                  (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env
                    X d Cp
                  finite) (fun x => (routeEnv_closed X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite
                  x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose_spec)))
                    (hsplit :=
                        by kernel_exact (routeWitnessOpen_hsplit X (fun x => ((routeDesignAt X d Cp finite).replay.run
                            x).1)
                    (routeReaders_pos X
                  (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping
                    X)).transportLabel)
                  (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
                  (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp
                  finite) (routeFamStates_env X d Cp finite))) (hlifts :=
                      by kernel_exact (routeWitnessOpen_hlifts X (fun x =>
                    ((routeDesignAt X
                  d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces
                    (transportLabel
                  := (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping
                    X))
                  (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite)
                  (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x =>
                  (routeEnv_closed X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite
                    x).choose_spec.choose)
                  (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose_spec))) (Xf := fun _ =>
                    routeExtraction X)
                  (hshapes := by kernel_exact (route_shapes_at X d Cp finite)) (hcapR := fun ξ _ _ r _ => routeCapsRead
                      X ((routeDesignAt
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
            kernel_exact (textBlockArity_of_expand (routeTD X (routeTyping X)) (routeDatumAt X (routeTyping X))
              (routePerm X) (routeTD_laws X (routeTyping X)) (le_refl _) ((routeDatumAt X (routeTyping
                  X)).routeExpansion (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) (EvenDatumCore.routeWordsC (routeCutsOf
      X)) ((routeDatumAt X (routeTyping X)).routeCC (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeTable X (routeTyping X)) (routeRail X) (routeTableSide X).table
  (routeTableSide X).NT (routeCutsOf X))
              (respellState ((routeDesignAt X d Cp finite).replay.run x).1) (routeEnv_hexp X d Cp finite x)
              ((routeEnv_closed X d Cp finite x).choose_spec.choose_spec)))
            (KDP := ((liftKindsProgram (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters
              X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))) ((routeDatumAt X
              (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
                (routeRail
              X) (routeTableSide X).table) ((routeNTPrograms X).readLetter) (readLetter_run_route X (routeNTPrograms
                X))).comp
              (envTokensWordsProgram (routeEnvIn X d Cp finite (LT.env)))))
            (Tb := (LT.env).Tb)
            (LB := (LT.env).LB)
            (Gl := (LT.env).Gl)
            (envInP := routeEnvIn X d Cp finite (LT.env))
            (letterP := (routeNTPrograms
              X).readLetter)
            (letter_run := readLetter_run_route X (routeNTPrograms X))
            (code₀ := code₀')
          · exact envKindsP_run (fun x =>
              (by letI := (LT.env).instΛ; kernel_exact routeEnvIn_walks X d Cp finite (LT.env) x []))
                ((routeNTPrograms X).readLetter) (readLetter_run_route X (routeNTPrograms X))
          · intro _ _
            kernel_refl
          · intro x y
            letI := (LT.env).instΛ
            kernel_exact routeEnvIn_walks X d Cp finite (LT.env) x y
          · intro _
            kernel_refl
          · intro _
            kernel_refl) (frameP := (textFrameP (routeTD_laws X (routeTyping X))
      (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
      (routePerm X) (routeDatumAt X (routeTyping X))) (routeML X) ((routeDatumAt X (routeTyping X)).routeExpansion
      (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table)
      ((routeNTPrograms X).readLetter) (readLetter_run_route X (routeNTPrograms X)) (le_refl _) (routeMat
      (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
      (routeTwist X (routeTyping X)) (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X))
      ⟨0, routeTD_slotWidth_pos X (routeML X)⟩ ((routeLabelledOp_exists X Cp finite (routeTD_couponsMem X (routeTyping
      X)) (routeML X) (routeML_isLine X) (routeML_col X) (textLabelCode (routeTDatum X))
      (readerCount_le_textLabelCount (routeTDatum X))).choose)).comp (envTokensWordsProgram (routeEnvIn X d Cp finite
      (LT.env)))) (domFor := fun x => routeD_frameFor_env (fun x => ⟨_, _, Prod.ext (routeEnvIn_fst X d Cp finite
      (LT.env) x []) rfl, by kernel_refl⟩) _ (fun ξ => rwD_frameFor (routeTD X (routeTyping X)) (rangeSection
      (routeLetters X).K)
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
      X))).choose_spec.snd.2) (routeML_isLine X) (routeML_col X))) x) (couponLetters := routeCouponLetters X
      (routeTD_readerCount_pos X (routeML X))) (couponOutLM := mirrorExt (routeRd X) (couponOutLOf (routeLiftedU
      (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X)
      (routeDatumAt X (routeTyping X))) (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm
      X)) (routeUntyped X (routeTyping X)) (fun b => (routeUntyped_readerCount X (routeTyping X) (rangeSection
      (routeLetters X).K) (starRingEnd (routeLetters X).K.K) b).symm) (routeCouponImage (routeTypedCouponsOf X
      (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite) (routeDatum_rangeSection X (routeTyping X))
      (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ => rfl)) (kindCouponOut (routeTDatum X)
      (routeTD_readerCount_pos X (routeML X))))) (hco := fun ρ k g tu => mirrorExt_embedIdx (routeRd X) _ ρ k g tu)
      (φK := RingHom.id _) (hφ := fun _ => rfl) (hexp := routeEnv_hexp X d Cp finite) (nP := routeWitnessNP X d Cp
      finite LT.Pt) (ΛL := ScalarLedger Γ k) (stP := routeTextStProgram X d Cp finite) (cutsP := routeCutsP X d Cp finite)
      (NTP := routeNTPrograms X) (SP := routeTextS X d Cp finite) (mk := routeFamMk X (fun x => ((routeDesignAt X d
      Cp finite).replay.run x).1)) (letterCup := routeLetterCup X) (PP := routeTextPP X d Cp finite LT.env) (MKP :=
      routeTypingMarksFamilyProgram (routeNTPrograms X) (routeEnvQ X) (routeEx X) (routeNTPrograms X).readLetter
      (readLetter_run_route X (routeNTPrograms X)) (routeEnvO X) (routeEnvLegsRP X) (routeEnvNslProgram X) (routeEnvTtProgram X)
      (routeEnvTbProgram X) (routeNTPrograms X).listOne (InputBits D) (routeEnvStProgram X d Cp finite) (routeEnvCE X d Cp
      finite).1 (routeEnvCE X d Cp finite).2) (WP := routeTextWP X d Cp finite) (hpos₀ := routeReaders_pos X (routeML
      X)) (hMK := routeEnv_hMK X d Cp finite) (hWP := routeTextWP_run X d Cp finite) (KDP := (liftKindsProgram
      (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
      (routePerm X) (routeDatumAt X (routeTyping X))) ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection
      (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) ((routeNTPrograms
      X).readLetter) (readLetter_run_route X (routeNTPrograms X))).comp (envTokensWordsProgram (routeEnvIn X d Cp finite
      LT.env))) (hstP := routeTextStProgram_run X d Cp finite) (hcutsP := routeCutsP_run X d Cp finite) (hb := le_max_left _
      _) (valL := val) (lawsTL := routeTD_laws X (routeTyping X)) (MTL := routeML X) (hsizeTL := routeML_size_pos X)
      (TbL := LT.Tb) (LBL := EvenProg.scalarLedgerOps Γ k) (GlL := LT.Gl) (islandTokPL := routeIslandTokP X code₀')
      (envInPL := routeEnvIn X d Cp finite LT.env) (letterPL := (routeNTPrograms X).readLetter) (letter_runL :=
      readLetter_run_route X (routeNTPrograms X)) (code₀L := code₀') (eSl := finTypeBits _) (hact1 := fun t => by
      kernel_exact (copySlotConj_apply_one (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
      (routeSort_full X)) t)) (hcodes := fun x a _ => by kernel_match (routeCodesP_cast
        (hKD := envKindsP_run (fun x => (by kernel_exact (env_pair_of_fst ((routeEnvIn X d Cp finite (LT.env)).run
          (x, [])) (routeEnvIn_fst X d Cp finite (LT.env) x [])))) ((routeNTPrograms X).readLetter)
          (readLetter_run_route X (routeNTPrograms X))) (hcz := fun _ _ => by kernel_refl) x a)) (bL := fun ξ
          z => ((routeEnvIn X d Cp finite LT.env).run (ξ,
      (rwY (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm
      X) (routeTD_laws X (routeTyping X)) (routeDatumAt X (routeTyping X)) (le_refl _) (textLabelCode (routeTDatum X))
      (routeEx X) (routeFamPf X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML
      X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf :=
      routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide
      X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) ξ) (routeFamCf X
      (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X)) (routeEnvS X d Cp
      finite) ξ) (routeEnv_closed X d Cp finite ξ).choose_spec.choose_spec z))).2) (henvL := fun ξ _ => Prod.ext
      (routeEnvIn_fst X d Cp finite LT.env ξ _) (by kernel_refl)) (yB := fun _ _ => []) (cB := fun _ _ => LT.c₀) (PBL :=
      fun ξ _ =>
      (typedDecoProgram (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd
      (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))) (routeEx X).letterOf (routeTypedLetter
      (routeKeyData X (routeTyping X)).names (routePerm X)) (routeFamPf X (fun x => ((routeDesignAt X d Cp
      finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel :=
      (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable
      X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp
      finite) (routeEnvS X d Cp finite) ξ))) (KB := fun _ _ => LT.Ks) (lensL := fun ξ _ => CompileProg.lensOf
      (typedDecoProgram
      (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
      (routePerm X) (routeDatumAt X (routeTyping X))) (routeEx X).letterOf (routeTypedLetter (routeKeyData X
      (routeTyping X)).names (routePerm X)) (routeFamPf X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
      (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping
      X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping
      X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS
      X d Cp finite) ξ))) (valsL := fun ξ z => typedDecoVals (fun h => (pairValue (routeSlotTwistR X).act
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
      (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) ξ))) (hEB := fun ξ z _ => by
      kernel_exact (routeEntry_envBase X d Cp finite LT.env O.hloP O.hKs ξ (rwY (routeTD X (routeTyping X))
      (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (routeTD_laws X (routeTyping
      X)) (routeDatumAt X (routeTyping X)) (le_refl _) (textLabelCode (routeTDatum X)) (routeEx X) (routeFamPf X (fun x
      => ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces
      (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X
      (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp
      finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) ξ) (routeFamCf X (fun x => ((routeDesignAt X d Cp
      finite).replay.run x).1) (routeReaders_pos X (routeML X)) (routeEnvS X d Cp finite) ξ) (routeEnv_closed X d Cp
      finite ξ).choose_spec.choose_spec z))) (leafRP := O.legLeafRP) (leafOP := O.legLeafOP)
      (islandColP := O.legIslandColProgram) (CwL := O.legCw) (ewL := O.legEw) (By := routeLegBy X) (KdL := routeLegBy X))
      (fun hE hdom ξ z hz => by kernel_exact (TDEntryTupleData.walk
        (couponLetters := kindCouponOut_letters (routeTDatum X) (routeTD_readerCount_pos X (routeML X)))
        (Dt := O.tupData ξ ((routeEnv_hexp X d Cp finite ξ).trans (hE ξ)) _
          (routeDomPAt_of_dom X d Cp finite ξ _ (hdom ξ z hz))) ..))) (routeSharedKd X d Cp finite LT code₀' O) TSg
            (routeWitnessDirP X d Cp finite LT code₀' O)

end Route

end SymPlGH.Record.Direct
