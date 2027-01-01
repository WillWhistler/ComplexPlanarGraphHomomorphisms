module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxRootAssemblyKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxNodeKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingCtxColours
public import SymPlGH.Paper.Section14RecordPlusEntryTupleKindsLifts
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingNodeRefsKit
public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitProd
public import SymPlGH.Paper.Section14RecordPlusEvalKitRail
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingVars
public import SymPlGH.Paper.Section14RecordPlusEntryTurnFit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxPubTurnsIn
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxPubTurnRefs
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxPrivTurnsFit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxHoleLeavesKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandDecLeafCoord
public import SymPlGH.Paper.Section14RecordMoveWLPFaceFacts
public import SymPlGH.Paper.Section14RecordPlusEntryPrivDetachedDecs
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandPaintAny
public import SymPlGH.Paper.Section14RecordPlusEntryPrivRootOracleHyps
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCrossLetters
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveTables
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxPubChains
public import SymPlGH.Paper.Section14RecordPlusEntryPrivSiteSourcesKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivSiteAtoms
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandPaintKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxStripPremHoleSites
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxStripPremLabels
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxStripPremTables
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripKitCoord
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxRootPremises

/-!
# Chains inside a hole holding a detached node at the closed records of the run (Section 14.10, Lemma 14.47;
Lemma 14.37)

At a closed record of the run of Lemma 14.23, at the route kit, along a matched context of `D⁺` and its evaluation
expression whose holes are its sites, every chain of `D⁺` inside a hole holding a detached node between two boundary
letters is a chain with share steps of the evaluation expression between the corresponding letters, with the same move
up to the moves by the sites (`route_hsegDetached`): `kit_hseg_detached`, with the tuples at the hole from
`kit_holeSlices` (the public tuple taking the forced values of the comparison), the hole typed at its position in either
filling (`posAtL_ctxHole`), the strip labels off the transport label (`kitStripL_labels`) and the strip tables of the
evaluation expression (`kit_stripTablesL`). With the holes of fixed nodes (`hseg_wrapOcc_hole`) this is the hypothesis
`hseg` of `letterChain_splice` at every hole of the context (`route_hseg`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Kit

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option hygiene false in
local notation "𝐑" => routeTyping X
set_option hygiene false in
local notation "𝐕" => ClassVariant D DL DR C
set_option hygiene false in
local notation "𝐱" => concExtra X
set_option hygiene false in
local notation "𝐤" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
set_option hygiene false in
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (𝐑) (𝐱)) (plusLo X (𝐑) (𝐱))
  ((plusCore X (𝐑) (𝐱)).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
set_option hygiene false in
local notation "𝐗" => datumExpansionAt (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K)) (routeRail X) (plusIslandTableI X (routeBlocks X) (routeBanks X))
set_option hygiene false in
local notation "𝐏𝐒" => privPasses X 𝐑 (coreLeafL (𝐤)) ws
set_option hygiene false in
local notation "𝐓𝐓" => privTabTurns (plusTrLabel X 𝐑) (coreStripL (𝐤)) (coreLeafL (𝐤)) ws
set_option hygiene false in
local notation "𝐝" => textLabelCount (plusTDatum X (routeTyping X) (concExtra X))
set_option hygiene false in
local notation "𝐜𝐨𝐝𝐞" => textLabelCode (plusTDatum X (routeTyping X) (concExtra X))
set_option hygiene false in
local notation "𝐂𝐚" => plusCatalogue X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐐" => plusDataKit X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐄" => kitEvalData X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐫𝐤" => recordKit X Cp.tagPeriod
set_option hygiene false in
local notation "𝐬𝐭" => Record.runStarts (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X Cp.tagPeriod) r
set_option hygiene false in
local notation "𝐞𝐯" => (Record.evalWith (𝐂𝐚) (𝐄) (𝐫𝐤) (𝐬𝐭) r).2
set_option hygiene false in
local notation "𝐰𝐬" => Record.tws (𝐂𝐚) (𝐫𝐤) r
set_option hygiene false in
local notation "𝐰𝐬𝐩" => (Record.evalWith (𝐂𝐚) (𝐄) (𝐫𝐤) (𝐬𝐭) r).1
set_option hygiene false in
local notation "𝐃𝐩" => Record.plusD (𝐂𝐚) (𝐫𝐤) r
set_option hygiene false in
local notation "𝐒𝐒" => Record.SpecSite (𝐂𝐚) ((𝐂𝐚).stdLegS r.program (Record.fwdOut (𝐂𝐚) (𝐫𝐤) r) (𝐬𝐭)) (𝐫𝐤) (𝐄) r
set_option hygiene false in
local notation "𝐬𝐫𝐜𝐬" => (siteFrom (𝐐).X (𝐰𝐬) (fun l : ℕ => l = plusTrLabel X (routeTyping X))
    (islandSitesB (kitForced X (routeBlocks X) (routeBanks X))
      ((𝐐).code (1 : (plusTDatum X (routeTyping X) (concExtra X)).Perms))) (𝐃𝐩) (𝐞𝐯)).1
set_option hygiene false in
local notation "𝐲𝐩" => fillTuple dflt (𝐬𝐫𝐜𝐬) yP w
set_option hygiene false in
local notation "𝐬𝐫𝐜𝐬𝐅" => (siteFrom (𝐐).X (𝐰𝐬) (fun l : ℕ => l = plusTrLabel X (routeTyping X))
    (islandSitesB (kitForced X (routeBlocks X) (routeBanks X))
      ((𝐐).code (1 : (plusTDatum X (routeTyping X) (concExtra X)).Perms))) (𝐃𝐩) (𝐞𝐯)).2

/-- **The actions of the lifts of `D⁺` on its slot permutations**: the identity lift acts trivially, every lift fixes
the identity and respects products, and the action is compatible with the product of lifts. -/
theorem plusAct_laws :
    (∀ g, plusAct X 𝐑 𝐱 1 g = g) ∧ (∀ t, plusAct X 𝐑 𝐱 t 1 = 1) ∧
      (∀ t g h, plusAct X 𝐑 𝐱 t (g * h) = plusAct X 𝐑 𝐱 t g * plusAct X 𝐑 𝐱 t h) ∧
      ∀ s t g, plusAct X 𝐑 𝐱 (s * t) g = plusAct X 𝐑 𝐱 s (plusAct X 𝐑 𝐱 t g) :=
  ⟨plusAct_one X 𝐑 𝐱, fun t => copySlotConj_apply_one _ _ t, fun t g h => copySlotConj_mul _ _ t g h,
    fun s t g => copySlotConj_comp _ _ s t g⟩

set_option maxHeartbeats 8000000 in
/-- **Chains inside a hole holding a detached node are chains with share steps of the evaluation expression** at a
closed record of the run, at the route kit (Lemma 14.47; the hypothesis `hseg` of `letterChain_splice` at a hole
of a detached node): along a matched context of `D⁺` and its evaluation expression whose holes are its sites, at a public
tuple with the forced values of the comparison and the private tuple filled from it along the sources, a chain of `D⁺`
inside the hole between two boundary letters is a chain with share steps of the evaluation expression between the
corresponding letters, with the same move up to the moves by the sites. -/
theorem route_hsegDetached {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) (ws : WordProgram) {x : Input D}
    {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) (hwsE : ws = 𝐰𝐬𝐩)
    (couponOutL : Equiv.Perm 𝐕 → Fin (𝐐).R.signature.coupons → (plusTDatum X 𝐑 𝐱).Perms → TSel (𝐐).R.readerCount →
      TSel (𝐐).R.readerCount) (carries : Fin (𝐐).R.signature.coupons → Bool)
    (dflt : Fin 𝐝) (yP w : List (Fin 𝐝)) (hyl : yP.length = nVars (𝐃𝐩)) (hForced : ForcedOK (𝐬𝐫𝐜𝐬𝐅) yP)
    (hEv : (CExpr.expandVars (𝐗) ws (𝐞𝐯)).isSome)
    {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → Equiv.Perm 𝐕 → List (Fin 𝐝) → TSel (𝐐).R.readerCount →
      TSel (𝐐).R.readerCount} {tt tt' : List (Fin 𝐝)} {σ : TSel (𝐐).R.readerCount}
    (Kc : SiteCtx (𝐐).R.signature) (hKL : Kc.fillL = 𝐃𝐩) (hKR : Kc.fillR = 𝐞𝐯) (hHO : Kc.HolesOK (𝐒𝐒))
    (hM : CtxMatch (concTL X) (concReaders X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) couponOutL carries (𝐐).X (𝐗) (𝐰𝐬) ws (𝐜𝐮) (𝐜𝐮)
      tabF tabF' yP (𝐲𝐩) tt tt' Kc 0 0 0 0 1 σ)
    (e e' : CExpr (𝐐).R.signature) (vbE vbE' : ℕ) (ρE : Equiv.Perm 𝐕) (oE oE' : ℕ)
    (hH : CtxHole (concTL X) (𝐐).X (𝐰𝐬) Kc 0 0 1 0 0 e e' vbE vbE' ρE oE oE')
    (iD : ℕ) (tD : RTree) (wD : ℕ) (hi : r.exprs.getD iD (.cup 0) = .detached tD wD)
    (hp : (𝐂𝐚).nodePlus r.program ((𝐂𝐚).stdLegS r.program (Record.fwdOut (𝐂𝐚) (𝐫𝐤) r) (𝐬𝐭)) (𝐫𝐤)
      (r.exprLegs (𝐫𝐤)) (fun _ => none) iD (.detached tD wD) = some e)
    (hq : evalIsland (𝐂𝐚) (𝐄) (𝐫𝐤) ((𝐂𝐚).stdLegS r.program (Record.fwdOut (𝐂𝐚) (𝐫𝐤) r) (𝐬𝐭)) r iD tD wD = some e') :
    ∀ (bu bv : Bool) (ju jv : ℕ) (u v u' v' : ℕ × ℕ) (s : List (FlowStep × Bool)),
      holeBnd (𝐰𝐬) e oE bu ju = some u → holeBnd (𝐰𝐬) e oE bv jv = some v →
      holeBnd ws e' oE' bu ju = some u' → holeBnd ws e' oE' bv jv = some v' →
      LetterChainIn (ws := (𝐰𝐬)) (passes := (plusPasses (𝐰𝐬))) (fun z => oE ≤ z.1 ∧ z.1 < oE + leafCount e) Kc.fillL
        u s v →
      ∃ s', LetterChainS (plusSm X 𝐑 𝐱) (𝐗) ws (𝐜𝐮) (𝐏𝐒) (𝐓𝐓) Kc.fillR u' s' v' ∧
        (holeCorr (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (𝐗) ws ρE e' vbE' (𝐲𝐩) bv jv)⁻¹ *
            chainTransportS (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (inPC (concTL X) (𝐗) ws) (outPC (concTL X) (𝐗) ws) (𝐗) ws 1
              Kc.fillR (𝐲𝐩) s' *
            holeCorr (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (𝐗) ws ρE e' vbE' (𝐲𝐩) bu ju =
          (holeCorr (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (𝐐).X (𝐰𝐬) ρE e vbE yP bv jv)⁻¹ *
            chainTransport (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (inPC (concTL X) (𝐐).X (𝐰𝐬)) (outPC (concTL X) (𝐐).X (𝐰𝐬))
              (𝐐).X (𝐰𝐬) 1 Kc.fillL yP s *
            holeCorr (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (𝐐).X (𝐰𝐬) ρE e vbE yP bu ju := by
  subst hwsE
  obtain ⟨hcl, -, -, -, hinv, hplus, -, -, -, -, -⟩ := H.concrete.pieces.outcome_spec h
  obtain ⟨hwt, hcov, hroot, -⟩ := outcome_facts (𝐂𝐚) (𝐫𝐤) hinv hplus hcl
  have hSiteT : ∀ (e e' : CExpr (𝐐).R.signature) (l : ℕ) (s t : ℕ × Bool), (𝐒𝐒) e e' → e' = .table l s t →
      l = plusTrLabel X 𝐑 := fun e e' l s t hS he =>
    specSite_not_table (𝐂𝐚) (𝐄) (𝐫𝐤) r _ (fun l : ℕ => l = plusTrLabel X 𝐑) e e' l s t hS he
  obtain ⟨hyl1, hyl2, hsrc, hok⟩ := kit_holeSlices X Cp.tagPeriod hinv hplus hcl hSiteT Kc hHO hKL hKR hH
    (nodePlus_detached_comp (𝐂𝐚) (𝐫𝐤) _ _ _ _ hp) (evalIsland_tensor (𝐂𝐚) (𝐄) (𝐫𝐤) _ r hq) dflt yP w
    (by rw [hKL]; exact hyl)
  rw [hKL, hKR] at hyl2 hsrc hok
  have hlt : iD < r.exprs.length := by
    by_contra hn
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hi
    cases hi
  have hcovN : (𝐂𝐚).NodeCovered r.program (𝐫𝐤) (.detached tD wD) := by
    refine hcov _ ?_
    rw [← hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    exact List.getElem_mem hlt
  obtain ⟨more, hmore⟩ := evalProgram_eq_append (𝐂𝐚) (𝐄) (𝐫𝐤) r
  obtain ⟨⟨Ep, psp⟩, hEp⟩ := Option.isSome_iff_exists.mp (kit_plus_root X (𝐫𝐤) r (𝐬𝐭) hwt hcov hroot).2
  obtain ⟨⟨Ee, pse⟩, hEe⟩ := Option.isSome_iff_exists.mp hEv
  obtain ⟨iE, iE', hE1, hE2⟩ := posAtL_ctxHole (privLetterOf_eq X (routeBlocks X) (routeBanks X)) hH hM
    (PosAtL.refl (outP := outPC (concTL X) (𝐐).X (𝐰𝐬)) (ρ := 1) (c := Kc.fillL))
    (PosAtL.refl (outP := outPC (concTL X) (𝐗) (𝐰𝐬𝐩)) (ρ := 1) (c := Kc.fillR))
  have htyp : LetTyped (𝐐).X (𝐰𝐬) e := letTyped_posAtL hE1 (by rw [hKL]; exact letTyped_of_expandVars _ _ _ hEp)
  have htypE : LetTyped (𝐗) (𝐰𝐬𝐩) e' := letTyped_posAtL hE2 (by rw [hKR]; exact letTyped_of_expandVars _ _ _ hEe)
  have hσ : ∀ s c, (concTL X).σ ((𝐐).X.letterOf ((𝐂𝐚).colourLetter s c)) = 1 := fun s c => by
    rw [kitCatalogue_colourLetter X (routeBlocks X) (routeBanks X) s c]
    exact kit_sigma_colour X 𝐑 𝐱 s c
  obtain ⟨l1, l2, l3, l4, l5⟩ := kitStripL_labels X (routeBlocks X) (routeBanks X)
  obtain ⟨a1, a2, a3, a4⟩ := plusAct_laws X
  exact kit_hseg_detached X (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (𝐗) (privLetterOf_eq X (routeBlocks X) (routeBanks X))
    ((𝐐).code (1 : (plusTDatum X 𝐑 𝐱).Perms)) (Expr.decodePerm_code _ _) a1 a2 a3 a4 hσ (𝐫𝐤)
    (recordKit_detached_src_false X Cp.tagPeriod) r hinv.backward more hmore hi hcovN hp hq htyp hM hH hyl1 hyl2
    (hok hForced) hsrc (kitStripL X (routeBlocks X) (routeBanks X)) l1 l2 l3 l4 l5 htypE
    (fun p l s₁ t₁ hpl hl => kit_stripTablesL X (routeBlocks X) (routeBanks X) (routeRail X) (𝐰𝐬𝐩) (c := 𝐞𝐯)
      hEv (𝐂𝐚).transLabel p l s₁ t₁ (by rw [← hKR]; exact hpl) hl)

set_option maxHeartbeats 8000000 in
/-- **Chains inside a hole are chains with share steps of the evaluation expression** at a closed record of the run, at
the route kit (Lemma 14.47; the hypothesis `hseg` of `letterChain_splice`): every hole of a matched context of
`D⁺` and its evaluation expression whose holes are the blocks of special nodes is the expansion and the evaluation of a
special node (`privStripSite_ctxHole`); at a detached node by `route_hsegDetached`, at a fixed node by
`hseg_wrapOcc_hole`. -/
theorem route_hseg {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) (ws : WordProgram) {x : Input D}
    {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) (hwsE : ws = 𝐰𝐬𝐩)
    (couponOutL : Equiv.Perm 𝐕 → Fin (𝐐).R.signature.coupons → (plusTDatum X 𝐑 𝐱).Perms → TSel (𝐐).R.readerCount →
      TSel (𝐐).R.readerCount) (carries : Fin (𝐐).R.signature.coupons → Bool)
    (dflt : Fin 𝐝) (yP w : List (Fin 𝐝)) (hyl : yP.length = nVars (𝐃𝐩)) (hForced : ForcedOK (𝐬𝐫𝐜𝐬𝐅) yP)
    (hEv : (CExpr.expandVars (𝐗) ws (𝐞𝐯)).isSome)
    {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → Equiv.Perm 𝐕 → List (Fin 𝐝) → TSel (𝐐).R.readerCount →
      TSel (𝐐).R.readerCount} {tt tt' : List (Fin 𝐝)} {σ : TSel (𝐐).R.readerCount}
    (Kc : SiteCtx (𝐐).R.signature) (hKL : Kc.fillL = 𝐃𝐩) (hKR : Kc.fillR = 𝐞𝐯) (hHO : Kc.HolesOK (𝐒𝐒))
    (hStrip : Record.StripSiteCtx (𝐂𝐚) (𝐄) (𝐫𝐤) (𝐬𝐭) r Kc)
    (hM : CtxMatch (concTL X) (concReaders X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) couponOutL carries (𝐐).X (𝐗) (𝐰𝐬) ws (𝐜𝐮) (𝐜𝐮)
      tabF tabF' yP (𝐲𝐩) tt tt' Kc 0 0 0 0 1 σ) :
    ∀ (e e' : CExpr (𝐐).R.signature) (vbE vbE' : ℕ) (ρE : Equiv.Perm 𝐕) (oE oE' : ℕ),
      CtxHole (concTL X) (𝐐).X (𝐰𝐬) Kc 0 0 1 0 0 e e' vbE vbE' ρE oE oE' →
      ∀ (bu bv : Bool) (ju jv : ℕ) (u v u' v' : ℕ × ℕ) (s : List (FlowStep × Bool)),
      holeBnd (𝐰𝐬) e oE bu ju = some u → holeBnd (𝐰𝐬) e oE bv jv = some v →
      holeBnd ws e' oE' bu ju = some u' → holeBnd ws e' oE' bv jv = some v' →
      LetterChainIn (ws := (𝐰𝐬)) (passes := (plusPasses (𝐰𝐬))) (fun z => oE ≤ z.1 ∧ z.1 < oE + leafCount e) Kc.fillL
        u s v →
      ∃ s', LetterChainS (plusSm X 𝐑 𝐱) (𝐗) ws (𝐜𝐮) (𝐏𝐒) (𝐓𝐓) Kc.fillR u' s' v' ∧
        (holeCorr (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (𝐗) ws ρE e' vbE' (𝐲𝐩) bv jv)⁻¹ *
            chainTransportS (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (inPC (concTL X) (𝐗) ws) (outPC (concTL X) (𝐗) ws) (𝐗) ws 1
              Kc.fillR (𝐲𝐩) s' *
            holeCorr (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (𝐗) ws ρE e' vbE' (𝐲𝐩) bu ju =
          (holeCorr (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (𝐐).X (𝐰𝐬) ρE e vbE yP bv jv)⁻¹ *
            chainTransport (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (inPC (concTL X) (𝐐).X (𝐰𝐬)) (outPC (concTL X) (𝐐).X (𝐰𝐬))
              (𝐐).X (𝐰𝐬) 1 Kc.fillL yP s *
            holeCorr (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (𝐐).X (𝐰𝐬) ρE e vbE yP bu ju := by
  subst hwsE
  intro e e' vbE vbE' ρE oE oE' hH
  obtain ⟨hcl, -, -, -, hinv, hplus, -, -, -, -, -⟩ := H.concrete.pieces.outcome_spec h
  have hsQ := plusRoot_outcome X Cp.tagPeriod hinv hplus hcl
  obtain ⟨i, hsi, hp, hq, -⟩ := privStripSite_ctxHole (𝐂𝐚) (𝐄) (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) r
    (evalRoot_outcome X Cp.tagPeriod hinv hplus hcl) hsQ hStrip hH
  rcases spec_cases (r := r) rfl hsi with ⟨tD, wD, hx⟩ | ⟨tD, sD, gD, hx⟩ | ⟨tD, sD, gD, hx⟩
  · rw [hx] at hp hq
    exact route_hsegDetached X H _ h rfl couponOutL carries dflt yP w hyl hForced hEv Kc hKL hKR hHO hM e e' vbE vbE'
      ρE oE oE' hH i tD wD hx hp hq
  · rw [hx] at hp
    simp only [PlusCatalogue.nodePlus, PlusCatalogue.occSelAt, PlusCatalogue.occAt, Option.map_eq_some_iff] at hp
    obtain ⟨k, -, rfl⟩ := hp
    exact hseg_wrapOcc_hole (Q := 𝐐) (𝐂𝐚) (T := concTL X) (X := (𝐐).X) (X' := 𝐗) (ws := 𝐰𝐬) (ws' := 𝐰𝐬𝐩)
      (ws₀ := r.program) (K := Kc) (passes := plusPasses (𝐰𝐬)) (passes' := privPasses X 𝐑 (coreLeafL (𝐤)) (𝐰𝐬𝐩))
      (sm := plusSm X 𝐑 𝐱) (tabTurns' := privTabTurns (plusTrLabel X 𝐑) (coreStripL (𝐤)) (coreLeafL (𝐤)) (𝐰𝐬𝐩))
      rfl hM _ (fun o a => legPiece_stdLegS (𝐂𝐚) r.program _ _ i 0 o a) k _ _ hH
  · rw [hx] at hp
    simp only [PlusCatalogue.nodePlus, PlusCatalogue.occSelAt, PlusCatalogue.occAt, Option.map_eq_some_iff] at hp
    obtain ⟨k, -, rfl⟩ := hp
    exact hseg_wrapOcc_hole (Q := 𝐐) (𝐂𝐚) (T := concTL X) (X := (𝐐).X) (X' := 𝐗) (ws := 𝐰𝐬) (ws' := 𝐰𝐬𝐩)
      (ws₀ := r.program) (K := Kc) (passes := plusPasses (𝐰𝐬)) (passes' := privPasses X 𝐑 (coreLeafL (𝐤)) (𝐰𝐬𝐩))
      (sm := plusSm X 𝐑 𝐱) (tabTurns' := privTabTurns (plusTrLabel X 𝐑) (coreStripL (𝐤)) (coreLeafL (𝐤)) (𝐰𝐬𝐩))
      rfl hM _ (fun o a => legPiece_stdLegS (𝐂𝐚) r.program _ _ i 0 o a) k _ _ hH

end Kit

end SymPlGH.Paper.Section14Record
