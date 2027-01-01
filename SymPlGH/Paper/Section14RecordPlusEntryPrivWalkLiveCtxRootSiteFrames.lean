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
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxRootHoleDetached
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingReachCtx
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingFixedFrame
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingHoleSourcesKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandTopCLKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkRootPortsKit

/-!
# The frames of the sites at the closed records of the run (Section 14.10, Lemma 14.47; Lemma 14.37)

At a closed record of the run of Lemma 14.23, at the route kit, at every site of `D⁺` and its evaluation expression
reached from the roots along the public flow, the two expressions have the same input and output letters and the same
top correction at the public tuple and the private tuple filled from it along the sources (`route_siteFrame`), when the
public tuple has the forced values of the comparison. The reached site is a hole of a context of the roots
(`PairReach.surround`); a detached site has the frame of its island core (`kit_island_topCL`) at the tuples of the hole
(`kit_holeSlices`), a fixed site the frame of its coupon (`siteFrameAt_fixed_varsInv`) at the tuples kept on the sites
of the comparison (`varsInv_reach`), its legs the legs of `D⁺` extended by readers off the letters of the catalogue
(`stdLegL`), which read the same port words in the evaluation program (`kit_portWord_pre`).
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
local notation "𝐭𝐮𝐫𝐧𝐬" => renameMembers (· + Record.publicM (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r)
  (Record.plusTurnsR (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r)
set_option hygiene false in
local notation "𝐏𝐩" => Record.plusP0R (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r
set_option hygiene false in
local notation "𝐍𝐩" => Record.publicN (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r
set_option hygiene false in
local notation "𝐥𝐞𝐚𝐟𝐏" => Record.publicLeaf (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) (concTL X) (concHτ X)
  (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) r yP
set_option hygiene false in
local notation "𝐏𝐪" => Record.privP0I (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) (coreLeafL (𝐤))
  (Record.privVarOf (𝐬𝐫𝐜𝐬)) r
set_option hygiene false in
local notation "𝐕𝐪" => Record.privValues (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (𝐗) (coreStripL (𝐤)) (coreLeafL (𝐤))
  (concTL X) (concHτ X) (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) (Record.privVarOf (𝐬𝐫𝐜𝐬)) r yP
set_option hygiene false in
local notation "𝐥𝐞𝐚𝐟𝐐" => leafOfList (concHτ X).act (concHτ X).mul (𝐕𝐪)
set_option hygiene false in
local notation "𝐭𝐮𝐫𝐧𝐬𝐪" => renameMembers (· + (𝐏𝐪).length)
  (privTurns (Record.evalProgram (𝐂𝐚) (𝐄) (𝐫𝐤) r) (routeRail X) (𝐂𝐚).transLabel (coreStripL (𝐤)) (coreLeafL (𝐤))
    (Record.privCopyBase (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) (coreLeafL (𝐤))
      (Record.privVarOf (𝐬𝐫𝐜𝐬)) r)
    (privDecoPrefix (Record.privPlusDeco (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) (Record.privVarOf (𝐬𝐫𝐜𝐬)) r)
      (Record.privIsl (𝐂𝐚) (𝐄) (𝐫𝐤) r)).length (𝐞𝐯))
set_option hygiene false in
local notation "𝐤𝐢𝐧𝐝" => fun j : ℕ => ((concTL X).liftKinds 1 e').getD j .unit
set_option hygiene false in
local notation "𝐤𝐢𝐧𝐝𝐏" => coordKind (concTL X) (outPC (concTL X) (𝐐).X (𝐰𝐬)) a₀ (𝐃𝐩) psC
set_option hygiene false in
local notation "𝐭𝐅" => (concTL X).liftTabF I laws (concReaders X) (𝐐).X (𝐰𝐬) couponOutL
set_option hygiene false in
local notation "𝐭𝐅𝐫" => (concTL X).liftTabF I laws (concReaders X) (𝐗) (𝐰𝐬𝐩) couponOutL
set_option hygiene false in
local notation "𝐬𝐫𝐜𝐬𝐅" => (siteFrom (𝐐).X (𝐰𝐬) (fun l : ℕ => l = plusTrLabel X (routeTyping X))
    (islandSitesB (kitForced X (routeBlocks X) (routeBanks X))
      ((𝐐).code (1 : (plusTDatum X (routeTyping X) (concExtra X)).Perms))) (𝐃𝐩) (𝐞𝐯)).2

set_option maxHeartbeats 8000000 in
/-- **The frame of every reached site** at a closed record of the run, at the route kit (Lemma 14.47; the
hypothesis `hsite` of the match of the context of the sites): at every site of `D⁺` and its evaluation expression
reached from the roots along the public flow, at a public tuple with the forced values of the comparison and the
private tuple filled from it along the sources, the two expressions of the site have the same input and output letters
and the same top correction. -/
theorem route_siteFrame {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D}
    {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    {mat : ∀ k, Matrix (WordIdx (concTL X).dim ((𝐐).R.signature.output k)) (WordIdx (concTL X).dim ((𝐐).R.signature.input k))
      (𝐐).L.K}
    (I : (concTL X).CouponImage mat) (laws : (plusTDatum X 𝐑 𝐱).Laws)
    (couponOutL : Equiv.Perm 𝐕 → Fin (𝐐).R.signature.coupons → (plusTDatum X 𝐑 𝐱).Perms → TSel (𝐐).R.readerCount →
      TSel (𝐐).R.readerCount)
    (dflt : Fin 𝐝) (yP w : List (Fin 𝐝)) (hyl : yP.length = nVars (𝐃𝐩)) (hForced : ForcedOK (𝐬𝐫𝐜𝐬𝐅) yP)
    (tP tR : List (Fin 𝐝)) :
    ∀ {e e' : CExpr (𝐐).R.signature} {Ae Ae' : List CToken} {vb vb' tb tb' ob ob' lo lo' : ℕ}
        {ρ : Equiv.Perm 𝐕} {σ : TSel (𝐐).R.readerCount},
      PairReachT (L := (routeLetters X).K) (R₀ := (𝐐).R) (RT := plusTDatum X 𝐑 𝐱) (H := Equiv.Perm 𝐕) (d := 𝐝)
        (concTL X) (concReaders X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) couponOutL (𝐐).X (𝐗) (𝐰𝐬) (𝐰𝐬𝐩) (𝐜𝐮) (𝐜𝐮) (𝐭𝐅) yP
        tP (Record.specNode r) (𝐒𝐒) (𝐃𝐩) (Record.pubTags (𝐂𝐚) (𝐫𝐤) r) (𝐞𝐯)
        (Record.privTags (𝐂𝐚) (𝐄) (𝐫𝐤) (𝐬𝐭) r) 1 [] e Ae e' Ae' vb vb' tb tb' ob ob' lo lo' ρ σ → 𝐒𝐒 e e' →
      SiteFrameAt (L := (routeLetters X).K) (R₀ := (𝐐).R) (RT := plusTDatum X 𝐑 𝐱) (H := Equiv.Perm 𝐕) (d := 𝐝)
        (concTL X) (concReaders X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) couponOutL (𝐐).X (𝐗) (𝐰𝐬) (𝐰𝐬𝐩) (𝐜𝐮) (𝐜𝐮) (𝐭𝐅) (𝐭𝐅𝐫) e e'
        ((yP.drop vb).take (nVars e)) (((𝐲𝐩).drop vb').take (nVars e'))
        ((tP.drop tb).take (nTurns (𝐐).X (𝐰𝐬) (𝐜𝐮) e))
        ((tR.drop tb').take (nTurns (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) e')) ρ σ := by
  intro e e' Ae Ae' vb vb' tb tb' ob ob' lo lo' ρ σ hR hs
  obtain ⟨hcl, -, -, -, hinv, hplus, -, -, -, -, -⟩ := H.concrete.pieces.outcome_spec h
  obtain ⟨hwt, hcov, hroot, -⟩ := outcome_facts (𝐂𝐚) (𝐫𝐤) hinv hplus hcl
  have hSiteT : ∀ (e e' : CExpr (𝐐).R.signature) (l : ℕ) (s t : ℕ × Bool), (𝐒𝐒) e e' → e' = .table l s t →
      l = plusTrLabel X 𝐑 := fun e e' l s t hS he =>
    specSite_not_table (𝐂𝐚) (𝐄) (𝐫𝐤) r _ (fun l : ℕ => l = plusTrLabel X 𝐑) e e' l s t hS he
  obtain ⟨Kc, hKL, hKR, hHO, hH⟩ : ∃ Kc : SiteCtx (𝐐).R.signature, Kc.fillL = 𝐃𝐩 ∧ Kc.fillR = 𝐞𝐯 ∧ Kc.HolesOK (𝐒𝐒) ∧
      CtxHole (concTL X) (𝐐).X (𝐰𝐬) Kc 0 0 1 0 0 e e' vb vb' ρ lo lo' :=
    hR.reach.surround (.hole e e') rfl rfl hs .here
  have h₀ := varsInv_root_outcome X Cp.tagPeriod hinv hplus hcl dflt yP w hyl
  have hVE := varsInv_reach hSiteT h₀ hR.reach
  obtain ⟨⟨Ep, psp⟩, hEp⟩ := Option.isSome_iff_exists.mp (kit_plus_root X (𝐫𝐤) r (𝐬𝐭) hwt hcov hroot).2
  have hlenS : (siteFrom (𝐐).X (𝐰𝐬) (fun l : ℕ => l = plusTrLabel X (routeTyping X))
      (islandSitesB (kitForced X (routeBlocks X) (routeBanks X))
        ((𝐐).code (1 : (plusTDatum X (routeTyping X) (concExtra X)).Perms))) (𝐃𝐩) (𝐞𝐯)).1.length = nVars (𝐞𝐯) :=
    (pairSites_ok _ _ (lenGood_plusWith_outcome X Cp.tagPeriod hinv hplus hcl) hEp).2.1
  have hlenY : (𝐲𝐩).length = nVars (𝐞𝐯) := by simp [fillTuple, hlenS]
  obtain ⟨-, v2, -, v4⟩ := hH.vars
  have e1 : nVars Kc.fillL = nVars (𝐃𝐩) := by rw [hKL]
  have e2 : nVars Kc.fillR = nVars (𝐞𝐯) := by rw [hKR]
  have hy : vb + nVars e ≤ yP.length := by
    have h2 := v2
    simp only [Nat.zero_add] at h2
    exact (le_of_le_of_eq h2 e1).trans_eq hyl.symm
  have hy' : vb' + nVars e' ≤ (𝐲𝐩).length := by
    have h4 := v4
    simp only [Nat.zero_add] at h4
    exact (le_of_le_of_eq h4 e2).trans_eq hlenY.symm
  have hl1 : ((yP.drop vb).take (nVars e)).length = nVars e := by
    simp only [List.length_take, List.length_drop]; omega
  have hl2 : (((𝐲𝐩).drop vb').take (nVars e')).length = nVars e' := by
    simp only [List.length_take, List.length_drop]; omega
  obtain ⟨more, hmore⟩ := evalProgram_eq_append (𝐂𝐚) (𝐄) (𝐫𝐤) r
  have hσ : ∀ s c, (concTL X).σ ((𝐐).X.letterOf ((𝐂𝐚).colourLetter s c)) = 1 := fun s c => by
    rw [kitCatalogue_colourLetter X (routeBlocks X) (routeBanks X) s c]
    exact kit_sigma_colour X 𝐑 𝐱 s c
  obtain ⟨a1, a2, a3, a4⟩ := plusAct_laws X
  obtain ⟨ii, hsi, hp, hq⟩ := hs
  unfold Record.specNode at hsi
  suffices hfix : ∀ (k : Fin (𝐐).R.signature.coupons) (U V : Word), (∀ a ∈ U, a ∈ (𝐂𝐚).letters) →
      (∀ a ∈ V, a ∈ (𝐂𝐚).letters) →
      e = (𝐂𝐚).wrapOcc r.program ((𝐂𝐚).stdLegS r.program (Record.fwdOut (𝐂𝐚) (𝐫𝐤) r) (𝐬𝐭) ii 0) k U V →
      e' = .comp ((𝐂𝐚).readsAt r.program ((𝐂𝐚).stdLegS r.program (Record.fwdOut (𝐂𝐚) (𝐫𝐤) r) (𝐬𝐭) ii 0) 0 U)
        (.comp (.occ k) (.select (V.map (𝐐).X.letterOf))) →
      SiteFrameAt (L := (routeLetters X).K) (R₀ := (𝐐).R) (RT := plusTDatum X 𝐑 𝐱) (H := Equiv.Perm 𝐕) (d := 𝐝)
        (concTL X) (concReaders X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) couponOutL (𝐐).X (𝐗) (𝐰𝐬) (𝐰𝐬𝐩) (𝐜𝐮) (𝐜𝐮) (𝐭𝐅) (𝐭𝐅𝐫) e e'
        ((yP.drop vb).take (nVars e)) (((𝐲𝐩).drop vb').take (nVars e'))
        ((tP.drop tb).take (nTurns (𝐐).X (𝐰𝐬) (𝐜𝐮) e))
        ((tR.drop tb').take (nTurns (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) e')) ρ σ by
    cases hx : r.exprs.getD ii (.cup 0) with
    | detached tD wD =>
        rw [hx] at hp hq
        obtain ⟨hyl1, hyl2, hsrc, hok⟩ := kit_holeSlices X Cp.tagPeriod hinv hplus hcl hSiteT Kc hHO hKL hKR hH
          (nodePlus_detached_comp (𝐂𝐚) (𝐫𝐤) _ _ _ _ hp) (evalIsland_tensor (𝐂𝐚) (𝐄) (𝐫𝐤) _ r hq) dflt yP w
          (by rw [hKL]; exact hyl)
        rw [hKL, hKR] at hsrc hok
        have hlt : ii < r.exprs.length := by
          by_contra hn
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hx
          cases hx
        have hcovN : (𝐂𝐚).NodeCovered r.program (𝐫𝐤) (.detached tD wD) := by
          refine hcov _ ?_
          rw [← hx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
          exact List.getElem_mem hlt
        obtain ⟨-, ⟨Ee, pe, hEe⟩, -, -⟩ := hVE
        obtain ⟨hin, hout, htop⟩ := kit_island_topCL X (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (𝐗)
          (privLetterOf_eq X (routeBlocks X) (routeBanks X)) ((𝐐).code (1 : (plusTDatum X 𝐑 𝐱).Perms))
          (Expr.decodePerm_code _ _) a1 a2 a3 a4 hσ (𝐫𝐤) (recordKit_detached_src_false X Cp.tagPeriod) r
          hinv.backward more hmore (fun _ => none) hx hcovN hp hq (letTyped_of_expandVars _ _ _ hEe)
        exact ⟨hin, hout, htop _ _ hl1 hl2 (hok hForced) hsrc ρ⟩
    | fixed t s g =>
        rw [hx] at hp hq
        simp only [PlusCatalogue.nodePlus, PlusCatalogue.occSelAt, PlusCatalogue.occAt, evalNode, evalFixed] at hp hq
        cases hk : (𝐂𝐚).fixed t (legWord r.program s) (legWord r.program g) with
        | none => rw [hk] at hp; cases hp
        | some k =>
            rw [hk] at hp hq
            exact hfix k _ _ (flatW_mem_letters (𝐂𝐚) _) (flatW_mem_letters (𝐂𝐚) _) (Option.some.inj hp).symm
              (Option.some.inj hq).symm
    | fixedMap t s g =>
        rw [hx] at hp hq
        simp only [PlusCatalogue.nodePlus, PlusCatalogue.occSelAt, PlusCatalogue.occAt, evalNode, evalFixed] at hp hq
        cases hk : (𝐂𝐚).fixed t (legWord r.program s) (legWord r.program g) with
        | none => rw [hk] at hp; cases hp
        | some k =>
            rw [hk] at hp hq
            exact hfix k _ _ (flatW_mem_letters (𝐂𝐚) _) (flatW_mem_letters (𝐂𝐚) _) (Option.some.inj hp).symm
              (Option.some.inj hq).symm
    | _ => rw [hx] at hsi; cases hsi

  intro k U V hU hV he he'
  set lg' := stdLegL (𝐂𝐚) r.program (Record.fwdOut (𝐂𝐚) (𝐫𝐤) r) (𝐬𝐭) ii 0 with hlg'
  have hshape : ∀ o a, LegShape (𝐐).X (𝐰𝐬) (lg' o a) a := fun o a =>
    legShape_stdLegL (𝐂𝐚) r.program _ _ ii 0 o a
  have heq : ∀ (o : ℕ) (w : Word), (∀ a ∈ w, a ∈ (𝐂𝐚).letters) →
      (𝐂𝐚).readsAt r.program ((𝐂𝐚).stdLegS r.program (Record.fwdOut (𝐂𝐚) (𝐫𝐤) r) (𝐬𝐭) ii 0) o w =
        legChain lg' (.identity ((𝐂𝐚).emptyAddr r.program, false)) o w := by
    intro o w hw
    rw [readsAt_eq_legChain]
    exact legChain_congr _ o w (fun o a ha => by simp only [hlg', stdLegL, if_pos (hw a ha)])
  have he0 : portWordAt (𝐰𝐬) ((𝐂𝐚).emptyAddr r.program, false) = [] := by
    have h0 : portWordAt ((𝐂𝐚).plusProgram r.program) ((𝐂𝐚).emptyAddr r.program, false) = [] := by
      simp [portWordAt, PlusCatalogue.word_emptyAddr]
    exact h0
  have he0' : portWordAt (𝐰𝐬𝐩) ((𝐂𝐚).emptyAddr r.program, false) =
      portWordAt (𝐰𝐬) ((𝐂𝐚).emptyAddr r.program, false) :=
    kit_portWord_pre X (routeBlocks X) (routeBanks X) (𝐫𝐤) r _ ⟨[], (List.append_nil _).symm⟩ _
      (emptyAddr_lt_plusProgram (𝐂𝐚) r.program)
  have hpI : ∀ o a p, lg' o a = .identity p → portWordAt (𝐰𝐬𝐩) p = portWordAt (𝐰𝐬) p := by
    intro o a p hlp
    simp only [hlg', stdLegL, PlusCatalogue.stdLegS, PlusCatalogue.stdLeg] at hlp
    split_ifs at hlp <;> (try cases hlp) <;>
      exact kit_portWord_pre X (routeBlocks X) (routeBanks X) (𝐫𝐤) r _ ⟨[], (List.append_nil _).symm⟩ _
        (leafAddr_lt_plusProgram (𝐂𝐚) r.program _)
  subst he he'
  simp only [PlusCatalogue.wrapOcc] at hVE hy hy' ⊢
  rw [heq 0 U hU, heq U.length V hV] at hVE hy ⊢
  rw [heq 0 U hU] at hy'
  exact siteFrameAt_fixed_varsInv (privLetterOf_eq X (routeBlocks X) (routeBanks X)) a2 lg' _ he0 he0' hshape hpI k
    U V ρ σ hVE hy hy'

end Kit

end SymPlGH.Paper.Section14Record
