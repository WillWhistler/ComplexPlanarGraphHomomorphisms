module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxRootAssemblyKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxRecordTags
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
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxPubChains
public import SymPlGH.Paper.Section14RecordPlusEntryPrivSiteSourcesKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivSiteAtoms
public import SymPlGH.Paper.Section14RecordZstarGateAddedChains
public import SymPlGH.Paper.Section14RecordPlusEntryAddedRanksPrinted
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingSitesBank
public import SymPlGH.Paper.Section14RecordZstarGateDetachedJoin
public import SymPlGH.Paper.Section14RecordZstarGateStartJoinRoute
public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitRootPorts
public import SymPlGH.Paper.Section14RecordPlusEntryAddedRanksKit

/-!
# The kept readers of a detached node leave its hole along chains at the closed records of the run (Section 14.10,
Lemmas 14.46 and 14.47; Lemma 14.37)

At a closed record at the end of the run of Lemma 14.23, at a context of `D⁺` and the evaluation expression whose first
filling is `D⁺`, a variable of the expansion of a detached node in its hole leaves the hole along a chain
(`privDetachedJoin_route`): the equality tensors of the node carry no variables, the inclusion of the bank wire carries
its variables at readers on its source legs, one read step from the source of the node, and the tree carries its
variables at letters of its target (`treeMap_tgtVars`), each joined to a letter of the target of the node through the
crossing of the colour wire (`detachedTree_chain`); a boundary letter of a hole of the closed expansion `D⁺` leaves it
by one band step (`ctxHole_bnd_leaves`).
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

/-- **A variable of a detached node leaves its hole along a chain at a closed record of the run** (Lemmas 14.46 and
14.47; Lemma 14.37): at a context whose first filling is `D⁺`, a variable of the
expansion of a detached node in a hole of the context, at a reader on the source of the inclusion of the bank wire or
at a letter of the target of the tree, is joined to a letter outside the hole by a chain of letters. -/
theorem privDetachedJoin_route (S : Section14Concrete X Cp) {x : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run x).outcome = some (r, root)) (Kc : SiteCtx (𝐐).R.signature) (hKL : Kc.fillL = 𝐃𝐩) :
    ∀ (i : ℕ) (t : RTree) (w : ℕ) (e e' : CExpr (𝐐).R.signature) (vbE vbE' : ℕ) (ρE : Equiv.Perm 𝐕)
      (oE oE' : ℕ), r.exprs.getD i (.cup 0) = .detached t w →
      (𝐂𝐚).nodePlus r.program ((𝐂𝐚).stdLegS r.program (Record.fwdOut (𝐂𝐚) (𝐫𝐤) r) (𝐬𝐭)) (𝐫𝐤) (r.exprLegs (𝐫𝐤))
        (fun _ => none) i (.detached t w) = some e →
      CtxHole (concTL X) (𝐐).X (𝐰𝐬) Kc 0 0 1 0 0 e e' vbE vbE' ρE oE oE' →
      ∀ (x₀ : ℕ × ℕ) (v : ℕ), (x₀, v) ∈ varLetters e vbE oE →
      ∃ s₀ w₀, LetterChainOK (𝐰𝐬) (plusPasses (𝐰𝐬)) Kc.fillL x₀ s₀ w₀ ∧ ¬ (oE ≤ w₀.1 ∧ w₀.1 < oE + leafCount e) := by
  intro i t w e e' vbE vbE' ρE oE oE' hi hnp hH x₀ v hv
  obtain ⟨hcl, -, -, -, hinv, hplus, -, -, -, hs0, ht0⟩ := S.pieces.outcome_spec h
  obtain ⟨hwt, hcov, hroot, -⟩ := outcome_facts (𝐂𝐚) (𝐫𝐤) hinv hplus hcl
  obtain ⟨E, ps, hEP⟩ := Record.plusWith_closes (𝐂𝐚) (𝐬𝐭) (𝐫𝐤) r
    (plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X) r.program)
    (plusCatalogue_oldWords X (routeBlocks X) (routeBanks X) r.program) hwt hcov hroot ⟨hs0, ht0⟩
  have hE : CExpr.expandVars (𝐐).X (𝐰𝐬) Kc.fillL = some (⟨[], [], E⟩, ps) := by erw [hKL]; exact hEP
  have hmem : r.exprs[i]? = some (.detached t w) := by
    rcases Nat.lt_or_ge i r.exprs.length with hl | hl
    · rw [List.getD_eq_getElem _ _ hl] at hi
      rw [List.getElem?_eq_getElem hl, hi]
    · rw [List.getD_eq_default _ _ hl] at hi
      cases hi
  obtain ⟨m, hm, -, -, -, htree⟩ := hcov _ (List.mem_of_getElem? hmem)
  set lg := (𝐂𝐚).stdLegS r.program (Record.fwdOut (𝐂𝐚) (𝐫𝐤) r) (𝐬𝐭) with hlg
  have hpiece : ∀ i j o a, legPiece (lg i j o a) = true := fun i j o a =>
    legPiece_stdLegS (𝐂𝐚) r.program _ _ i j o a
  simp only [PlusCatalogue.nodePlus, hm, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    PlusCatalogue.occAt] at hnp
  obtain ⟨incl, ⟨kincl, -, rfl⟩, one, hone', tm, htm, two, htwo', l, hl, rfl⟩ := hnp
  obtain ⟨kone, hkone, rfl⟩ := hone'
  obtain ⟨ktwo, hktwo, rfl⟩ := htwo'
  have hj' := treeMap_snd_eq_localWords (𝐂𝐚) r.program lg i ((𝐂𝐚).side m) t 2 tm.1 tm.2 htm
  have hone := occAt_eqOne_detached (𝐂𝐚) (𝐫𝐤) r (startsAux_runStarts (𝐂𝐚) (𝐫𝐤) r) hi hm
    ((𝐂𝐚).wrapOcc r.program (lg i 1) kone [] [(𝐂𝐚).colourLetter ((𝐂𝐚).side m) false])
    (by simp only [PlusCatalogue.occAt, hkone, Option.map_some]; rfl)
  have htwo := occAt_eqTwo_detached (𝐂𝐚) (𝐫𝐤) r (startsAux_runStarts (𝐂𝐚) (𝐫𝐤) r) hi hm
    ((𝐂𝐚).wrapOcc r.program (lg i tm.2) ktwo [(𝐂𝐚).colourLetter ((𝐂𝐚).side m) true, (𝐂𝐚).colourLetter ((𝐂𝐚).side m) false] [])
    (by rw [← hj']; simp only [PlusCatalogue.occAt, hktwo, Option.map_some]; rfl)
  rw [hkone] at hone
  rw [hktwo] at htwo
  simp only [Option.map_some, Option.getD_some] at hone htwo
  rw [hone, htwo] at hH hv ⊢
  set Y := (𝐂𝐚).ports r.program (dualItems l) with hY
  -- the legs of the inclusion
  have hwI : Record.legWords (𝐂𝐚) (𝐫𝐤) r i 0 = some ((𝐂𝐚).wl m, [(𝐂𝐚).colourLetter ((𝐂𝐚).side m) true, (𝐂𝐚).colourLetter ((𝐂𝐚).side m) false]) := by
    simp [Record.legWords, List.getD_eq_getElem?_getD, hmem, hm]
  have hidT : ∀ o' a, ((𝐂𝐚).wl m).length ≤ o' → o' < ((𝐂𝐚).wl m).length + 2 →
      ∃ q, lg i 0 o' a = .identity q := by
    intro o' a h1 h2
    obtain ⟨c, hc⟩ : ∃ c, (((𝐂𝐚).wl m ++ [(𝐂𝐚).colourLetter ((𝐂𝐚).side m) true, (𝐂𝐚).colourLetter ((𝐂𝐚).side m) false])[o']? =
        some ((𝐂𝐚).colourLetter ((𝐂𝐚).side m) c)) := by
      rcases Nat.lt_or_ge o' (((𝐂𝐚).wl m).length + 1) with h3 | h3
      · refine ⟨true, ?_⟩
        rw [List.getElem?_append_right h1]
        simp [show o' - ((𝐂𝐚).wl m).length = 0 by omega]
      · refine ⟨false, ?_⟩
        rw [List.getElem?_append_right h1]
        simp [show o' - ((𝐂𝐚).wl m).length = 1 by omega]
    exact ⟨_, stdLegS_runStarts_colour (𝐂𝐚) (𝐫𝐤) r hwI hc (fwdOut_zero_detached (𝐂𝐚) (𝐫𝐤) r hi o') a⟩
  have hsrcI : ∀ o' a, 0 ≤ o' → o' < 0 + ((𝐂𝐚).wl m).length →
      (∃ b, lg i 0 o' a = .read b) ∨ ∃ q, lg i 0 o' a = .identity q := by
    intro o' a _ _
    simp only [hlg, PlusCatalogue.stdLegS, fwdOut_zero_detached (𝐂𝐚) (𝐫𝐤) r hi o', Bool.false_eq_true, ↓reduceIte,
      PlusCatalogue.stdLeg]
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩
  -- the variables of the parts
  have hnoOne : ∀ vb o, varLetters ((𝐂𝐚).wrapOcc r.program ((𝐂𝐚).idLegs r.program) kone []
      [(𝐂𝐚).colourLetter ((𝐂𝐚).side m) false]) vb o = [] :=
    wrapOcc_noVars (𝐂𝐚) r.program _ kone _ _ (fun _ a _ => ⟨_, rfl⟩)
  have hnoTwo : ∀ vb o, varLetters ((𝐂𝐚).wrapOcc r.program ((𝐂𝐚).idLegs r.program) ktwo
      [(𝐂𝐚).colourLetter ((𝐂𝐚).side m) true, (𝐂𝐚).colourLetter ((𝐂𝐚).side m) false] []) vb o = [] :=
    wrapOcc_noVars (𝐂𝐚) r.program _ ktwo _ _ (fun _ a _ => ⟨_, rfl⟩)
  have hnoCL := varLetters_noVars ((𝐂𝐚).crossLeft r.program ((𝐂𝐚).side m) false Y) (cexprNoVars_crossLeft (𝐂𝐚) r.program ((𝐂𝐚).side m) false Y)
  have hnoIP := varLetters_noVars ((𝐂𝐚).idPorts r.program Y) (cexprNoVars_idPorts (𝐂𝐚) r.program Y)
  have hnoT := readsAt_noVars (𝐂𝐚) r.program (lg i 0) [(𝐂𝐚).colourLetter ((𝐂𝐚).side m) true, (𝐂𝐚).colourLetter ((𝐂𝐚).side m) false]
    ((𝐂𝐚).wl m).length (fun o' a h1 h2 => hidT o' a h1 (by simpa using h2))
  -- the tree carries its variables at its target
  have hTV : TgtVars (𝐰𝐬) tm.1 := by
    refine treeMap_tgtVars (𝐂𝐚) r.program (𝐰𝐬) lg i ((𝐂𝐚).side m) (RTree.localWords (𝐂𝐚) ((𝐂𝐚).side m) t 2).1 ?_ ?_ t 2 tm.1 tm.2 htm
      (fun _ h => h)
    · intro j c hj hc
      have := occAt_eqDup_detached (𝐂𝐚) (𝐫𝐤) r (startsAux_runStarts (𝐂𝐚) (𝐫𝐤) r) hi hm
        (fun k => plusCatalogue_readoutWire_ne_colours X (routeBlocks X) (routeBanks X) ((𝐂𝐚).side m) k) hj c hc
      intro vb o
      rw [this]
      cases (𝐂𝐚).eqDup ((𝐂𝐚).side m) with
      | none => rfl
      | some kd => exact wrapOcc_noVars (𝐂𝐚) r.program _ kd _ _ (fun _ a _ => ⟨_, rfl⟩) vb o
    · intro k j kk hj _
      refine wrapOcc_varLetter_tgt (𝐂𝐚) r.program (𝐰𝐬) (lg i j) (hpiece i j) kk _ _ (fun o' a ho => ?_)
      have hw := legWords_of_mem_localWords (𝐂𝐚) (𝐫𝐤) r hi hm hj
      have ho0 : o' = 0 := by simpa using ho
      subst ho0
      exact ⟨_, stdLegS_runStarts_colour (𝐂𝐚) (𝐫𝐤) r hw (s := ((𝐂𝐚).side m)) (c := false) (by simp)
        (fwdOut_src (𝐂𝐚) (𝐫𝐤) r hw (by simp)) a⟩
  -- the position of the node and its target
  have hcolT := colourPort_length (Cat := 𝐂𝐚) (ws := r.program) ((𝐂𝐚).colourLetter_mem ((𝐂𝐚).side m) true)
  have hcolF := colourPort_length (Cat := 𝐂𝐚) (ws := r.program) ((𝐂𝐚).colourLetter_mem ((𝐂𝐚).side m) false)
  obtain ⟨iE, hEpos⟩ := ctxHole_posAtL hH (PosAtL.refl (outP := outPC (concTL X) (𝐐).X (𝐰𝐬))
    (ρ := (1 : Equiv.Perm 𝐕)) (c := Kc.fillL))
  -- the two kinds of variables
  simp only [varLetters, List.mem_append] at hv
  rcases hv with hv | hv
  · -- a reader on the source of the inclusion
    have hv' : (x₀, v) ∈ varLetters ((𝐂𝐚).readsAt r.program (lg i 0) 0 ((𝐂𝐚).wl m)) vbE oE := by
      simp only [PlusCatalogue.wrapOcc, varLetters, List.mem_append] at hv
      rcases hv with hv | hv | hv
      · exact hv
      · simp [varLetters] at hv
      · rw [hnoT] at hv; simp at hv
    obtain ⟨hx2, ⟨b, hb⟩, hs'⟩ := readsAt_varLetter_src (𝐂𝐚) r.program (𝐰𝐬) (lg i 0) _ 0 _ _ hsrcI hv'
    obtain ⟨⟨x', bx⟩, hx', hxe⟩ := List.mem_map.mp hs'
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hx'
    obtain ⟨s₀, w₀, hc, hw⟩ := ctxHole_bnd_leaves (𝐐).X hH hE (b := true) (j := j) (x := (x₀.1, 0))
      (by simp only at hxe; simp [holeBnd, runSrc, PlusCatalogue.wrapOcc, hj, hxe])
    have hbl : (x₀.1, CExpr.read b) ∈ leavesFrom Kc.fillL 0 := leavesFrom_ctxHole hH
      (by simp only [leavesFrom, PlusCatalogue.wrapOcc]; exact List.mem_append_left _ (List.mem_append_left _ hb))
    exact ⟨(.read x₀.1, true) :: s₀, w₀, ⟨(x₀.1, 0), ⟨⟨b, Or.inl hbl⟩, Prod.ext rfl hx2, rfl⟩, hc⟩, hw⟩
  · -- a letter of the target of the tree
    simp only [varLetters, List.mem_append, hnoOne, hnoTwo, hnoCL, hnoIP, List.not_mem_nil, false_or,
      or_false] at hv
    have htv := hTV _ _ hv
    obtain ⟨⟨z, a⟩, hz, hzx⟩ := List.mem_map.mp htv
    simp only at hzx
    subst hzx
    obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp hz
    have hbY := kit_portOK_dualItems X (routeBlocks X) (routeBanks X) r.program ((𝐂𝐚).side m) t l htree hl
    have hYs : ∀ p ∈ Y, p.1 < (𝐂𝐚).n1 r.program := fun p hp => (hbY p hp).1
    -- the length of the target of the tree
    have hEe := ctxHole_expands (𝐐).X hH (by rw [hE]; rfl)
    have hrest := (expandVars_comp_isSome (X := (𝐐).X) (ws := (𝐰𝐬)) hEe).2
    have hlen := length_runTgt_runSrc_comp (𝐐).X hrest 0 0
    have hinL := inLen_crossLeftRev (𝐂𝐚) r.program ((𝐂𝐚).side m) false hcolF Y.reverse
      (fun q' h => catAddr_after_length (𝐂𝐚) r.program ((𝐂𝐚).side m) false q' (hYs q' (List.mem_reverse.mp h)))
    rw [railPortsLen_reverse] at hinL
    have hql : q < railPortsLen (𝐂𝐚) r.program Y := by
      have h1 := (List.getElem?_eq_some_iff.mp hq).1
      rw [length_runTgt_shift _ _ 0] at h1
      simp only [runTgt, runSrc, List.length_append, lettersAt, List.length_map, List.length_range, hcolT, hcolF,
        PlusCatalogue.crossLeft, length_runSrc, hinL] at hlen
      rw [length_runTgt_shift _ _ 0] at hlen
      have ews : Record.tws (𝐂𝐚) (𝐫𝐤) r = (𝐂𝐚).plusProgram r.program := rfl
      rw [ews] at hlen h1
      rw [hcolT, hcolF, hinL] at hlen
      omega
    have htwoL := occAt_eqTwo_lens (𝐂𝐚) r.program (fun _ _ => (𝐂𝐚).idLegs r.program) i 0 (some ktwo)
      ((𝐂𝐚).colourLetter ((𝐂𝐚).side m) true) ((𝐂𝐚).colourLetter ((𝐂𝐚).side m) false) rfl (fun o => by
        simp [PlusCatalogue.idLegs, inLen, portWordAt, (𝐂𝐚).word_leafAddr r.program _
          (leaf_colourLetter_mem (𝐂𝐚) _ _)])
    obtain ⟨b, sT, hb, hch, -⟩ := detachedTree_chain (𝐂𝐚) r.program (concTL X) (𝐜𝐨𝐝𝐞)
      (fun _ g => g) (inPC (concTL X) (𝐐).X (𝐰𝐬)) (outPC (concTL X) (𝐐).X (𝐰𝐬)) (𝐐).X (fun _ => rfl) ((𝐂𝐚).side m) _ _ tm.1 _ Y
      hYs htwoL.1 htwoL.2 hEpos [] hql (by
        have h := hq
        simp only [show leafCount (CExpr.identity (S := (𝐐).R.signature) ((𝐂𝐚).colourPort r.program ((𝐂𝐚).side m) true)) = 1
          from rfl, Nat.add_assoc] at h
        exact h)
    obtain ⟨s₀, w₀, hc, hw⟩ := ctxHole_bnd_leaves (𝐐).X hH hE (b := false) (j := q) hb
    exact ⟨revSteps sT ++ s₀, w₀, letterChainOK_append _ _ _ _ _ _ _
      (letterChainOK_rev (plusPasses (𝐰𝐬)) Kc.fillL sT b _ hch) hc, hw⟩

end Kit

end SymPlGH.Paper.Section14Record
