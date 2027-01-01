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
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingLeafOrigin
public import SymPlGH.Paper.Section14RecordPlusEntryAddedRanksRoute
public import SymPlGH.Paper.Section14RecordPlusRunsChainTransferJoins

/-!
# The legs of the ranks of the added positions lie in holes at the closed records of the run (Section 14.10,
Lemmas 14.46 and 14.47; Lemma 14.37)

At a closed record at the end of the run of Lemma 14.23, at a context of `D⁺` and the evaluation expression whose holes
carry the special nodes with their tags, every added position `j` with a letter has a rank below the number of the legs
read backwards (`kit_addedReaders_ranks`), and the letter of the leg of its rank lies inside the hole of its node
(`bwdLegHoles`): the leaf of the leg is the leaf of the marker of the leg in the expansion of the node with markers,
which has as many leaves as the expansion of the node (`leafCount_legRel`). With a correspondence of starts taking the
letter of that leg to letters of `j`, this is the hypothesis `hend` of `privAdded_route` (`privAddedEnds_route`).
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

/-- **The legs of the ranks of the added positions lie in holes at a closed record of the run** (Lemmas 14.46 and
14.47; Lemma 14.37), at a context of `D⁺` and the evaluation expression whose holes carry
the special nodes with their tags: every added position `j` with a letter has its rank below the number of the legs
read backwards, the letter of the leg of its rank lies inside a hole, and, when every corresponding start of that letter
is a letter of `j` (`hSC`), so is every corresponding start. -/
theorem privAddedEnds_route (S : Section14Concrete X Cp) {x : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run x).outcome = some (r, root)) (Kc : SiteCtx (𝐐).R.signature) (hKL : Kc.fillL = 𝐃𝐩)
    {A' : List CToken}
    (hCT : CtxTags (Record.specNode r) (Record.SpecSiteK (𝐂𝐚) (𝐄) (𝐫𝐤) ((𝐂𝐚).stdLegS r.program
      (Record.fwdOut (𝐂𝐚) (𝐫𝐤) r) (𝐬𝐭)) r) Kc (Record.pubTags (𝐂𝐚) (𝐫𝐤) r) A')
    (StartCorr : ℕ × ℕ → ℕ × ℕ → Prop)
    (hSC : ∀ j, (∃ x, (x, j) ∈ varLetters Kc.fillR 0 0) → (𝐬𝐫𝐜𝐬)[j]? = some none →
      ∀ z', StartCorr (Record.bwdLegLetter (𝐂𝐚) (𝐫𝐤) r (addedRank (𝐬𝐫𝐜𝐬) j)) z' → (z', j) ∈ varLetters Kc.fillR 0 0) :
    ∀ j, (∃ x, (x, j) ∈ varLetters Kc.fillR 0 0) → (𝐬𝐫𝐜𝐬)[j]? = some none →
      addedRank (𝐬𝐫𝐜𝐬) j < (Record.bwdLegs (𝐂𝐚) (𝐫𝐤) r).length ∧
      ∃ (e e' : CExpr (𝐐).R.signature) (vbE vbE' : ℕ) (ρE : Equiv.Perm 𝐕) (oE oE' : ℕ),
        CtxHole (concTL X) (𝐐).X (𝐰𝐬) Kc 0 0 1 0 0 e e' vbE vbE' ρE oE oE' ∧
        oE ≤ (Record.bwdLegLetter (𝐂𝐚) (𝐫𝐤) r (addedRank (𝐬𝐫𝐜𝐬) j)).1 ∧
        (Record.bwdLegLetter (𝐂𝐚) (𝐫𝐤) r (addedRank (𝐬𝐫𝐜𝐬) j)).1 < oE + leafCount e ∧
        ∀ z', StartCorr (Record.bwdLegLetter (𝐂𝐚) (𝐫𝐤) r (addedRank (𝐬𝐫𝐜𝐬) j)) z' →
          (z', j) ∈ varLetters Kc.fillR 0 0 := by
  intro j hjx hj
  obtain ⟨hcl, -, -, -, hinv, hplus, -, -, -, -, -⟩ := S.pieces.outcome_spec h
  have hsQ := plusRoot_outcome X Cp.tagPeriod hinv hplus hcl
  obtain ⟨p, -, hk, -⟩ := kit_addedReaders_ranks X Cp.tagPeriod hinv hplus hcl (fun l : ℕ => l = plusTrLabel X 𝐑)
    ((𝐐).code (1 : (plusTDatum X 𝐑 𝐱).Perms)) j hj
  have hk' : addedRank (𝐬𝐫𝐜𝐬) j < (Record.bwdLegs (𝐂𝐚) (𝐫𝐤) r).length := hk
  refine ⟨hk', ?_⟩
  obtain ⟨i, jj, o, a, d, d', dT, vbE, vbE', oE, oE', ρE, q, -, -, hH, hd, -, hdT, hq, hol⟩ :=
    bwdLegHoles (𝐂𝐚) (𝐄) (𝐫𝐤) r hsQ (concTL X) (𝐐).X (𝐰𝐬) (1 : Equiv.Perm 𝐕) Kc hKL hCT _ hk'
  have hb : Record.bwdLegLetter (𝐂𝐚) (𝐫𝐤) r (addedRank (𝐬𝐫𝐜𝐬) j) = (oE + q, 0) := by
    unfold Record.bwdLegLetter
    rw [List.getElem?_eq_getElem hk']
    simp [hol]
  have hrel := nodePlus_legRel (𝐂𝐚) r.program (leg₁ := (𝐂𝐚).stdLegS r.program (Record.fwdOut (𝐂𝐚) (𝐫𝐤) r) (𝐬𝐭))
    (leg₂ := (𝐂𝐚).legTag r.program) (𝐫𝐤) (r.exprLegs (𝐫𝐤)) (env₁ := fun _ => none) (env₂ := fun _ => none)
    (fun _ => .none) i (r.exprs.getD i (.cup 0))
  rw [hd, hdT] at hrel
  have hlc : leafCount d = leafCount dT := by
    cases hrel with
    | some hr =>
        refine leafCount_legRel (fun c c' hc => ?_) hr
        obtain ⟨i', j', o', a', rfl, rfl⟩ := hc
        constructor
        · unfold PlusCatalogue.stdLegS PlusCatalogue.stdLeg
          split_ifs <;> trivial
        · trivial
  have hqb := leavesFrom_fst_bounds dT 0 hq
  refine ⟨d, d', vbE, vbE', ρE, oE, oE', hH, by rw [hb]; simp, by rw [hb]; simp only; omega, ?_⟩
  exact hSC j hjx hj

end Kit

end SymPlGH.Paper.Section14Record
