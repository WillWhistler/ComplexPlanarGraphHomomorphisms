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

/-!
# The added readers of the private expression carry the printed values at the closed records of the run (Section
14.10, Lemmas 14.46 and 14.47; Lemma 14.37)

At a closed record at the end of the run of Lemma 14.23, at a context of `D⁺` and the evaluation expression matched
along the public flow, at a private tuple filled from a public tuple `yP` by the values `w` at the added positions,
every added reader is reached from a kept reader by a chain with share steps moving its slot to its value, when the
values at the added positions are those printed at the legs read backwards of their ranks (`privAdded_route`): the
values are printed along chains of `D⁺` (`printsLegs_concrete`), which are chains with share steps of the evaluation
expression with the same moves (`addedChains_ctx`); a kept reader carries the label of its public variable
(`privVarOf_root_outcome`, `getElem?_fillTuple_privVarOf`), an added one its value (`getElem?_fillTuple_added`).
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

/-- **The added readers of the private expression carry the printed values at a closed record of the run** (Lemmas
14.46 and 14.47; Lemma 14.37), at a context `Kc` of `D⁺` and the evaluation expression
matched along the public flow at the public tuple `yP` and the private tuple filled from it by the values `w`: when
the values `w` at the added positions are printed at the legs read backwards of their ranks, the chains inside the
holes from their letters to their boundary letters have corresponding chains with share steps (`hseg`, `hsegS`), every
corresponding start of a public reader inside a hole is a reader of its private variable (`hvar`) and a chain from it
leaves its hole (`hjoin`), and the letter of the leg of the rank of an added position lies inside a hole with every
corresponding start a letter of the added position (`hend`), every added reader is reached from a kept reader by a chain
with share steps moving its slot to its value. -/
theorem privAdded_route (S : Section14Concrete X Cp) {x : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run x).outcome = some (r, root)) (Kc : SiteCtx (𝐐).R.signature) (hKL : Kc.fillL = 𝐃𝐩)
    (hKR : Kc.fillR = 𝐞𝐯) (hHO : Kc.HolesOK (𝐒𝐒))
    {couponOutL : Equiv.Perm 𝐕 → Fin (𝐐).R.signature.coupons → (plusTDatum X 𝐑 𝐱).Perms → TSel (𝐐).R.readerCount →
      TSel (𝐐).R.readerCount} {carries : Fin (𝐐).R.signature.coupons → Bool}
    {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → Equiv.Perm 𝐕 → List (Fin 𝐝) → TSel (𝐐).R.readerCount →
      TSel (𝐐).R.readerCount} {tP tR : List (Fin 𝐝)}
    (dflt : Fin 𝐝) (yP w : List (Fin 𝐝)) (hyl : yP.length = nVars (𝐃𝐩))
    (hM : CtxMatch (concTL X) (concReaders X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) couponOutL carries (𝐐).X (𝐗) (𝐰𝐬) (𝐰𝐬𝐩)
      (𝐜𝐮) (𝐜𝐮) tabF tabF' yP (𝐲𝐩) tP tR Kc 0 0 0 0 1 [])
    (hseg : ∀ (e e' : CExpr (𝐐).R.signature) (vbE vbE' : ℕ) (ρE : Equiv.Perm 𝐕) (oE oE' : ℕ),
      CtxHole (concTL X) (𝐐).X (𝐰𝐬) Kc 0 0 1 0 0 e e' vbE vbE' ρE oE oE' →
      ∀ (bu bv : Bool) (ju jv : ℕ) (u v u' v' : ℕ × ℕ) (s : List (FlowStep × Bool)),
        holeBnd (𝐰𝐬) e oE bu ju = some u → holeBnd (𝐰𝐬) e oE bv jv = some v →
        holeBnd (𝐰𝐬𝐩) e' oE' bu ju = some u' → holeBnd (𝐰𝐬𝐩) e' oE' bv jv = some v' →
        LetterChainIn (ws := (𝐰𝐬)) (passes := (plusPasses (𝐰𝐬))) (fun z => oE ≤ z.1 ∧ z.1 < oE + leafCount e) Kc.fillL u s v →
        ∃ s', LetterChainS (plusSm X 𝐑 𝐱) (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) (privPasses X 𝐑 (coreLeafL (𝐤)) (𝐰𝐬𝐩))
            (privTabTurns (plusTrLabel X 𝐑) (coreStripL (𝐤)) (coreLeafL (𝐤)) (𝐰𝐬𝐩)) Kc.fillR u' s' v' ∧
          (holeCorr (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (𝐗) (𝐰𝐬𝐩) ρE e' vbE' (𝐲𝐩) bv jv)⁻¹ *
              chainTransportS (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (inPC (concTL X) (𝐗) (𝐰𝐬𝐩)) (outPC (concTL X) (𝐗) (𝐰𝐬𝐩))
                (𝐗) (𝐰𝐬𝐩) 1 Kc.fillR (𝐲𝐩) s' *
              holeCorr (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (𝐗) (𝐰𝐬𝐩) ρE e' vbE' (𝐲𝐩) bu ju =
            (holeCorr (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (𝐐).X (𝐰𝐬) ρE e vbE yP bv jv)⁻¹ *
              chainTransport (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (inPC (concTL X) (𝐐).X (𝐰𝐬)) (outPC (concTL X) (𝐐).X (𝐰𝐬))
                (𝐐).X (𝐰𝐬) 1 Kc.fillL yP s *
              holeCorr (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (𝐐).X (𝐰𝐬) ρE e vbE yP bu ju)
    (StartCorr : ℕ × ℕ → ℕ × ℕ → Prop)
    (hsegS : ∀ (e e' : CExpr (𝐐).R.signature) (vbE vbE' : ℕ) (ρE : Equiv.Perm 𝐕) (oE oE' : ℕ),
      CtxHole (concTL X) (𝐐).X (𝐰𝐬) Kc 0 0 1 0 0 e e' vbE vbE' ρE oE oE' →
      ∀ (u : ℕ × ℕ) (bv : Bool) (jv : ℕ) (v v' : ℕ × ℕ) (s : List (FlowStep × Bool)),
        oE ≤ u.1 → u.1 < oE + leafCount e → holeBnd (𝐰𝐬) e oE bv jv = some v → holeBnd (𝐰𝐬𝐩) e' oE' bv jv = some v' →
        LetterChainIn (ws := (𝐰𝐬)) (passes := (plusPasses (𝐰𝐬))) (fun z => oE ≤ z.1 ∧ z.1 < oE + leafCount e) Kc.fillL u s v →
        ∃ u' s', StartCorr u u' ∧ LetterChainS (plusSm X 𝐑 𝐱) (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) (privPasses X 𝐑 (coreLeafL (𝐤)) (𝐰𝐬𝐩))
            (privTabTurns (plusTrLabel X 𝐑) (coreStripL (𝐤)) (coreLeafL (𝐤)) (𝐰𝐬𝐩)) Kc.fillR u' s' v' ∧
          (holeCorr (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (𝐗) (𝐰𝐬𝐩) ρE e' vbE' (𝐲𝐩) bv jv)⁻¹ *
              chainTransportS (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (inPC (concTL X) (𝐗) (𝐰𝐬𝐩)) (outPC (concTL X) (𝐗) (𝐰𝐬𝐩))
                (𝐗) (𝐰𝐬𝐩) 1 Kc.fillR (𝐲𝐩) s' =
            (holeCorr (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (𝐐).X (𝐰𝐬) ρE e vbE yP bv jv)⁻¹ *
              chainTransport (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (inPC (concTL X) (𝐐).X (𝐰𝐬)) (outPC (concTL X) (𝐐).X (𝐰𝐬))
                (𝐐).X (𝐰𝐬) 1 Kc.fillL yP s)
    (hvar : ∀ (x₀ : ℕ × ℕ) (v : ℕ), (x₀, v) ∈ varLetters Kc.fillL 0 0 →
      ∀ (e e' : CExpr (𝐐).R.signature) (vbE vbE' : ℕ) (ρE : Equiv.Perm 𝐕) (oE oE' : ℕ),
      CtxHole (concTL X) (𝐐).X (𝐰𝐬) Kc 0 0 1 0 0 e e' vbE vbE' ρE oE oE' → oE ≤ x₀.1 → x₀.1 < oE + leafCount e →
      ∀ u', StartCorr x₀ u' → (u', Record.privVarOf (𝐬𝐫𝐜𝐬) v) ∈ varLetters Kc.fillR 0 0)
    (hjoin : ∀ (x₀ : ℕ × ℕ) (v : ℕ), (x₀, v) ∈ varLetters Kc.fillL 0 0 →
      ∀ (e e' : CExpr (𝐐).R.signature) (vbE vbE' : ℕ) (ρE : Equiv.Perm 𝐕) (oE oE' : ℕ),
      CtxHole (concTL X) (𝐐).X (𝐰𝐬) Kc 0 0 1 0 0 e e' vbE vbE' ρE oE oE' → oE ≤ x₀.1 → x₀.1 < oE + leafCount e →
      ∃ s₀ w₀, LetterChainOK (𝐰𝐬) (plusPasses (𝐰𝐬)) Kc.fillL x₀ s₀ w₀ ∧ ¬ (oE ≤ w₀.1 ∧ w₀.1 < oE + leafCount e))
    (hend : ∀ j, (∃ x, (x, j) ∈ varLetters Kc.fillR 0 0) → (𝐬𝐫𝐜𝐬)[j]? = some none →
      addedRank (𝐬𝐫𝐜𝐬) j < (Record.bwdLegs (𝐂𝐚) (𝐫𝐤) r).length ∧
      ∃ (e e' : CExpr (𝐐).R.signature) (vbE vbE' : ℕ) (ρE : Equiv.Perm 𝐕) (oE oE' : ℕ),
        CtxHole (concTL X) (𝐐).X (𝐰𝐬) Kc 0 0 1 0 0 e e' vbE vbE' ρE oE oE' ∧
        oE ≤ (Record.bwdLegLetter (𝐂𝐚) (𝐫𝐤) r (addedRank (𝐬𝐫𝐜𝐬) j)).1 ∧
        (Record.bwdLegLetter (𝐂𝐚) (𝐫𝐤) r (addedRank (𝐬𝐫𝐜𝐬) j)).1 < oE + leafCount e ∧
        ∀ z', StartCorr (Record.bwdLegLetter (𝐂𝐚) (𝐫𝐤) r (addedRank (𝐬𝐫𝐜𝐬) j)) z' → (z', j) ∈ varLetters Kc.fillR 0 0)
    (a₀ : Fin (𝐐).R.letters) (hR : ReadsRange (𝐃𝐩) yP)
    (hwP : ∀ j, (𝐬𝐫𝐜𝐬)[j]? = some none →
      w[j]? = some (pvClosed (𝐂𝐚) (𝐫𝐤) r (concTL X) (concHτ X) (𝐜𝐨𝐝𝐞) a₀ dflt yP (addedRank (𝐬𝐫𝐜𝐬) j))) :
    ∀ j, (∃ x, (x, j) ∈ varLetters Kc.fillR 0 0) → (𝐬𝐫𝐜𝐬)[j]? = some none →
      ∃ (j₀ : ℕ) (x₀ x₁ : ℕ × ℕ) (s : List (Option FlowStep × Bool)),
        (𝐬𝐫𝐜𝐬)[j₀]? ≠ some none ∧ (x₀, j₀) ∈ varLetters Kc.fillR 0 0 ∧
        LetterChainS (plusSm X 𝐑 𝐱) (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) (privPasses X 𝐑 (coreLeafL (𝐤)) (𝐰𝐬𝐩))
          (privTabTurns (plusTrLabel X 𝐑) (coreStripL (𝐤)) (coreLeafL (𝐤)) (𝐰𝐬𝐩)) Kc.fillR x₀ s x₁ ∧
        (x₁, j) ∈ varLetters Kc.fillR 0 0 ∧
        ((𝐲𝐩)[j]?).map Fin.val = some (chainTransportS (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (inPC (concTL X) (𝐗) (𝐰𝐬𝐩))
          (outPC (concTL X) (𝐗) (𝐰𝐬𝐩)) (𝐗) (𝐰𝐬𝐩) 1 Kc.fillR (𝐲𝐩) s (slotVal (𝐲𝐩) j₀)) := by
  obtain ⟨hcl, -, -, -, hinv, hplus, -, -, hlt, hs0, ht0⟩ := S.pieces.outcome_spec h
  obtain ⟨hwt, hcov, hroot, -⟩ := outcome_facts (𝐂𝐚) (𝐫𝐤) hinv hplus hcl
  have hsQ := plusRoot_outcome X Cp.tagPeriod hinv hplus hcl
  obtain ⟨E, ps, hEP⟩ := Record.plusWith_closes (𝐂𝐚) (𝐬𝐭) (𝐫𝐤) r
    (plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X) r.program)
    (plusCatalogue_oldWords X (routeBlocks X) (routeBanks X) r.program) hwt hcov hroot ⟨hs0, ht0⟩
  obtain ⟨more, hmore⟩ := evalProgram_eq_append (𝐂𝐚) (𝐄) (𝐫𝐤) r
  have hEp : CExpr.expandVars (plusX X 𝐑 𝐱) (𝐰𝐬) Kc.fillL = some (⟨[], [], E⟩, ps) := by rw [hKL]; exact hEP
  obtain ⟨-, -, hcrossP, hfree⟩ := privCtx_premises X (routeBlocks X) (routeBanks X) (𝐰𝐬𝐩) Kc (𝐰𝐬) more hmore hEp
    (holesNotAtoms_specSite (𝐂𝐚) (𝐄) (𝐫𝐤) r _ hHO)
  have hσ : ∀ s c, (concTL X).σ ((𝐐).X.letterOf ((𝐂𝐚).colourLetter s c)) = 1 := fun s c => by
    rw [kitCatalogue_colourLetter X (routeBlocks X) (routeBanks X) s c]
    exact kit_sigma_colour X 𝐑 𝐱 s c
  have hSiteT : ∀ (e e' : CExpr (𝐐).R.signature) (l : ℕ) (s t : ℕ × Bool), (𝐒𝐒) e e' → e' = .table l s t →
      l = plusTrLabel X 𝐑 := fun e e' l s t hS he =>
    specSite_not_table (𝐂𝐚) (𝐄) (𝐫𝐤) r _ (fun l : ℕ => l = plusTrLabel X 𝐑) e e' l s t hS he
  have hmem : ∀ (x₀ : ℕ × ℕ) (v : ℕ), (x₀, v) ∈ varLetters Kc.fillL 0 0 → some v ∈ (𝐬𝐫𝐜𝐬) := fun x₀ v hv => by
    rw [hKL] at hv
    exact kit_some_mem_siteFrom_of_varLetters X (concTL X) ((𝐐).code (1 : (plusTDatum X 𝐑 𝐱).Perms)) hσ (𝐫𝐤)
      (recordKit_detached_src_false X Cp.tagPeriod) r hinv.backward (fun l : ℕ => l = plusTrLabel X 𝐑) hcov hsQ
      (evalRoot_outcome X Cp.tagPeriod hinv hplus hcl) (Option.isSome_iff_exists.mpr ⟨_, hEP⟩) hv
  have hvlt : ∀ (x₀ : ℕ × ℕ) (v : ℕ), (x₀, v) ∈ varLetters Kc.fillL 0 0 → v < yP.length := fun x₀ v hv => by
    rw [hKL] at hv
    have hb := (varLetters_bounds (𝐃𝐩) 0 0 x₀ v hv).2.2.2
    rw [hyl]; omega
  have hP := printsLegs_concrete X S h a₀ dflt yP hR
  refine addedChains_ctx (privLetterOf_eq X (routeBlocks X) (routeBanks X)) hM hcrossP hfree hseg StartCorr hsegS
    (𝐬𝐫𝐜𝐬) (𝐲𝐩) (Record.bwdLegs (𝐂𝐚) (𝐫𝐤) r).length (Record.bwdLegLetter (𝐂𝐚) (𝐫𝐤) r)
    (pvClosed (𝐂𝐚) (𝐫𝐤) r (concTL X) (concHτ X) (𝐜𝐨𝐝𝐞) a₀ dflt yP) (addedRank (𝐬𝐫𝐜𝐬)) ?_ ?_ hend ?_ ?_
  · intro k hk
    erw [hKL]
    exact hP k hk
  · intro j hj
    have hw := hwP j hj
    rw [getElem?_fillTuple_added dflt _ yP w hj (List.getElem?_eq_some_iff.mp hw).1]
    exact hw
  · intro x₀ i hx hv
    have H := privVarOf_root_outcome X Cp.tagPeriod hinv hplus hcl hSiteT Kc hHO hKL hKR x₀ i hx hv
    erw [hKL, hKR] at H
    refine ⟨by erw [H.1]; simp, ?_⟩
    erw [← H.2.2]
    exact getElem?_fillTuple_privVarOf dflt _ yP w (hmem x₀ i hv) (hvlt x₀ i hv)
  · intro x₀ i e e' vbE vbE' ρE oE oE' hH h1 h2 hv
    refine ⟨hjoin x₀ i hv e e' vbE vbE' ρE oE oE' hH h1 h2, Record.privVarOf (𝐬𝐫𝐜𝐬) i, ?_,
      getElem?_fillTuple_privVarOf dflt _ yP w (hmem x₀ i hv) (hvlt x₀ i hv),
      hvar x₀ i hv e e' vbE vbE' ρE oE oE' hH h1 h2⟩
    rw [privVarOf_spec (hmem x₀ i hv)]
    simp

end Kit

end SymPlGH.Paper.Section14Record
