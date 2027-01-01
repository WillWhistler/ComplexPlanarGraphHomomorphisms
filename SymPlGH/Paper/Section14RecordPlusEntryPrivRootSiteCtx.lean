module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxRootSiteFrames
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxRootHoleStarts
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxRecordTags
public import SymPlGH.Paper.Section14RecordPlusEntryPrivTupEntriesConcrete

/-!
# The context of the sites of a closed record of the run (Section 14.10,
Lemmas 14.46 and 14.47; Lemma 14.37)

At a closed record at the end of the run, at a public tuple with the forced values of the comparison, `D⁺` and the
evaluation expression are the two fillings of one context of the sites matched along the public flow, with the tags of
its holes (`ctx_plus_eval_kitRail_tags_nil` at the frames of the sites, `route_siteFrame`), and the corresponding starts
of the readers and of the legs read backwards splice the chains inside its holes (`route_hpend_starts`):
`privSiteCtx_route`.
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
local notation "𝐬𝐫𝐜𝐬𝐅" => (siteFrom (𝐐).X (𝐰𝐬) (fun l : ℕ => l = plusTrLabel X (routeTyping X))
    (islandSitesB (kitForced X (routeBlocks X) (routeBanks X))
      ((𝐐).code (1 : (plusTDatum X (routeTyping X) (concExtra X)).Perms))) (𝐃𝐩) (𝐞𝐯)).2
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
local notation "𝐏𝐒" => privPasses X 𝐑 (coreLeafL (𝐤)) (𝐰𝐬𝐩)
set_option hygiene false in
local notation "𝐓𝐓" => privTabTurns (plusTrLabel X 𝐑) (coreStripL (𝐤)) (coreLeafL (𝐤)) (𝐰𝐬𝐩)
set_option hygiene false in
local notation "𝐥𝐢𝐟𝐭𝐬𝐪" => routeSlotLifts (plusCore X 𝐑 𝐱) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeRail X) (plusIslandTableI X (routeBlocks X) (routeBanks X)) (concTL X)
  (eraseDecorated (𝐏𝐪)) (𝐞𝐯)
set_option hygiene false in
local notation "𝐝𝐚𝐭𝐚" => turnDataL (concTL X) (𝐗).letterOf (concTl X) (concReaders X) (𝐭𝐮𝐫𝐧𝐬𝐪) (𝐥𝐢𝐟𝐭𝐬𝐪) (𝐏𝐪) (𝐞𝐯) 0

set_option hygiene false in
local notation "𝐂𝐘" => prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝))
set_option hygiene false in
local notation "𝐕𝐕" => (plusTDatum X 𝐑 𝐱).Perms ⋊[actHom (plusSlotTwist X 𝐑 𝐱).act (plusSlotTwist X 𝐑 𝐱).mul]
  Equiv.Perm 𝐕

set_option hygiene false in
local notation "𝐤𝐢𝐧𝐝" => fun j : ℕ => ((concTL X).liftKinds 1 e').getD j .unit
open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation
  SymPlGH.UnitEquation SymPlGH.Record SymPlGH.Core SymPlGH.Bridge


set_option hygiene false in
local notation "𝐭𝐅" => (concTL X).liftTabF I laws (concReaders X) (𝐐).X (𝐰𝐬) couponOutL
set_option hygiene false in
local notation "𝐭𝐅𝐫" => (concTL X).liftTabF I laws (concReaders X) (𝐗) (𝐰𝐬𝐩) couponOutL

set_option hygiene false in
/-- The corresponding starts of the readers and of the legs read backwards. -/
local notation "𝐒𝐂" => addedStartCorr Kc (𝐬𝐫𝐜𝐬) (Record.bwdLegLetter (𝐂𝐚) (𝐫𝐤) r) (addedRank (𝐬𝐫𝐜𝐬))

set_option maxHeartbeats 4000000 in
/-- **The context of the sites of a closed record of the run** (Lemmas 14.46 and 14.47;
Lemma 14.37): at a public tuple `yP` with the forced values of the comparison, `D⁺` and the evaluation expression are
the two fillings of a context whose holes carry the sites of the record and are the blocks of special nodes, with the
tags of its holes, matched along the public flow from the roots at the unit lift; on the common subterms the site map
is the leaf map of the context; and the corresponding starts of the readers and of the legs read backwards (`addedStartCorr`)
splice the chains inside every hole and take every reader inside a hole to a reader of its private copy. -/
theorem privSiteCtx_route {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D}
    {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    {mat : ∀ k, Matrix (WordIdx (concTL X).dim ((𝐐).R.signature.output k)) (WordIdx (concTL X).dim ((𝐐).R.signature.input k))
      (𝐐).L.K}
    (I : (concTL X).CouponImage mat) (laws : (plusTDatum X 𝐑 𝐱).Laws)
    (couponOutL : Equiv.Perm 𝐕 → Fin (𝐐).R.signature.coupons → (plusTDatum X 𝐑 𝐱).Perms → TSel (𝐐).R.readerCount →
      TSel (𝐐).R.readerCount) (carries : Fin (𝐐).R.signature.coupons → Bool)
    (dflt : Fin 𝐝) (yP w : List (Fin 𝐝)) (hyl : yP.length = nVars (𝐃𝐩)) (hForced : ForcedOK (𝐬𝐫𝐜𝐬𝐅) yP) :
    ∃ Kc : SiteCtx (𝐐).R.signature, Kc.fillL = 𝐃𝐩 ∧ Kc.fillR = 𝐞𝐯 ∧ Kc.HolesOK (𝐒𝐒) ∧
      Record.StripSiteCtx (𝐂𝐚) (𝐄) (𝐫𝐤) (𝐬𝐭) r Kc ∧
      CtxMatch (concTL X) (concReaders X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) couponOutL carries (𝐐).X (𝐗) (𝐰𝐬) (𝐰𝐬𝐩) (𝐜𝐮) (𝐜𝐮)
        (𝐭𝐅) (𝐭𝐅𝐫) yP (𝐲𝐩) [] [] Kc 0 0 0 0 1 [] ∧
      (∀ (k o : ℕ) (N : CExpr (𝐐).R.signature), (k, o, N) ∈ wordNodesFrom (𝐞𝐯) 0 0 → Kc.OffAtR 0 o →
        ∃ k', (k', Kc.offMapR 0 0 o, N) ∈ wordNodesFrom (𝐃𝐩) 0 0 ∧
          Record.privSiteMap (𝐂𝐚) (𝐄) (𝐫𝐤) (𝐬𝐭) r (k, o, N) = some (k', Kc.offMapR 0 0 o, N)) ∧
      CtxTags (Record.specNode r) (Record.SpecSiteK (𝐂𝐚) (𝐄) (𝐫𝐤)
        ((𝐂𝐚).stdLegS r.program (Record.fwdOut (𝐂𝐚) (𝐫𝐤) r) (𝐬𝐭)) r) Kc
        (Record.pubTags (𝐂𝐚) (𝐫𝐤) r) (Record.privTags (𝐂𝐚) (𝐄) (𝐫𝐤) (𝐬𝐭) r) ∧
        (∀ (e e' : CExpr (𝐐).R.signature) (vbE vbE' : ℕ) (ρE : Equiv.Perm 𝐕) (oE oE' : ℕ),
          CtxHole (concTL X) (𝐐).X (𝐰𝐬) Kc 0 0 1 0 0 e e' vbE vbE' ρE oE oE' →
          ∀ (u : ℕ × ℕ) (bv : Bool) (jv : ℕ) (v v' : ℕ × ℕ) (s : List (FlowStep × Bool)),
            oE ≤ u.1 → u.1 < oE + leafCount e → holeBnd (𝐰𝐬) e oE bv jv = some v →
            holeBnd (𝐰𝐬𝐩) e' oE' bv jv = some v' →
            LetterChainIn (ws := (𝐰𝐬)) (passes := (plusPasses (𝐰𝐬))) (fun z => oE ≤ z.1 ∧ z.1 < oE + leafCount e)
              Kc.fillL u s v →
            ∃ u' s', (𝐒𝐂) u u' ∧ LetterChainS (plusSm X 𝐑 𝐱) (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) (𝐏𝐒) (𝐓𝐓) Kc.fillR u' s' v' ∧
              (holeCorr (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (𝐗) (𝐰𝐬𝐩) ρE e' vbE' (𝐲𝐩) bv jv)⁻¹ *
                  chainTransportS (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (inPC (concTL X) (𝐗) (𝐰𝐬𝐩))
                    (outPC (concTL X) (𝐗) (𝐰𝐬𝐩)) (𝐗) (𝐰𝐬𝐩) 1 Kc.fillR (𝐲𝐩) s' =
                (holeCorr (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (𝐐).X (𝐰𝐬) ρE e vbE yP bv jv)⁻¹ *
                  chainTransport (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (inPC (concTL X) (𝐐).X (𝐰𝐬))
                    (outPC (concTL X) (𝐐).X (𝐰𝐬)) (𝐐).X (𝐰𝐬) 1 Kc.fillL yP s) ∧
        (∀ (x₀ : ℕ × ℕ) (v : ℕ), (x₀, v) ∈ varLetters Kc.fillL 0 0 →
          ∀ (e e' : CExpr (𝐐).R.signature) (vbE vbE' : ℕ) (ρE : Equiv.Perm 𝐕) (oE oE' : ℕ),
          CtxHole (concTL X) (𝐐).X (𝐰𝐬) Kc 0 0 1 0 0 e e' vbE vbE' ρE oE oE' → oE ≤ x₀.1 → x₀.1 < oE + leafCount e →
          ∀ u', (𝐒𝐂) x₀ u' → (u', Record.privVarOf (𝐬𝐫𝐜𝐬) v) ∈ varLetters Kc.fillR 0 0) ∧
        (∀ j, (∃ x, (x, j) ∈ varLetters Kc.fillR 0 0) → (𝐬𝐫𝐜𝐬)[j]? = some none →
          ∀ z', (𝐒𝐂) (Record.bwdLegLetter (𝐂𝐚) (𝐫𝐤) r (addedRank (𝐬𝐫𝐜𝐬) j)) z' → (z', j) ∈ varLetters Kc.fillR 0 0) := by
  obtain ⟨hcl, -, -, -, hinv, hplus, -, -, -, -, -⟩ := H.concrete.pieces.outcome_spec h
  obtain ⟨Kc, hKL, hKR, hHO, hStrip, hM, hS, hKt⟩ := ctx_plus_eval_kitRail_tags_nil X Cp.tagPeriod hinv hplus hcl
    (concTL X) I laws (concReaders X) couponOutL (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) carries (𝐜𝐮) (𝐜𝐮) dflt yP w hyl
    (route_siteFrame X H h I laws couponOutL dflt yP w hyl hForced [] [])
  exact ⟨Kc, hKL, hKR, hHO, hStrip, hM, hS, hKt,
    route_hsegS X H _ h rfl couponOutL carries dflt yP w hyl hForced
      (Option.isSome_iff_exists.mpr ⟨_, evalClosed_spec X H x h⟩) Kc hKL hKR hHO hStrip hM,
    addedStartCorr_hhole (T := concTL X) (X := (𝐐).X) (ws := 𝐰𝐬) Kc (𝐬𝐫𝐜𝐬) (Record.bwdLegLetter (𝐂𝐚) (𝐫𝐤) r)
      (addedRank (𝐬𝐫𝐜𝐬)) 1,
    addedStartCorr_end Kc (𝐬𝐫𝐜𝐬) (Record.bwdLegLetter (𝐂𝐚) (𝐫𝐤) r) (addedRank (𝐬𝐫𝐜𝐬))⟩

end Kit

end SymPlGH.Paper.Section14Record
