module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxSlotFollowsLeafPriv
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxSlotFollowsStripRoute
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxHoleLeavesKit

/-!
# The turn tuple of the private oracle at the values of the decorations, slot by slot (Section 14.10,
Lemma 14.47; Lemma 14.37, Lemma 14.43)

Every reference slot of the private turn data is carried off the holes of the context of the sites, at a far letter of
a strip in a hole, or at a letter of a leaf of an island core in a hole (`kit_holeCoord`). At each such slot the label
is the start variable of its walk and a bijection following its value carries a typed letter of that variable to the
sort of the letter of the slot (`kit_slotFollows_offSite_printed`, `slotFollows_strip`, `slotFollows_decoderLeaf`), and
the label is at a private copy of a reader variable of `D⁺` or at an added variable (`privVarOf_or_added_outcome`). So
the turn tuple read from the turn oracle of the converted tuple is at the values of the decorations
(`privTurnValues_route_cases`), under the context of the sites of the run.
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

set_option maxHeartbeats 4000000 in
attribute [local irreducible] plusCore plusTD in
/-- **The turn tuple of the private oracle at a closed record of the run is at the values of the decorations**, slot by
slot (Lemma 14.47): `privTurnValues_route` with its slots carried off the
holes of the context of the sites, at the strips and at the leaves of the island cores in its holes. -/
theorem privTurnValues_route_cases {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D}
    {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (dflt : Fin 𝐝) (yP w : List (Fin 𝐝)) (hyl : yP.length = nVars (𝐃𝐩))
    (hyC : ∀ (v : ℕ) (a' : Fin (𝐐).R.letters), (CExpr.varKinds (𝐃𝐩))[v]? = some (some a') →
      ∃ yv : Fin 𝐝, yP[v]? = some yv ∧ yv.val < (𝐐).R.readerCount a')
    {Ctx : Type} (cb : BitEncoding Ctx)
    (exprDecoP : Program Ctx (CExpr (plusRD X 𝐑 𝐱).signature × DecoProgram) cb
      (prodBitEncoding compressBits decoProgramBits))
    (letterP : Program (ℕ × Bool) ℕ SymPlGH.Record.Direct.CompileProg.PB SymPlGH.Record.Direct.CompileProg.NB)
    (letter_run : ∀ x, letterP.run x = ((𝐗).letterOf x).val)
    (LvP : Program (Ctx × List (Fin 𝐝)) (List 𝐕𝐕) 𝐂𝐘 (listBitEncoding (valB 𝐕𝐕)))
    (MP : Program (Ctx × List (Fin 𝐝)) ℕ 𝐂𝐘 SymPlGH.Record.Direct.CompileProg.NB)
    (tokP : Program (Ctx × List (Fin 𝐝)) (List CToken) 𝐂𝐘 (listBitEncoding ctokenBits))
    (wsP : Program (Ctx × List (Fin 𝐝)) WordProgram 𝐂𝐘 (listBitEncoding wordNodeBits))
    (pdP : Program (Ctx × List (Fin 𝐝)) DecoProgram 𝐂𝐘 decoProgramBits)
    (turnsP : Program (Ctx × List (Fin 𝐝)) (List (ℕ × DecoSel (plusRD X 𝐑 𝐱) ℕ)) 𝐂𝐘
      (listBitEncoding (prodBitEncoding SymPlGH.Record.Direct.CompileProg.NB
        (EvenProg.decoSelBits (R := plusRD X 𝐑 𝐱) SymPlGH.Record.Direct.CompileProg.NB))))
    (leafFP : Program ℕ Bool SymPlGH.Record.Direct.CompileProg.NB SymPlGH.Record.Direct.CompileProg.BB)
    (hleafC : ∀ l, leafFP.run l = coreLeafL (𝐤) l) (vals₀ : ℕ → (plusRD X 𝐑 𝐱).Perms) (x' : Ctx)
    (hrun : exprDecoP.run x' = ((𝐞𝐯), (𝐏𝐪)))
    (hturnsR : turnsP.run (x', 𝐲𝐩) = privTurns (Record.evalProgram (𝐂𝐚) (𝐄) (𝐫𝐤) r) (routeRail X)
      (𝐂𝐚).transLabel (coreStripL (𝐤)) (coreLeafL (𝐤))
      (Record.privCopyBase (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) (coreLeafL (𝐤))
        (Record.privVarOf (𝐬𝐫𝐜𝐬)) r)
      (privDecoPrefix (Record.privPlusDeco (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) (Record.privVarOf (𝐬𝐫𝐜𝐬)) r)
        (Record.privIsl (𝐂𝐚) (𝐄) (𝐫𝐤) r)).length (𝐞𝐯))
    (hLv : LvP.run (x', 𝐲𝐩) = 𝐕𝐪) (hM : MP.run (x', 𝐲𝐩) = (𝐏𝐪).length) (htok : tokP.run (x', 𝐲𝐩) = (𝐞𝐯).tokens)
    (hws : wsP.run (x', 𝐲𝐩) = eraseDecorated (𝐏𝐪)) (hpd : pdP.run (x', 𝐲𝐩) = 𝐏𝐪)
    (hY : ∀ e ∈ wordNodesFrom (𝐞𝐯) 0 0, ∀ l s t, e.2.2 = .table l s t →
      l ≠ (𝐂𝐚).transLabel → coreStripL (𝐤) l = true → ∃ hh o q,
        Record.privStripSite (𝐂𝐚) (𝐄) (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) r e.1 = some (hh, o, .cup q) ∧
        q.1 < (Record.plusDecoProgram (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r).length ∧
        portWordAt (eraseDecorated (Record.plusDecoProgram (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r)) q =
          stripWord (portWordAt (Record.evalProgram (𝐂𝐚) (𝐄) (𝐫𝐤) r) t))
    (NT : NodeTables (plusRD X 𝐑 𝐱).signature)
    {e' : OExpr (𝐐).R.signature [] []} {ps' : List ℕ}
    (hE : CExpr.expandVars (𝐗) (𝐰𝐬𝐩) (𝐞𝐯) = some (⟨[], [], e'⟩, ps'))
    (hForced : ForcedOK (𝐬𝐫𝐜𝐬𝐅) yP)
    (couponOutL : Equiv.Perm 𝐕 → Fin (𝐐).R.signature.coupons → (plusTDatum X 𝐑 𝐱).Perms → TSel (𝐐).R.readerCount →
      TSel (𝐐).R.readerCount) (carries : Fin (𝐐).R.signature.coupons → Bool)
    {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → Equiv.Perm 𝐕 → List (Fin 𝐝) → TSel (𝐐).R.readerCount →
      TSel (𝐐).R.readerCount} {tt tt' : List (Fin 𝐝)} {σ : TSel (𝐐).R.readerCount}
    (Kc : SiteCtx (𝐐).R.signature) (hKL : Kc.fillL = 𝐃𝐩) (hKR : Kc.fillR = 𝐞𝐯) (hHO : Kc.HolesOK (𝐒𝐒))
    (hStrip : Record.StripSiteCtx (𝐂𝐚) (𝐄) (𝐫𝐤) (𝐬𝐭) r Kc)
    (hMc : CtxMatch (concTL X) (concReaders X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) couponOutL carries (𝐐).X (𝐗) (𝐰𝐬) (𝐰𝐬𝐩) (𝐜𝐮) (𝐜𝐮)
      tabF tabF' yP (𝐲𝐩) tt tt' Kc 0 0 0 0 1 σ)
    (StartCorr : ℕ × ℕ → ℕ × ℕ → Prop)
    (hsegS : ∀ (e e' : CExpr (𝐐).R.signature) (vbE vbE' : ℕ) (ρE : Equiv.Perm 𝐕) (oE oE' : ℕ),
      CtxHole (concTL X) (𝐐).X (𝐰𝐬) Kc 0 0 1 0 0 e e' vbE vbE' ρE oE oE' →
      ∀ (u : ℕ × ℕ) (bv : Bool) (jv : ℕ) (v v' : ℕ × ℕ) (s : List (FlowStep × Bool)),
        oE ≤ u.1 → u.1 < oE + leafCount e → holeBnd (𝐰𝐬) e oE bv jv = some v → holeBnd (𝐰𝐬𝐩) e' oE' bv jv = some v' →
        LetterChainIn (ws := (𝐰𝐬)) (passes := (plusPasses (𝐰𝐬))) (fun z => oE ≤ z.1 ∧ z.1 < oE + leafCount e) Kc.fillL
          u s v →
        ∃ u' s', StartCorr u u' ∧ LetterChainS (plusSm X 𝐑 𝐱) (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) (𝐏𝐒) (𝐓𝐓) Kc.fillR u' s' v' ∧
          (holeCorr (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (𝐗) (𝐰𝐬𝐩) ρE e' vbE' (𝐲𝐩) bv jv)⁻¹ *
              chainTransportS (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (inPC (concTL X) (𝐗) (𝐰𝐬𝐩))
                (outPC (concTL X) (𝐗) (𝐰𝐬𝐩)) (𝐗) (𝐰𝐬𝐩) 1 Kc.fillR (𝐲𝐩) s' =
            (holeCorr (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (𝐐).X (𝐰𝐬) ρE e vbE yP bv jv)⁻¹ *
              chainTransport (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (inPC (concTL X) (𝐐).X (𝐰𝐬))
                (outPC (concTL X) (𝐐).X (𝐰𝐬)) (𝐐).X (𝐰𝐬) 1 Kc.fillL yP s)
    (hhole : ∀ (x₀ : ℕ × ℕ) (v : ℕ), (x₀, v) ∈ varLetters Kc.fillL 0 0 →
      ∀ (e e' : CExpr (𝐐).R.signature) (vbE vbE' : ℕ) (ρE : Equiv.Perm 𝐕) (oE oE' : ℕ),
      CtxHole (concTL X) (𝐐).X (𝐰𝐬) Kc 0 0 1 0 0 e e' vbE vbE' ρE oE oE' → oE ≤ x₀.1 → x₀.1 < oE + leafCount e →
      ∀ u', StartCorr x₀ u' → (u', Record.privVarOf (𝐬𝐫𝐜𝐬) v) ∈ varLetters Kc.fillR 0 0)
    (hS : ∀ (k o : ℕ) (N : CExpr (𝐐).R.signature), (k, o, N) ∈ wordNodesFrom (𝐞𝐯) 0 0 → Kc.OffAtR 0 o →
      ∃ k', (k', Kc.offMapR 0 0 o, N) ∈ wordNodesFrom (𝐃𝐩) 0 0 ∧
        Record.privSiteMap (𝐂𝐚) (𝐄) (𝐫𝐤) (𝐬𝐭) r (k, o, N) = some (k', Kc.offMapR 0 0 o, N))
    (hKt : CtxTags (Record.specNode r) (Record.SpecSiteK (𝐂𝐚) (𝐄) (𝐫𝐤)
      ((𝐂𝐚).stdLegS r.program (Record.fwdOut (𝐂𝐚) (𝐫𝐤) r) (𝐬𝐭)) r) Kc
      (Record.pubTags (𝐂𝐚) (𝐫𝐤) r) (Record.privTags (𝐂𝐚) (𝐄) (𝐫𝐤) (𝐬𝐭) r))
    (hw : ∀ j, (𝐬𝐫𝐜𝐬)[j]? = some none → RangeAt (𝐞𝐯) w j)
    {wc : List ℕ} (hwc : wc.length = nTurns (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) (𝐞𝐯)) :
    TurnValuesAt (TurnRefOK (fun _ => true) (𝐝𝐚𝐭𝐚)) (𝐤𝐢𝐧𝐝) wc ps' (svOf (𝐝𝐚𝐭𝐚))
      (turnValue (Equiv.Perm 𝐕) (plusTau X 𝐑 𝐱) (leafBase (𝐕𝐪).length) (𝐏𝐪) (𝐝𝐚𝐭𝐚) (𝐥𝐞𝐚𝐟𝐐)) (turnLit (𝐝𝐚𝐭𝐚)) (𝐲𝐩)
      (oracleTurns (fun a => readerCount_le_textLabelCount (plusTDatum X 𝐑 𝐱) a)
        (decoAlg (typedDecoProgram (concTL X) (plusLo X 𝐑 𝐱) (concTl X) (exprDecoP.run x').2)
          (tdReading (marksReading (plusLo X 𝐑 𝐱) (plusSlot0 X (routeBlocks X) (routeBanks X))
              ((privTupMarksP X (routeBlocks X) (routeBanks X) cb tokP).run (x', 𝐲𝐩)) (𝐲𝐩) vals₀)
            (plusTD X 𝐑 𝐱).lo (routeUntyped X 𝐑) (plusUntyped_readerCountT X 𝐑 𝐱)
            (fun h => ((privTupVzP X (routeBlocks X) (routeBanks X) cb LvP).run (x', 𝐲𝐩)).getD h 1)
            (exprDecoP.run x').2 (plusAct X 𝐑 𝐱)
            (fun i => ((privTupKappaP X (routeBlocks X) (routeBanks X) cb letterP letter_run LvP tokP wsP pdP).run
              (x', 𝐲𝐩)).getD i 1)))
        (plusTupOr X 𝐑 𝐱 (plusIslandTableI X (routeBlocks X) (routeBanks X)) (routeRail X) cb exprDecoP turnsP
          (privTupTvP X (routeBlocks X) (routeBanks X) cb LvP MP) leafFP x' (𝐲𝐩)) (𝐞𝐯) 0) := by
  have : @RecordDatum.PrincipalReaders (𝐐).L (plusTDatum X 𝐑 𝐱) := concPrincipal X
  obtain ⟨hcl, -, -, -, hinv, hplus, -, -, -, -, -⟩ := H.concrete.pieces.outcome_spec h
  obtain ⟨hwt, hcov, -, -⟩ := outcome_facts (𝐂𝐚) (𝐫𝐤) hinv hplus hcl
  have hsQ := plusRoot_outcome X Cp.tagPeriod hinv hplus hcl
  have hflat : (𝐂𝐚).flat r.program = flatD (routeBlocks X).wl r.program := rfl
  obtain ⟨more, hmore⟩ := eraseDecorated_privP0I (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤))
    (coreLeafL (𝐤)) (Record.privVarOf (𝐬𝐫𝐜𝐬)) r hflat
  have hports := Record.evalWith_portsBelow_kit X (routeBlocks X) (routeBanks X) (𝐫𝐤) (𝐬𝐭) r hwt hcov
  have hER : CExpr.expandVars (𝐗) (𝐰𝐬𝐩) Kc.fillR = some (⟨[], [], e'⟩, ps') := by rw [hKR]; exact hE
  refine privTurnValues_route X H h dflt yP w hyl hyC cb exprDecoP letterP letter_run LvP MP tokP wsP pdP turnsP
    leafFP hleafC vals₀ x' hrun hturnsR hLv hM htok hws hpd hY NT hE ?_ hw hwc
  intro m dl hmT hdm
  have hf : dl.2.2.1.2 = 0 ∧ ∃ (x₀ : ℕ × ℕ) (a a' : Fin (plusTDatum X 𝐑 𝐱).letters) (φ : Equiv.Perm ℕ),
      (x₀, dl.2.2.1.1) ∈ varLetters (𝐞𝐯) 0 0 ∧
      LeafEntry (concTL X) (inPC (concTL X) (𝐗) (𝐰𝐬𝐩)) (outPC (concTL X) (𝐗) (𝐰𝐬𝐩)) (𝐗) (𝐰𝐬𝐩) 1 (𝐞𝐯) 0 x₀ a ∧
      Follows φ (turnValue (Equiv.Perm 𝐕) (plusTau X 𝐑 𝐱) (leafBase (𝐕𝐪).length) (𝐏𝐪) (𝐝𝐚𝐭𝐚) (𝐥𝐞𝐚𝐟𝐐) m) a a' ∧
      (plusTDatum X 𝐑 𝐱).letterSort a' = (plusTDatum X 𝐑 𝐱).letterSort ((plusTD X 𝐑 𝐱).lo dl.2.1) := by
    by_cases hoff : ∃ x'', Kc.OffAtR 0 x''.1 ∧ (x'', m) ∈ turnLetters (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) (𝐓𝐓) Kc.fillR 0 0 ∧
        CarrierAt (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) Kc.fillR x''
    · obtain ⟨x'', hx'', hxm, hcar⟩ := hoff
      have ho := kit_slotFollows_offSite_printed X H h yP hE hY Kc hKL hKR hMc hS hKt cb exprDecoP turnsP x' (𝐲𝐩)
        hrun hturnsR hmore hports hdm hx'' hxm hcar
      exact ⟨ho.1, ho.2.1⟩
    · have hmK : m < nTurns (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) Kc.fillR := by rw [hKR]; exact hmT
      obtain ⟨eH, eH', vbE, vbE', ρE, oE, oE', p, l, s, t, hH, hJe, hJR, hl, hcase⟩ :=
        kit_holeCoord X (routeBlocks X) (routeBanks X) (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) r
          (evalRoot_outcome X Cp.tagPeriod hinv hplus hcl) hsQ hStrip (concTL X) (𝐐).X (𝐰𝐬) hER hmK hoff
      rcases hcase with ⟨hs, j, hj, hjm⟩ | ⟨-, hd, k, hk, hkm⟩
      · exact (slotFollows_strip X H h couponOutL carries dflt yP w hyl hForced hE Kc hKL hKR hHO hStrip hMc
          StartCorr hsegS hhole hdm hH hJe hs hl hj hjm).1
      · have hJR' : (p, CExpr.table l s t) ∈ leavesFrom (𝐞𝐯) 0 := by rw [← hKR]; exact hJR
        have hkm' : ((p, (portWordAt (𝐰𝐬𝐩) s).length + k), m) ∈ turnLetters (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) (𝐓𝐓) (𝐞𝐯) 0 0 := by
          rw [← hKR]; exact hkm
        exact slotFollows_decoderLeaf X H h yP hE NT hdm hJR' hd hkm'
  obtain ⟨-, x₀, -, -, -, hv, -⟩ := id hf
  exact ⟨hf, privVarOf_or_added_outcome X H h hv⟩

end Kit

end SymPlGH.Paper.Section14Record
