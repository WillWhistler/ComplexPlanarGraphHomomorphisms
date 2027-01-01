module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxRootRouteLeaves
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxRecordRailOracles
public import SymPlGH.Paper.Section14RecordPlusEntryPrivTupEntriesConcrete

/-!
# The private root kit at the closed expansion of the evaluation expression (Section 14.10,
Lemmas 14.46 and 14.47; Lemma 14.37)

`privRoot_hO_route_leafValues` at the closed expansion of the evaluation expression (`evalClosed_spec`), the start
variables and values of the turn coordinates those of the data of the turn slots of the private decorated program, and
the coordinates carrying no literal (`privRoot_hO_route_concrete`).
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
open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation
  SymPlGH.UnitEquation
open SymPlGH.Record.Direct.CompileProg (NB BB PB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (permsBits)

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
local notation "𝐤𝐢𝐧𝐝" => fun j : ℕ => ((concTL X).liftKinds 1 (evalClosedE X H x h)).getD j .unit
set_option hygiene false in
local notation "𝐤𝐢𝐧𝐝𝐏" => coordKind (concTL X) (outPC (concTL X) (𝐐).X (𝐰𝐬)) a₀ (𝐃𝐩) psC
set_option hygiene false in
local notation "𝐭𝐅" => (concTL X).liftTabF I laws (concReaders X) (𝐐).X (𝐰𝐬) couponOutL
set_option hygiene false in
local notation "𝐭𝐅𝐫" => (concTL X).liftTabF I laws (concReaders X) (𝐗) (𝐰𝐬𝐩) couponOutL

set_option hygiene false in
local notation "𝐑𝐓" => plusTDatum X (routeTyping X) (concExtra X)
set_option hygiene false in
local notation "𝐡𝐫𝐀" => fun a => readerCount_le_textLabelCount (plusTDatum X (routeTyping X) (concExtra X)) a
set_option hygiene false in
local notation "𝐃𝐢" => plusIslandC X (routeBlocks X) (routeBanks X) NT
set_option hygiene false in
local notation "𝐖𝐒" => eraseDecorated (exprDecoP.run xc).2
set_option hygiene false in
local notation "𝐏𝐓" => typedDecoProgram (concTL X) (plusLo X 𝐑 𝐱) (concTl X) (exprDecoP.run xc).2
set_option hygiene false in
local notation "𝐃𝐓" => tdReading (marksReading (plusLo X 𝐑 𝐱) slot0 (marksProgram.run (xc, ys)) ys vals₀)
  (plusTD X 𝐑 𝐱).lo (routeUntyped X 𝐑) (plusUntyped_readerCountT X 𝐑 𝐱) (fun h => (vzP.run (xc, ys)).getD h 1)
  (exprDecoP.run xc).2 (plusAct X 𝐑 𝐱) (fun i => (kappaP.run (xc, ys)).getD i 1)
set_option hygiene false in
local notation "𝐀𝐫" => decoAlg 𝐏𝐓 𝐃𝐓
set_option hygiene false in
local notation "𝐎𝐫" => plusTupOr X 𝐑 𝐱 (plusIslandTableI X (routeBlocks X) (routeBanks X)) (routeRail X) cb exprDecoP
  turnsProgram tvP leafFP xc ys
set_option hygiene false in
local notation "𝐐𝐫" => fun (g : CExpr (plusRD X 𝐑 𝐱).signature) (σ : DecoSel 𝐑𝐓 𝐑𝐓.Perms) =>
  StripPairW 𝐖𝐒 (𝐃𝐢).stripL g (DecoSel.den 𝐏𝐓 𝐃𝐓 σ) ∧
    StripRefAt 𝐖𝐒 𝐏𝐓 (fun y => routeUntyped X 𝐑 (𝐃𝐓.lo y)) (𝐃𝐢).stripL (𝐃𝐢).stripOf g σ
set_option hygiene false in
local notation "𝐓𝐮" => renameMembers (· + Mp) (Record.plusTurnsR (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r)
set_option hygiene false in
local notation "𝐀𝐩" => decoAlg (typedDecoProgram (concTL X) (𝐐).X.letterOf (concTl X) (𝐏𝐩)) DP
set_option hygiene false in
local notation "𝐎𝐩" => fun off => tdOracleL (concTL X) (𝐐).X.letterOf (concReaders X) (𝐏𝐩) (tableOracle 𝐓𝐮 valP) lifts off
set_option hygiene false in
local notation "𝐏𝐝" => privDecoPrefix (Record.privPlusDeco (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) (Record.privVarOf (𝐬𝐫𝐜𝐬)) r)
  (Record.privIsl (𝐂𝐚) (𝐄) (𝐫𝐤) r)
set_option hygiene false in
local notation "𝐝𝐚𝐭𝐚" => turnDataL (concTL X) (𝐗).letterOf (concTl X) (concReaders X) (𝐭𝐮𝐫𝐧𝐬𝐪) lifts' (𝐏𝐪) (𝐞𝐯) 0

set_option maxHeartbeats 1000000 in
open Classical in
/-- **The turn tuple of the private oracle of a closed record of the run is the flow of chains reaching every
carrier** (Lemmas 14.46 and 14.47; Lemma 14.37), at the route kit, the turn values read at the
closed expansion of the evaluation expression (`evalClosed_spec`) with the start variables and values of the data of the
turn slots of the private decorated program; the relation of the starts of the holes is the hypothesis `hpend`. -/
theorem privRoot_hO_route_concrete {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) (ws : WordProgram) {x : Input D}
    {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) (hwsE : ws = 𝐰𝐬𝐩)
    {mat : ∀ k, Matrix (WordIdx (concTL X).dim ((𝐐).R.signature.output k)) (WordIdx (concTL X).dim ((𝐐).R.signature.input k))
      (𝐐).L.K}
    (I : (concTL X).CouponImage mat) (laws : (plusTDatum X 𝐑 𝐱).Laws)
    (couponOutL : Equiv.Perm 𝐕 → Fin (𝐐).R.signature.coupons → (plusTDatum X 𝐑 𝐱).Perms → TSel (𝐐).R.readerCount →
      TSel (𝐐).R.readerCount) (carries : Fin (𝐐).R.signature.coupons → Bool)
    (dflt : Fin 𝐝) (yP w : List (Fin 𝐝)) (hyl : yP.length = nVars (𝐃𝐩)) (hForced : ForcedOK (𝐬𝐫𝐜𝐬𝐅) yP)
    (NT : NodeTables (plusRD X 𝐑 𝐱).signature)
    (lifts' : List (List (Equiv.Perm 𝐕))) (a₀ : Fin (𝐐).R.letters)
    {wc : List ℕ} (hwc : wc.length = nTurns (𝐗) ws (𝐜𝐮) (𝐞𝐯)) (t : List (Fin 𝐝))
    {refOK : ℕ → Prop} (href : ∀ m, refOK m)
    (ht : TurnValuesAt refOK (𝐤𝐢𝐧𝐝) wc (evalClosedPs X H x h) (svOf (𝐝𝐚𝐭𝐚))
      (turnValue (Equiv.Perm 𝐕) (plusTau X 𝐑 𝐱) (leafBase (𝐕𝐪).length) (𝐏𝐪) (𝐝𝐚𝐭𝐚) (𝐥𝐞𝐚𝐟𝐐)) (fun _ => none) (𝐲𝐩) t)
    (hyC : ∀ (v : ℕ) (a' : Fin (𝐐).R.letters), (CExpr.varKinds (𝐃𝐩))[v]? = some (some a') →
      ∃ yv : Fin 𝐝, yP[v]? = some yv ∧ yv.val < (𝐐).R.readerCount a')
    (hpend : ∀ Kc : SiteCtx (𝐐).R.signature, Kc.fillL = 𝐃𝐩 → Kc.fillR = 𝐞𝐯 → Kc.HolesOK (𝐒𝐒) →
      Record.StripSiteCtx (𝐂𝐚) (𝐄) (𝐫𝐤) (𝐬𝐭) r Kc →
      CtxMatch (concTL X) (concReaders X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) couponOutL carries (𝐐).X (𝐗) (𝐰𝐬) (𝐰𝐬𝐩) (𝐜𝐮) (𝐜𝐮) (𝐭𝐅) (𝐭𝐅𝐫) yP (𝐲𝐩)
          ([] : List (Fin 𝐝)) ([] : List (Fin 𝐝)) Kc 0 0 0 0 1 [] →
        (∃ StartCorr : ℕ × ℕ → ℕ × ℕ → Prop, (∀ (e e' : CExpr (𝐐).R.signature) (vbE vbE' : ℕ) (ρE : Equiv.Perm 𝐕) (oE oE' : ℕ),
          CtxHole (concTL X) (𝐐).X (𝐰𝐬) Kc 0 0 1 0 0 e e' vbE vbE' ρE oE oE' →
          ∀ (u : ℕ × ℕ) (bv : Bool) (jv : ℕ) (v v' : ℕ × ℕ) (s : List (FlowStep × Bool)),
            oE ≤ u.1 → u.1 < oE + leafCount e → holeBnd (𝐰𝐬) e oE bv jv = some v → holeBnd ws e' oE' bv jv = some v' →
            LetterChainIn (ws := (𝐰𝐬)) (passes := (plusPasses (𝐰𝐬))) (fun z => oE ≤ z.1 ∧ z.1 < oE + leafCount e) Kc.fillL u s v →
            ∃ u' s', StartCorr u u' ∧ LetterChainS (plusSm X 𝐑 𝐱) (𝐗) ws (𝐜𝐮) (𝐏𝐒) (𝐓𝐓) Kc.fillR u' s' v' ∧
              (holeCorr (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (𝐗) ws ρE e' vbE' (𝐲𝐩) bv jv)⁻¹ *
                  chainTransportS (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (inPC (concTL X) (𝐗) ws) (outPC (concTL X) (𝐗) ws) (𝐗) ws 1 Kc.fillR (𝐲𝐩) s' =
                (holeCorr (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (𝐐).X (𝐰𝐬) ρE e vbE yP bv jv)⁻¹ *
                  chainTransport (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (inPC (concTL X) (𝐐).X (𝐰𝐬)) (outPC (concTL X) (𝐐).X (𝐰𝐬)) (𝐐).X (𝐰𝐬) 1 Kc.fillL yP s) ∧ (∀ (x₀ : ℕ × ℕ) (v : ℕ), (x₀, v) ∈ varLetters Kc.fillL 0 0 →
          ∀ (e e' : CExpr (𝐐).R.signature) (vbE vbE' : ℕ) (ρE : Equiv.Perm 𝐕) (oE oE' : ℕ),
          CtxHole (concTL X) (𝐐).X (𝐰𝐬) Kc 0 0 1 0 0 e e' vbE vbE' ρE oE oE' → oE ≤ x₀.1 → x₀.1 < oE + leafCount e →
          ∀ u', StartCorr x₀ u' → (u', Record.privVarOf (𝐬𝐫𝐜𝐬) v) ∈ varLetters Kc.fillR 0 0))) :
    ∃ Kc : SiteCtx (𝐐).R.signature, Kc.fillL = 𝐃𝐩 ∧ Kc.fillR = 𝐞𝐯 ∧
      ∃ Ch : ℕ → ℕ × List (Option FlowStep × Bool),
      ChainsOKS (plusSm X 𝐑 𝐱) (𝐗) ws (𝐜𝐮) (𝐏𝐒) (𝐓𝐓) Kc.fillR Ch ∧
      StartsUnsummedS (plusSm X 𝐑 𝐱) (𝐗) ws (𝐜𝐮) Kc.fillR Ch ∧
      t = flowTurnsS (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (inPC (concTL X) (𝐗) ws) (outPC (concTL X) (𝐗) ws) (𝐗) ws (𝐜𝐮) 1 Kc.fillR Ch
        (𝐲𝐩) ∧
      ∀ x k, k < wc.length → (x, k) ∈ turnLetters (𝐗) ws (𝐜𝐮) (𝐓𝐓) Kc.fillR 0 0 → CarrierAt (𝐗) ws (𝐜𝐮) Kc.fillR x →
        ∃ x₀ s, (x₀, (Ch k).1) ∈ varLetters Kc.fillR 0 0 ∧
          LetterChainS (plusSm X 𝐑 𝐱) (𝐗) ws (𝐜𝐮) (𝐏𝐒) (𝐓𝐓) Kc.fillR x₀ s x ∧
          chainTransportS (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (inPC (concTL X) (𝐗) ws) (outPC (concTL X) (𝐗) ws) (𝐗) ws 1 Kc.fillR
              (𝐲𝐩) s =
            chainTransportS (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (inPC (concTL X) (𝐗) ws) (outPC (concTL X) (𝐗) ws) (𝐗) ws 1 Kc.fillR
              (𝐲𝐩) (Ch k).2 := by
  subst hwsE
  exact privRoot_hO_route_leafValues X H _ h rfl I laws couponOutL carries dflt yP w hyl hForced (evalClosed_spec X H x h) (fun _ => rfl) hwc t href ht NT lifts' a₀ hyC
    (fun _ => rfl) (fun _ => rfl) hpend

end Kit

end SymPlGH.Paper.Section14Record
