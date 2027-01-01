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
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandPaintAny
public import SymPlGH.Paper.Section14RecordPlusEntryPrivRootOracleHyps
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCrossLetters
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveTables
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxPubChains
public import SymPlGH.Paper.Section14RecordPlusEntryPrivSiteSourcesKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivSiteAtoms

/-!
# The private root kit at the closed records of the run (Section 14.10,
Lemmas 14.46 and 14.47; Lemma 14.37)

At every closed record of the run of Lemma 14.23, at the route kit, the turn tuple of the private oracle is the flow of
chains reaching every carrier (`privRoot_hO_route`): `privRoot_hO_assembly_kit` at the context of the sites matched
along the public flow with the tags of its holes (`ctx_plus_eval_kitRail_tags`). On the public side the public chains of
`D⁺` (`pubChains_concrete`, off the colour runs by `kit_hnc_ctx`), one datum per turn slot (`plusTurns_fit_kit`), its
turn coordinates numbered leaf by leaf (`plusTurnsIn_kit`) and carrying references (`plusTurnData_inl_kit`); on the
private side one datum per turn slot (`privTurns_fit_kit`); between them the data related at their values on the common
subterms (`nodesRel_valRel_record`), the private copies of the public variables (`privVarOf_root_outcome`,
`kit_some_mem_siteFrom_of_varLetters`) with their values (`getElem?_fillTuple_privVarOf`) and kinds
(`kit_liftKind_privVarOf`, `coordKind_liftKind`).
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

open Classical in
/-- **The turn tuple of the private oracle of a closed record of the run is the flow of chains reaching every
carrier** (Lemmas 14.46 and 14.47; Lemma 14.37), at the route kit, the kinds of the turn
tuple those of the closed private expansion at its lifts: `privRoot_hO_assembly_kit` at the context of the sites of
`D⁺` and the evaluation expression matched along the public flow (`ctx_plus_eval_kitRail_tags_nil`, at the empty turn tuples), its holes no atoms
(`holesNotAtoms_specSite`), the evaluation program extending the program of `D⁺` (`evalProgram_eq_append`), with the
data of the turn slots of the walk of `D⁺` and of the private decorated program related at their values
(`nodesRel_valRel_record`); the facts at the holes of the context and at the island coordinates are the hypothesis
`hpend`. -/
theorem privRoot_hO_route {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) (ws : WordProgram) {x : Input D}
    {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) (hwsE : ws = 𝐰𝐬𝐩)
    {mat : ∀ k, Matrix (WordIdx (concTL X).dim ((𝐐).R.signature.output k)) (WordIdx (concTL X).dim ((𝐐).R.signature.input k))
      (𝐐).L.K}
    (I : (concTL X).CouponImage mat) (laws : (plusTDatum X 𝐑 𝐱).Laws)
    (couponOutL : Equiv.Perm 𝐕 → Fin (𝐐).R.signature.coupons → (plusTDatum X 𝐑 𝐱).Perms → TSel (𝐐).R.readerCount →
      TSel (𝐐).R.readerCount) (carries : Fin (𝐐).R.signature.coupons → Bool)
    (dflt : Fin 𝐝) (yP w : List (Fin 𝐝)) (hyl : yP.length = nVars (𝐃𝐩))
    (hsite : ∀ {e e' : CExpr (𝐐).R.signature} {Ae Ae' : List CToken} {vb vb' tb tb' ob ob' lo lo' : ℕ}
        {ρ : Equiv.Perm 𝐕} {σ : TSel (𝐐).R.readerCount},
      PairReachT (L := (routeLetters X).K) (R₀ := (𝐐).R) (RT := plusTDatum X 𝐑 𝐱) (H := Equiv.Perm 𝐕) (d := 𝐝)
        (concTL X) (concReaders X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) couponOutL (𝐐).X (𝐗) (𝐰𝐬) (𝐰𝐬𝐩) (𝐜𝐮) (𝐜𝐮) (𝐭𝐅) yP
        ([] : List (Fin 𝐝)) (Record.specNode r) (𝐒𝐒) (𝐃𝐩) (Record.pubTags (𝐂𝐚) (𝐫𝐤) r) (𝐞𝐯)
        (Record.privTags (𝐂𝐚) (𝐄) (𝐫𝐤) (𝐬𝐭) r) 1 [] e Ae e' Ae' vb vb' tb tb' ob ob' lo lo' ρ σ → 𝐒𝐒 e e' →
      SiteFrameAt (L := (routeLetters X).K) (R₀ := (𝐐).R) (RT := plusTDatum X 𝐑 𝐱) (H := Equiv.Perm 𝐕) (d := 𝐝)
        (concTL X) (concReaders X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) couponOutL (𝐐).X (𝐗) (𝐰𝐬) (𝐰𝐬𝐩) (𝐜𝐮) (𝐜𝐮) (𝐭𝐅) (𝐭𝐅𝐫) e e'
        ((yP.drop vb).take (nVars e)) (((𝐲𝐩).drop vb').take (nVars e'))
        ((([] : List (Fin 𝐝)).drop tb).take (nTurns (𝐐).X (𝐰𝐬) (𝐜𝐮) e))
        ((([] : List (Fin 𝐝)).drop tb').take (nTurns (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) e')) ρ σ)
    {e' : OExpr (𝐐).R.signature [] []} {ps' : List ℕ}
    (hE : CExpr.expandVars (𝐗) ws (𝐞𝐯) = some (⟨[], [], e'⟩, ps')) 
    {wc : List ℕ} {sv : ℕ → ℕ}
    {Vl : ℕ → Equiv.Perm (Σ s, Fin ((plusTDatum X 𝐑 𝐱).slots s))}
    {lit : ℕ → Option (Σ a : Fin (plusTDatum X 𝐑 𝐱).letters, Fin ((plusTDatum X 𝐑 𝐱).readerCount a))}
    (hlit : ∀ m, lit m = none) (hwc : wc.length = nTurns (𝐗) ws (𝐜𝐮) (𝐞𝐯)) (t : List (Fin 𝐝))
    {refOK : ℕ → Prop} (href : ∀ m, refOK m) (ht : TurnValuesAt refOK (𝐤𝐢𝐧𝐝) wc ps' sv Vl lit (𝐲𝐩) t)
    (hY : ∀ e ∈ wordNodesFrom (𝐞𝐯) 0 0, ∀ l s t, e.2.2 = .table l s t →
      l ≠ (𝐂𝐚).transLabel → coreStripL (𝐤) l = true → ∃ hh o q,
        Record.privStripSite (𝐂𝐚) (𝐄) (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) r e.1 = some (hh, o, .cup q) ∧
        q.1 < (Record.plusDecoProgram (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r).length ∧
        portWordAt (eraseDecorated (Record.plusDecoProgram (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r)) q =
          stripWord (portWordAt (Record.evalProgram (𝐂𝐚) (𝐄) (𝐫𝐤) r) t))
    (NT : NodeTables (plusRD X 𝐑 𝐱).signature)
    (hsvDl : ∃ startVal : ℕ → (plusTDatum X 𝐑 𝐱).Perms ⋊[actHom (concHτ X).act (concHτ X).mul] Equiv.Perm 𝐕,
      ∀ m < wc.length, ∀ (o l : ℕ) (s t : ℕ × Bool) (k : ℕ), (o, .table l s t) ∈ leavesFrom (𝐞𝐯) 0 →
        coreLeafL (𝐤) l = true → k < (portWordAt ws t).length →
        ((o, (portWordAt ws s).length + k), m) ∈ turnLetters (𝐗) ws (𝐜𝐮) (𝐓𝐓) (𝐞𝐯) 0 0 →
        ∀ off, (off, o, CExpr.table l s t) ∈ wordNodesFrom (𝐞𝐯) 0 0 →
          sv m = (Record.privCopyLab (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) (coreLeafL (𝐤))
            (Record.privVarOf (𝐬𝐫𝐜𝐬)) r off k).1 ∧
          Vl m = listHom (concHτ X).act (concHτ X).mul
            (Record.privIslVal (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (𝐗) (coreStripL (𝐤)) (coreLeafL (𝐤)) (concTL X)
              (concHτ X) (𝐜𝐨𝐝𝐞) r yP startVal off k))
    (lifts' : List (List (Equiv.Perm 𝐕))) (a₀ : Fin (𝐐).R.letters) (psC : List ℕ) (hps : psC.Pairwise (· < ·))
    (hlen : psC.length = (CExpr.varKinds (𝐃𝐩)).length)
    (hyC : ∀ (v : ℕ) (a' : Fin (𝐐).R.letters), (CExpr.varKinds (𝐃𝐩))[v]? = some (some a') →
      ∃ yv : Fin 𝐝, yP[v]? = some yv ∧ yv.val < (𝐐).R.readerCount a')
    (hsvD : ∀ m, sv m = svOf (turnDataL (concTL X) (𝐗).letterOf (concTl X) (concReaders X) (𝐭𝐮𝐫𝐧𝐬𝐪) lifts' (𝐏𝐪) (𝐞𝐯) 0) m)
    (hVD : ∀ m, Vl m = turnValue (Equiv.Perm 𝐕) (plusTau X 𝐑 𝐱) (leafBase (𝐕𝐪).length) (𝐏𝐪)
      (turnDataL (concTL X) (𝐗).letterOf (concTl X) (concReaders X) (𝐭𝐮𝐫𝐧𝐬𝐪) lifts' (𝐏𝐪) (𝐞𝐯) 0) (𝐥𝐞𝐚𝐟𝐐) m)
    (hpend : ∀ Kc : SiteCtx (𝐐).R.signature, Kc.fillL = 𝐃𝐩 → Kc.fillR = 𝐞𝐯 → Kc.HolesOK (𝐒𝐒) →
      Record.StripSiteCtx (𝐂𝐚) (𝐄) (𝐫𝐤) (𝐬𝐭) r Kc →
      CtxMatch (concTL X) (concReaders X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) couponOutL carries (𝐐).X (𝐗) (𝐰𝐬) (𝐰𝐬𝐩) (𝐜𝐮) (𝐜𝐮) (𝐭𝐅) (𝐭𝐅𝐫) yP (𝐲𝐩)
          ([] : List (Fin 𝐝)) ([] : List (Fin 𝐝)) Kc 0 0 0 0 1 [] →
        (∀ (e e' : CExpr (𝐐).R.signature) (vbE vbE' : ℕ) (ρE : Equiv.Perm 𝐕) (oE oE' : ℕ),
          CtxHole (concTL X) (𝐐).X (𝐰𝐬) Kc 0 0 1 0 0 e e' vbE vbE' ρE oE oE' →
          ∀ (iD : ℕ) (tD : RTree) (wD : ℕ), r.exprs.getD iD (.cup 0) = .detached tD wD →
          (𝐂𝐚).nodePlus r.program ((𝐂𝐚).stdLegS r.program (Record.fwdOut (𝐂𝐚) (𝐫𝐤) r) (𝐬𝐭)) (𝐫𝐤)
            (r.exprLegs (𝐫𝐤)) (fun _ => none) iD (.detached tD wD) = some e →
          evalIsland (𝐂𝐚) (𝐄) (𝐫𝐤) ((𝐂𝐚).stdLegS r.program (Record.fwdOut (𝐂𝐚) (𝐫𝐤) r) (𝐬𝐭)) r iD tD wD = some e' →
          ∀ (bu bv : Bool) (ju jv : ℕ) (u v u' v' : ℕ × ℕ) (s : List (FlowStep × Bool)),
            holeBnd (𝐰𝐬) e oE bu ju = some u → holeBnd (𝐰𝐬) e oE bv jv = some v →
            holeBnd ws e' oE' bu ju = some u' → holeBnd ws e' oE' bv jv = some v' →
            LetterChainIn (ws := (𝐰𝐬)) (passes := (plusPasses (𝐰𝐬))) (fun z => oE ≤ z.1 ∧ z.1 < oE + leafCount e) Kc.fillL u s v →
            ∃ s', LetterChainS (plusSm X 𝐑 𝐱) (𝐗) ws (𝐜𝐮) (𝐏𝐒) (𝐓𝐓) Kc.fillR u' s' v' ∧
              (holeCorr (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (𝐗) ws ρE e' vbE' (𝐲𝐩) bv jv)⁻¹ *
                  chainTransportS (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (inPC (concTL X) (𝐗) ws) (outPC (concTL X) (𝐗) ws) (𝐗) ws 1 Kc.fillR (𝐲𝐩) s' *
                  holeCorr (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (𝐗) ws ρE e' vbE' (𝐲𝐩) bu ju =
                (holeCorr (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (𝐐).X (𝐰𝐬) ρE e vbE yP bv jv)⁻¹ *
                  chainTransport (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (inPC (concTL X) (𝐐).X (𝐰𝐬)) (outPC (concTL X) (𝐐).X (𝐰𝐬)) (𝐐).X (𝐰𝐬) 1 Kc.fillL yP s *
                  holeCorr (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (𝐐).X (𝐰𝐬) ρE e vbE yP bu ju) ∧
        (∀ m < wc.length, ∀ (eH eH' : CExpr (𝐐).R.signature) (vbE vbE' : ℕ) (ρE : Equiv.Perm 𝐕) (oE oE' p l : ℕ)
            (s t : ℕ × Bool), CtxHole (concTL X) (𝐐).X (𝐰𝐬) Kc 0 0 1 0 0 eH eH' vbE vbE' ρE oE oE' →
            (p, .table l s t) ∈ leavesFrom eH' oE' → coreStripL (𝐤) l = true → l ≠ plusTrLabel X 𝐑 →
            ∀ j < ((portWordAt ws t).length - (portWordAt ws s).length) / 2,
            ((p, (portWordAt ws s).length + j), m) ∈ turnLetters (𝐗) ws (𝐜𝐮) (𝐓𝐓) Kc.fillR 0 0 →
          IslCoordCarriers (T := concTL X) (code := 𝐜𝐨𝐝𝐞) (X := 𝐗) (ws := ws) (sm := plusSm X 𝐑 𝐱) (letterCup := 𝐜𝐮)
            (tabTurns := 𝐓𝐓) (concHτ X) (coreStripL (𝐤)) (coreLeafL (𝐤)) (𝐏𝐒) Kc.fillR (𝐤𝐢𝐧𝐝) ps' sv Vl (𝐲𝐩) m) ∧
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
  obtain ⟨hcl, -, -, -, hinv, hplus, -, -, -, hs0, ht0⟩ := H.concrete.pieces.outcome_spec h
  obtain ⟨hwt, hcov, hroot, -⟩ := outcome_facts (𝐂𝐚) (𝐫𝐤) hinv hplus hcl
  obtain ⟨Kc, hKL, hKR, hHO, hStrip, hM, hS, hKt⟩ := ctx_plus_eval_kitRail_tags_nil X Cp.tagPeriod hinv hplus hcl (concTL X) I laws
    (concReaders X) couponOutL (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) carries (𝐜𝐮) (𝐜𝐮) dflt yP w hyl hsite
  obtain ⟨hsegD, hislS, StartCorr, hsegS, hhole⟩ :=
    hpend Kc hKL hKR hHO hStrip hM
  have hsQ := plusRoot_outcome X Cp.tagPeriod hinv hplus hcl
  have hnc := kit_hnc_ctx X (routeBlocks X) (routeBanks X) (𝐫𝐤) r hwt hcov hsQ Kc hKL hKt plusTabTurns
  obtain ⟨hT, hrail⟩ := plusD_tables_caps_outcome X Cp.tagPeriod hinv hplus hcl
  have hN := nodesRel_valRel_record (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (𝐗) (coreStripL (𝐤)) (coreLeafL (𝐤))
    (concTL X) (concHτ X) (𝐜𝐨𝐝𝐞) (Record.privVarOf (𝐬𝐫𝐜𝐬)) (𝐐).X.letterOf (concTl X) r yP rfl hwt hcov rfl
    (evalRoot_outcome X Cp.tagPeriod hinv hplus hcl) hsQ (routeRail X)
    (Record.privCopyBase (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) (coreLeafL (𝐤))
      (Record.privVarOf (𝐬𝐫𝐜𝐬)) r) Kc hKL hKR hS hT hrail lifts'
  obtain ⟨more, hmore⟩ := evalProgram_eq_append (𝐂𝐚) (𝐄) (𝐫𝐤) r
  obtain ⟨⟨Ep, psp⟩, hEp⟩ := Option.isSome_iff_exists.mp (kit_plus_root X (𝐫𝐤) r (𝐬𝐭) hwt hcov hroot).2
  have hSiteT : ∀ (e e' : CExpr (𝐐).R.signature) (l : ℕ) (s t : ℕ × Bool), (𝐒𝐒) e e' → e' = .table l s t →
      l = plusTrLabel X 𝐑 := fun e e' l s t hS he =>
    specSite_not_table (𝐂𝐚) (𝐄) (𝐫𝐤) r _ (fun l : ℕ => l = plusTrLabel X 𝐑) e e' l s t hS he
  have hdec := detachedDecs_outcome_evalDecs H x h
  have hin : ∀ j l, r.exprLegs (𝐫𝐤) j = some l → ∀ it ∈ l.1 ++ l.2, it.InProgram r.program := by
    intro j l hl it hit
    by_cases hj : j < r.exprs.length
    · obtain ⟨src, tgt, hlg, -, -, hall⟩ := hwt j hj
      rw [hlg] at hl
      cases hl
      exact hall it hit
    · rw [exprLegs_none_of_ge (by omega)] at hl
      cases hl
  have hER : CExpr.expandVars (𝐗) (𝐰𝐬𝐩) Kc.fillR = some (⟨[], [], e'⟩, ps') := by rw [hKR]; exact hE
  have hisl : ∀ m < wc.length, (¬ ∃ x', Kc.OffAtR 0 x'.1 ∧ (x', m) ∈ turnLetters (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) (privTabTurns (plusTrLabel X 𝐑) (coreStripL (𝐤)) (coreLeafL (𝐤)) (𝐰𝐬𝐩)) Kc.fillR 0 0 ∧
        CarrierAt (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) Kc.fillR x') →
      IslCoordCarriers (T := concTL X) (code := 𝐜𝐨𝐝𝐞) (X := 𝐗) (ws := 𝐰𝐬𝐩) (sm := plusSm X 𝐑 𝐱) (letterCup := 𝐜𝐮)
        (tabTurns := privTabTurns (plusTrLabel X 𝐑) (coreStripL (𝐤)) (coreLeafL (𝐤)) (𝐰𝐬𝐩)) (concHτ X) (coreStripL (𝐤)) (coreLeafL (𝐤)) (privPasses X 𝐑 (coreLeafL (𝐤)) (𝐰𝐬𝐩)) Kc.fillR (𝐤𝐢𝐧𝐝) ps' sv Vl (𝐲𝐩) m := by
    intro m hm hno
    have hmT : m < nTurns (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) Kc.fillR := by rw [hKR, ← hwc]; exact hm
    obtain ⟨eH, eH', vbE, vbE', ρE, oE, oE', p, l, s, t, hH, hJe, hJR, hl, hcase⟩ :=
      kit_holeCoord X (routeBlocks X) (routeBanks X) (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) r
        (evalRoot_outcome X Cp.tagPeriod hinv hplus hcl) hsQ hStrip (concTL X) (𝐐).X (𝐰𝐬) hER hmT hno
    rcases hcase with ⟨hs, j, hj, hjm⟩ | ⟨-, hd, k, hk, hkm⟩
    · exact hislS m hm eH eH' vbE vbE' ρE oE oE' p l s t hH hJe hs hl j hj hjm
    · have : @RecordDatum.PrincipalReaders (𝐐).L (plusTDatum X 𝐑 𝐱) := concPrincipal X
      obtain ⟨startVal, hsvL⟩ := hsvDl
      obtain ⟨-, htv⟩ := ht
      obtain ⟨u, xx, ii, -, -, -, hrd⟩ := htv m hm
      obtain ⟨xs, is, hk1, hk2⟩ := hrd (hlit m) (href m)
      have hJR' : (p, CExpr.table l s t) ∈ leavesFrom (𝐞𝐯) 0 := by rw [← hKR]; exact hJR
      have hkm' : ((p, (portWordAt (𝐰𝐬𝐩) s).length + k), m) ∈ turnLetters (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) (privTabTurns (plusTrLabel X 𝐑) (coreStripL (𝐤)) (coreLeafL (𝐤)) (𝐰𝐬𝐩)) (𝐞𝐯) 0 0 := by
        rw [← hKR]; exact hkm
      exact kit_decoderLeafCoord X NT (𝐫𝐤) r hcov hin hdec (routeRail X) hE (concTL X) (𝐜𝐨𝐝𝐞) (concHτ X) (𝐗)
        (plusSm X 𝐑 𝐱) (𝐜𝐮) (routeBlocks X).wl (Record.privVarOf (𝐬𝐫𝐜𝐬)) (𝐲𝐩) yP startVal hKR hJR hd hk hkm
        (fun off hoff => hsvL m hm p l s t k hJR' hd hk hkm' off (by rw [← hKR]; exact hoff))
        ⟨xs, is, hk1, hk2.1, fun x₀ a hv hle => by
          rw [leafEntry_eq_of_liftKind (concTL X) (𝐗) (𝐰𝐬𝐩) hER _ hv hle hk1]⟩
        (privTurnsIn_carriers (routeRail X) (𝐰𝐬𝐩) Kc.fillR Kc.fillR 0 0 hER (fun e he => he))
  have hp0 : (𝐥𝐞𝐚𝐟𝐏) 0 = (1, 1) := Record.publicLeaf_zero (Cat := 𝐂𝐚) (wl := (routeBlocks X).wl) (K := 𝐫𝐤) (r := r)
    (concTL X) (concHτ X) (𝐜𝐨𝐝𝐞) yP
  have hσ : ∀ s c, (concTL X).σ ((𝐐).X.letterOf ((𝐂𝐚).colourLetter s c)) = 1 := fun s c => by
    rw [kitCatalogue_colourLetter X (routeBlocks X) (routeBanks X) s c]
    exact kit_sigma_colour X 𝐑 𝐱 s c
  obtain ⟨eP, psP, hEP⟩ := Record.plusWith_closes (𝐂𝐚) (𝐬𝐭) (𝐫𝐤) r
    (plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X) r.program)
    (plusCatalogue_oldWords X (routeBlocks X) (routeBanks X) r.program) hwt hcov hroot ⟨hs0, ht0⟩
  have hTp : TurnsIn (𝐐).X (𝐰𝐬) (𝐜𝐮) plusTabTurns (fun _ => True) Kc.fillL 0 0 := by
    rw [hKL]
    exact plusTurnsIn_kit X (routeBlocks X) (routeBanks X) (𝐰𝐬) (𝐜𝐮) (fun _ => True) (𝐃𝐩) 0 0 hEP
  have hfL : ∀ e ∈ wordNodesFrom Kc.fillL 0 0, (nodeData (concTL X) (𝐐).X.letterOf (concTl X) (concReaders X) (𝐭𝐮𝐫𝐧𝐬)
      (Kc.liftsL lifts') (𝐏𝐩) e).length = nTurns (𝐐).X (𝐰𝐬) (𝐜𝐮) e.2.2 := fun e he => by
    rw [hKL] at he
    exact plusTurns_fit_kit X (routeBlocks X) (routeBanks X) (𝐫𝐤) r (concTL X) (concTl X)
      (fun y => plusWord_hmate X 𝐑 𝐱 y) (fun y l => plusWord_hdual X 𝐑 𝐱 y l) (concReaders X)
      (Record.publicM (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r) (Kc.liftsL lifts') (𝐜𝐮) hwt hcov
      (Option.isSome_iff_exists.mpr ⟨_, hEP⟩) e he
  have hyD : ∀ (x₀ : ℕ × ℕ) (v : ℕ), (x₀, v) ∈ varLetters Kc.fillL 0 0 →
      (𝐲𝐩)[Record.privVarOf (𝐬𝐫𝐜𝐬) v]? = yP[v]? := fun x₀ v hv => by
    rw [hKL] at hv
    have hb := (varLetters_bounds (𝐃𝐩) 0 0 x₀ v hv).2.2.2
    rw [Nat.zero_add] at hb
    exact getElem?_fillTuple_privVarOf dflt (𝐬𝐫𝐜𝐬) yP w
      (kit_some_mem_siteFrom_of_varLetters X (concTL X) ((𝐐).code (1 : (plusTDatum X 𝐑 𝐱).Perms)) hσ (𝐫𝐤)
        (recordKit_detached_src_false X Cp.tagPeriod) r hinv.backward (fun l : ℕ => l = plusTrLabel X 𝐑) hcov hsQ
        (evalRoot_outcome X Cp.tagPeriod hinv hplus hcl) (Option.isSome_iff_exists.mpr ⟨_, hEP⟩) hv)
      (by rw [hyl]; exact hb)
  have hfR : ∀ e ∈ wordNodesFrom Kc.fillR 0 0, (nodeData (concTL X) (𝐗).letterOf (concTl X) (concReaders X)
      (𝐭𝐮𝐫𝐧𝐬𝐪) lifts' (𝐏𝐪) e).length = nTurns (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) e.2.2 := fun e he => by
    rw [hKR] at he
    exact privTurns_fit_kit X (routeBlocks X) (routeBanks X) (concTL X) (concTl X) (concReaders X)
      (fun y => plusWord_hmate X 𝐑 𝐱 y) (fun y l => plusWord_hdual X 𝐑 𝐱 y l) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭)
      (Record.privVarOf (𝐬𝐫𝐜𝐬)) r hwt hcov rfl hY (Option.isSome_iff_exists.mpr ⟨_, hE⟩) (𝐏𝐪).length lifts' e he
  have hinl : ∀ (x : ℕ × ℕ) (m₀ : ℕ), Kc.OffAt 0 x.1 →
      (x, m₀) ∈ turnLetters (𝐐).X (𝐰𝐬) (𝐜𝐮) plusTabTurns Kc.fillL 0 0 →
      ∃ dl, (turnDataL (concTL X) (𝐐).X.letterOf (concTl X) (concReaders X) (𝐭𝐮𝐫𝐧𝐬) (Kc.liftsL lifts') (𝐏𝐩)
        Kc.fillL 0)[m₀]? = some (.inl dl) := fun x m₀ _ hm => by
    rw [hKL] at hm ⊢
    exact plusTurnData_inl_kit X (routeBlocks X) (routeBanks X) (𝐫𝐤) r (concTL X) (concTl X) (concReaders X)
      (Record.publicM (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r) (Kc.liftsL lifts') (𝐜𝐮)
      (fun e he => hfL e (by rw [hKL]; exact he)) (Option.isSome_iff_exists.mpr ⟨_, hEP⟩) x m₀ hm
  have hkind : ∀ m < wc.length, ∀ (x : ℕ × ℕ) (m₀ : ℕ), Kc.OffAt 0 x.1 →
      (x, m₀) ∈ turnLetters (𝐐).X (𝐰𝐬) (𝐜𝐮) plusTabTurns Kc.fillL 0 0 →
      Kc.turnMap (𝐐).X (𝐗) (𝐰𝐬) (𝐰𝐬𝐩) (𝐜𝐮) (𝐜𝐮) 0 0 0 x.1 m₀ = m →
      (𝐤𝐢𝐧𝐝) (ps'.getD (sv m) 0) =
        (𝐤𝐢𝐧𝐝𝐏) (psC.getD (svOf (turnDataL (concTL X) (𝐐).X.letterOf (concTl X) (concReaders X) (𝐭𝐮𝐫𝐧𝐬)
          (Kc.liftsL lifts') (𝐏𝐩) Kc.fillL 0) m₀) 0) := by
    intro m _ x m₀ hx hxm hmap
    obtain ⟨dl, hd⟩ := hinl x m₀ hx hxm
    have hc := (corr_of_nodesRel (concHτ X).act (concHτ X).mul (concTL X) (𝐐).X.letterOf (𝐗).letterOf (concTl X)
      (concTl X) (concReaders X) (𝐭𝐮𝐫𝐧𝐬) (𝐭𝐮𝐫𝐧𝐬𝐪) (Kc.liftsL lifts') lifts' (𝐐).X (𝐗) (𝐰𝐬) (𝐰𝐬𝐩) (𝐜𝐮) (𝐜𝐮)
      plusTabTurns (𝐕𝐪).length (𝐍𝐩) (𝐥𝐞𝐚𝐟𝐐) (𝐥𝐞𝐚𝐟𝐏) (if_pos rfl) hp0
      (𝐏𝐪) (𝐏𝐩) (Record.privVarOf (𝐬𝐫𝐜𝐬)) Kc hN hfL hfR hTp hx hxm hd).2
    have hc2 : svOf (turnDataL (concTL X) (𝐗).letterOf (concTl X) (concReaders X) (𝐭𝐮𝐫𝐧𝐬𝐪) lifts' (𝐏𝐪) (𝐞𝐯) 0) m =
        Record.privVarOf (𝐬𝐫𝐜𝐬) (svOf (turnDataL (concTL X) (𝐐).X.letterOf (concTl X) (concReaders X) (𝐭𝐮𝐫𝐧𝐬)
          (Kc.liftsL lifts') (𝐏𝐩) (𝐃𝐩) 0) m₀) := by
      rw [← hmap]
      have e1 := hc
      erw [hKR, hKL] at e1
      exact e1
    have H := pubChains_concrete X H.concrete h (Kc.liftsL lifts') a₀ psC hps hlen yP hyC Kc hKL hnc x m₀ hx hxm
    rw [hKL] at H ⊢
    obtain ⟨x₀, s, xs, a, a', is, hv, -, hk, -⟩ := H
    rw [hk]
    show ((concTL X).liftKinds 1 e').getD (ps'.getD (sv m) 0) .unit = .reader xs
    rw [hsvD m, hc2]
    have hv' := (varLetters_bounds (𝐃𝐩) 0 0 x₀ _ hv).2.2.2
    rw [Nat.zero_add] at hv'
    have hkP := coordKind_liftKind (concTL X) (𝐐).X (𝐰𝐬) hEP a₀ hps hlen hv' hk
    obtain ⟨more', hmore'⟩ := evalProgram_eq_append (𝐂𝐚) (𝐄) (𝐫𝐤) r
    exact kit_liftKind_privVarOf (X' := 𝐗) X (concTL X) ((𝐐).code (1 : (plusTDatum X 𝐑 𝐱).Perms)) hσ (𝐫𝐤) (recordKit_detached_src_false X Cp.tagPeriod) r
      hinv.backward more' hmore' (fun l : ℕ => l = plusTrLabel X 𝐑) hwt hcov hsQ
      (evalRoot_outcome X Cp.tagPeriod hinv hplus hcl) hEP rfl (by rw [← hmore']; exact hE)
      (kit_some_mem_siteFrom_of_varLetters X (concTL X) ((𝐐).code (1 : (plusTDatum X 𝐑 𝐱).Perms)) hσ (𝐫𝐤)
        (recordKit_detached_src_false X Cp.tagPeriod) r hinv.backward (fun l : ℕ => l = plusTrLabel X 𝐑) hcov hsQ
        (evalRoot_outcome X Cp.tagPeriod hinv hplus hcl) (Option.isSome_iff_exists.mpr ⟨_, hEP⟩) hv) hv' hkP
  have hshareR := privShare_kit (X := X) (B := routeBlocks X) (V := routeBanks X) (routeRail X) (𝐰𝐬𝐩)
    (fun a h => plusSm_of_routeRail X 𝐑 𝐱 a h) _ hE
  have hcrossR := privCross_kit (X := X) (B := routeBlocks X) (V := routeBanks X) (routeRail X) (𝐰𝐬𝐩) _ hE
  have hreadR := kit_readsUnsummed (X := X) (K := 𝐫𝐤) r hcov
    (Record.fwdOut (𝐂𝐚) (𝐫𝐤) r) (𝐬𝐭)
  have hselR := kit_selectsUnsummed (X := X) (K := 𝐫𝐤) r hcov
    (Record.fwdOut (𝐂𝐚) (𝐫𝐤) r) (𝐬𝐭)
  refine ⟨Kc, hKL, hKR, ?_⟩
  exact privRoot_hO_assembly_kit X (𝐜𝐨𝐝𝐞) (𝐰𝐬𝐩) (concHτ X) (fun a => readerCount_le_textLabelCount _ a) Kc (by rw [hKR]; exact hE) (by rw [hKR]; exact letTyped_of_expandVars _ _ _ hE)
    (by rw [hKR]; exact hcrossR) (by rw [hKR]; exact hshareR) hlit (by rw [hKR]; exact hwc) (𝐲𝐩) t href ht hM more hmore
    (by rw [hKL]; exact hEp) (holesNotAtoms_specSite (𝐂𝐚) (𝐄) (𝐫𝐤) r _ hHO)
    (fun e e' vbE vbE' ρE oE oE' hH => by
      obtain ⟨i, hsi, hp, hq, -⟩ := privStripSite_ctxHole (𝐂𝐚) (𝐄) (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) r
        (evalRoot_outcome X Cp.tagPeriod hinv hplus hcl) hsQ hStrip hH
      rcases spec_cases (r := r) rfl hsi with ⟨tD, wD, hx⟩ | ⟨tD, sD, gD, hx⟩ | ⟨tD, sD, gD, hx⟩
      · rw [hx] at hp hq
        exact hsegD e e' vbE vbE' ρE oE oE' hH i tD wD hx hp hq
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
          rfl hM _ (fun o a => legPiece_stdLegS (𝐂𝐚) r.program _ _ i 0 o a) k _ _ hH)
    StartCorr hsegS (𝐕𝐪).length (𝐍𝐩) (𝐥𝐞𝐚𝐟𝐐) (𝐥𝐞𝐚𝐟𝐏)
    (if_pos rfl) hp0 (𝐏𝐪) (𝐏𝐩) hN hfL hfR hTp hinl (by rw [hKR]; exact hsvD) (by rw [hKR]; exact hVD)
    (fun _ _ xl m₀ hx hm _ => by
      have H := pubChains_concrete X H.concrete h (Kc.liftsL lifts') a₀ psC hps hlen yP hyC Kc hKL hnc xl m₀ hx hm
      rw [hKL] at H ⊢
      exact H) hkind hyD
    (fun x₀ v hv hx => by
      have H := privVarOf_root_outcome X Cp.tagPeriod hinv hplus hcl hSiteT Kc hHO hKL hKR x₀ v hx hv
      rw [hKL, hKR] at H
      exact ⟨H.1, H.2.1⟩)
    hhole hisl (by rw [hKR]; exact hreadR) (by rw [hKR]; exact hselR)

end Kit

end SymPlGH.Paper.Section14Record
