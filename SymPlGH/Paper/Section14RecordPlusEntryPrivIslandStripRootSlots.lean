module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxHsvKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripRootValues
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripRootCodes
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripCodes
public import SymPlGH.Paper.Section14RecordPlusEntryPublicCoordsKit

/-!
# A slot of a strip and the slot of its cup in `D⁺` carry one value (Section 14.10, Lemma 14.47; Lemma 14.37)

At a closed record of the run of Lemma 14.23, at the route kit, let a strip table of the evaluation expression stand
for a read cup of `D⁺` (`Record.privStripSite`). The turn coordinate of `D⁺` carried by the letter `cupIdx m k` of the
cup and the turn coordinate of the evaluation expression carried by the far letter `cupIdx m k` of the strip carry one
value in any two turn tuples at the values of the group words of the two oracles (`kit_stripSlot_turnEq`): both have the
value of the turn slot of the cup (`cupSlot_value`, `kit_hsv_strip`), labels starting at a public variable and at its
private copy (`publicHcoord_concrete`, `Record.privStripLab`), of one reader kind (`kit_liftKind_privVarOf`) and one
value in the tuples (`getElem?_fillTuple_privVarOf`), so `turnEq_of_turnValuesAt` applies.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

theorem svOf_read_inl {L' : ExactFieldPresentation} {RT' : RecordDatum L'}
    {D : List (SymPlGH.Record.Direct.SlotDatum RT')} {m a : ℕ} {t : DecoLetter} (hd : D[m]? = some (.inl (a, t))) :
    svOf D m = t.2.1.1 := by
  unfold svOf
  rw [hd]

section Kit

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.Decorations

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
local notation "𝐓𝐓" => privTabTurns (plusTrLabel X 𝐑) (coreStripL (𝐤)) (coreLeafL (𝐤)) (𝐰𝐬𝐩)
set_option hygiene false in
local notation "𝐃𝐩" => Record.plusD (𝐂𝐚) (𝐫𝐤) r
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
local notation "𝐭𝐝" => turnDataL (concTL X) (𝐐).X.letterOf (concTl X) (concReaders X) (𝐭𝐮𝐫𝐧𝐬) liftsP (𝐏𝐩) (𝐃𝐩) 0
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
local notation "𝐝𝐚𝐭𝐚" => turnDataL (concTL X) (𝐗).letterOf (concTl X) (concReaders X) (𝐭𝐮𝐫𝐧𝐬𝐪) lifts' (𝐏𝐪) (𝐞𝐯) 0
set_option hygiene false in
local notation "𝐤𝐢𝐧𝐝" => fun j : ℕ => ((concTL X).liftKinds 1 e').getD j .unit
set_option hygiene false in
local notation "𝐤𝐢𝐧𝐝𝐏" => coordKind (concTL X) (outPC (concTL X) (𝐐).X (𝐰𝐬)) a₀ (𝐃𝐩) psC

set_option maxHeartbeats 8000000 in
/-- **A slot of a strip and the slot of its cup in `D⁺` carry one value** (Lemma 14.47), at a closed record of
the run, at the route kit: in a turn tuple of `D⁺` at the values of the public group words and a turn tuple of the
evaluation expression at the values of the private group words, every reference slot read, the coordinate carried by
the letter `cupIdx m k` of a read cup of `D⁺` and the coordinate carried by the far letter `cupIdx m k` of a strip
standing for that cup carry one value. -/
theorem kit_stripSlot_turnEq (S : Section14Concrete X Cp) {x : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run x).outcome = some (r, root))
    (hY : ∀ e ∈ wordNodesFrom (𝐞𝐯) 0 0, ∀ l s t, e.2.2 = .table l s t →
      l ≠ (𝐂𝐚).transLabel → coreStripL (𝐤) l = true → ∃ hh o q,
        Record.privStripSite (𝐂𝐚) (𝐄) (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) r e.1 = some (hh, o, .cup q) ∧
        q.1 < (Record.plusDecoProgram (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r).length ∧
        portWordAt (eraseDecorated (Record.plusDecoProgram (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r)) q =
          stripWord (portWordAt (Record.evalProgram (𝐂𝐚) (𝐄) (𝐫𝐤) r) t))
    {e' : OExpr (𝐐).R.signature [] []} {ps' : List ℕ}
    (hE : CExpr.expandVars (𝐗) (𝐰𝐬𝐩) (𝐞𝐯) = some (⟨[], [], e'⟩, ps'))
    (liftsP lifts' : List (List (Equiv.Perm 𝐕))) (dflt : Fin 𝐝) (yP w : List (Fin 𝐝))
    (hyl : yP.length = nVars (𝐃𝐩))
    (a₀ : Fin (𝐐).R.letters) (psC : List ℕ) (hps : psC.Pairwise (· < ·))
    (hlen : psC.length = (CExpr.varKinds (𝐃𝐩)).length)
    (hyC : ∀ (v : ℕ) (a' : Fin (𝐐).R.letters), (CExpr.varKinds (𝐃𝐩))[v]? = some (some a') →
      ∃ yv : Fin 𝐝, yP[v]? = some yv ∧ yv.val < (𝐐).R.readerCount a')
    {tP : List (Fin 𝐝)} {refP : ℕ → Prop} {kindP : ℕ → LabShape (plusTDatum X 𝐑 𝐱).letters} {wcP : List ℕ}
    {svP : ℕ → ℕ} {VP : ℕ → Equiv.Perm (Σ s, Fin ((plusTDatum X 𝐑 𝐱).slots s))}
    {litP : ℕ → Option (Σ a : Fin (plusTDatum X 𝐑 𝐱).letters, Fin ((plusTDatum X 𝐑 𝐱).readerCount a))}
    (htP : TurnValuesAt refP kindP wcP psC svP VP litP yP tP)
    (hwcP : wcP.length = nTurns (𝐐).X (𝐰𝐬) (𝐜𝐮) (𝐃𝐩)) (hlitP : ∀ m, litP m = none) (hrefP : ∀ m, refP m)
    (hkindP : ∀ j, kindP j = (𝐤𝐢𝐧𝐝𝐏) j) (hsvP : ∀ m, svP m = svOf (𝐭𝐝) m)
    (hVP : ∀ m, VP m = turnValue (Equiv.Perm 𝐕) (plusTau X 𝐑 𝐱) (leafBase (𝐍𝐩)) (𝐏𝐩) (𝐭𝐝) (𝐥𝐞𝐚𝐟𝐏) m)
    {tQ : List (Fin 𝐝)} {refOK : ℕ → Prop} {wc : List ℕ} {sv : ℕ → ℕ}
    {Vl : ℕ → Equiv.Perm (Σ s, Fin ((plusTDatum X 𝐑 𝐱).slots s))}
    {lit : ℕ → Option (Σ a : Fin (plusTDatum X 𝐑 𝐱).letters, Fin ((plusTDatum X 𝐑 𝐱).readerCount a))}
    (ht : TurnValuesAt refOK (𝐤𝐢𝐧𝐝) wc ps' sv Vl lit (𝐲𝐩) tQ) (hwc : wc.length = nTurns (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) (𝐞𝐯))
    (hlit : ∀ m, lit m = none) (href : ∀ m, refOK m) (hsvD : ∀ m, sv m = svOf (𝐝𝐚𝐭𝐚) m)
    (hVD : ∀ m, Vl m = turnValue (Equiv.Perm 𝐕) (plusTau X 𝐑 𝐱) (leafBase (𝐕𝐪).length) (𝐏𝐪) (𝐝𝐚𝐭𝐚) (𝐥𝐞𝐚𝐟𝐐) m)
    {hh oP : ℕ} {qc : ℕ × Bool} (hcup : (hh, oP, CExpr.cup qc) ∈ wordNodesFrom (𝐃𝐩) 0 0)
    (hfl : isLitNode ((𝐂𝐚).plusProgram r.program) qc.1 = false) (hX : qc.1 < (𝐂𝐚).n0 r.program)
    {off oQ l : ℕ} {s t : ℕ × Bool} (hoff : (off, oQ, CExpr.table l s t) ∈ wordNodesFrom (𝐞𝐯) 0 0)
    (hl : coreStripL (𝐤) l = true)
    (hsite : Record.privStripSite (𝐂𝐚) (𝐄) (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) r off = some (hh, oP, .cup qc))
    {k M M' : ℕ} (hk : k < 2 * (portWordAt (𝐰𝐬) qc).length)
    (hM : ((oP, cupIdx (portWordAt (𝐰𝐬) qc).length k), M) ∈ turnLetters (𝐐).X (𝐰𝐬) (𝐜𝐮) plusTabTurns (𝐃𝐩) 0 0)
    (hM' : ((oQ, (portWordAt (𝐰𝐬𝐩) s).length + cupIdx (portWordAt (𝐰𝐬) qc).length k), M') ∈
      turnLetters (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) (𝐓𝐓) (𝐞𝐯) 0 0) :
    TurnEq tP tQ M M' := by
  have : @RecordDatum.PrincipalReaders (𝐐).L (plusTDatum X 𝐑 𝐱) := concPrincipal X
  obtain ⟨hcl, -, -, -, hinv, hplus, -, -, -, hs0, ht0⟩ := S.pieces.outcome_spec h
  obtain ⟨hwt, hcov, hroot, -⟩ := outcome_facts (𝐂𝐚) (𝐫𝐤) hinv hplus hcl
  have hsQ := plusRoot_outcome X Cp.tagPeriod hinv hplus hcl
  have hsP := evalRoot_outcome X Cp.tagPeriod hinv hplus hcl
  have hσ : ∀ s c, (concTL X).σ ((𝐐).X.letterOf ((𝐂𝐚).colourLetter s c)) = 1 := fun s c => by
    rw [kitCatalogue_colourLetter X (routeBlocks X) (routeBanks X) s c]
    exact kit_sigma_colour X 𝐑 𝐱 s c
  obtain ⟨eP, psP, hEP⟩ := Record.plusWith_closes (𝐂𝐚) (𝐬𝐭) (𝐫𝐤) r
    (plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X) r.program)
    (plusCatalogue_oldWords X (routeBlocks X) (routeBanks X) r.program) hwt hcov hroot ⟨hs0, ht0⟩
  set n := (portWordAt (𝐰𝐬) qc).length with hn
  set j := cupIdx n k with hjdef
  -- the public coordinate
  have hfP : ∀ e ∈ wordNodesFrom (𝐃𝐩) 0 0, (nodeData (concTL X) (𝐐).X.letterOf (concTl X) (concReaders X) (𝐭𝐮𝐫𝐧𝐬)
      liftsP (𝐏𝐩) e).length = nTurns (𝐐).X (𝐰𝐬) (𝐜𝐮) e.2.2 :=
    plusTurns_fit_kit X (routeBlocks X) (routeBanks X) (𝐫𝐤) r (concTL X) (concTl X)
      (fun y => plusWord_hmate X 𝐑 𝐱 y) (fun y l => plusWord_hdual X 𝐑 𝐱 y l) (concReaders X)
      (Record.publicM (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r) liftsP (𝐜𝐮) hwt hcov (Option.isSome_iff_exists.mpr ⟨_, hEP⟩)
  have hTp : TurnsIn (𝐐).X (𝐰𝐬) (𝐜𝐮) plusTabTurns (fun _ => True) (𝐃𝐩) 0 0 :=
    plusTurnsIn_kit X (routeBlocks X) (routeBanks X) (𝐰𝐬) (𝐜𝐮) (fun _ => True) (𝐃𝐩) 0 0 hEP
  obtain ⟨i, -, hdi, hLT⟩ := turnDataL_at_node (concTL X) (𝐐).X.letterOf (concTl X) (concReaders X) (𝐐).X (𝐰𝐬) (𝐜𝐮)
    plusTabTurns (𝐭𝐮𝐫𝐧𝐬) liftsP (𝐏𝐩) (fun _ => True) (𝐃𝐩) hfP hTp hcup hM trivial
  have hmN : hh + Record.publicM (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r ≤ 𝐍𝐩 := by
    have := Record.offset_lt_nWord hcup
    simp only at this
    unfold Record.publicN
    omega
  have hleafM := Record.publicLeaf_member (wl := (routeBlocks X).wl) (concTL X) (concHτ X) (𝐜𝐨𝐝𝐞) yP hcup
  simp only [Record.publicMember, hfl, Bool.false_eq_true, ↓reduceIte] at hleafM
  have hdN : ∀ h ∈ (𝐏𝐩).decos, h ≤ 𝐍𝐩 ∧ h ≠ 0 := by
    intro h hh
    obtain ⟨h0, hl'⟩ := Record.decos_plusP0R hh
    refine ⟨?_, Nat.ne_of_gt h0⟩
    unfold Record.publicN Record.publicM Record.plusP0R
    rw [List.length_append]
    exact le_trans (le_trans hl'.le (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
  have hdD : ∀ h ∈ (𝐏𝐩).decos,
      (⟨(𝐥𝐞𝐚𝐟𝐏 h).1, (𝐥𝐞𝐚𝐟𝐏 h).2⟩ : (plusTDatum X 𝐑 𝐱).Perms ⋊[actHom (concHτ X).act (concHτ X).mul] Equiv.Perm 𝐕) =
        Record.decoValD (𝐂𝐚) (𝐫𝐤) (concTL X) (concHτ X) (𝐜𝐨𝐝𝐞) r yP
          (Record.startValR (𝐂𝐚) (𝐫𝐤) (concTL X) (concHτ X) (𝐜𝐨𝐝𝐞) r yP) h :=
    fun h hh => Record.publicLeaf_deco (Cat := 𝐂𝐚) (wl := (routeBlocks X).wl) (K := 𝐫𝐤) (r := r)
      (concTL X) (concHτ X) (𝐜𝐨𝐝𝐞) yP hh
  have hz : (𝐥𝐞𝐚𝐟𝐏) 0 = (1, 1) := Record.publicLeaf_zero (Cat := 𝐂𝐚) (wl := (routeBlocks X).wl) (K := 𝐫𝐤) (r := r)
    (concTL X) (concHτ X) (𝐜𝐨𝐝𝐞) yP
  obtain ⟨j', -, hxj, tl₀, hdm, hlab, hval⟩ := cupSlot_value (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r rfl (concTL X)
    (concHτ X) (𝐜𝐨𝐝𝐞) (concTl X) plusTabTurns (fun y => plusWord_hmate X 𝐑 𝐱 y) (fun y l => plusWord_hdual X 𝐑 𝐱 y l)
    (concReaders X) yP (Record.startValR (𝐂𝐚) (𝐫𝐤) (concTL X) (concHτ X) (𝐜𝐨𝐝𝐞) r yP)
    (Record.publicM (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r)
    (wordExtras ((𝐂𝐚).plusProgram r.program) (Record.wordExtraLab (𝐂𝐚) (𝐫𝐤) r) (𝐃𝐩)) liftsP (𝐍𝐩) (𝐥𝐞𝐚𝐟𝐏)
    hz hcup hX hfl hLT hmN hleafM hdD hdN (m := M) (𝐭𝐝) hdi
  have hj' : j' = j := (Prod.mk.inj hxj).2.symm
  subst j'
  -- the public start variable, its kind and its value in the tuple
  have hnc : ∀ e ∈ wordNodesFrom (𝐃𝐩) 0 0, ∀ i,
      LeafTurn (R₀ := (𝐐).R) (𝐰𝐬) plusTabTurns e.2.1 e.2.2 (oP, j) i →
        ¬ Record.ColourHead (concreteCat X) (𝐫𝐤) r e := by
    intro e he i' hi' hcol
    have h1 : (oP, j).1 = e.2.1 := leafTurn_fst (𝐰𝐬) plusTabTurns hi'
    simp only at h1
    have hJ : e.2.2 = .cup qc := by
      have hl1 := mem_leavesFrom_of_wordNodes _ he
      have hl2 := mem_leavesFrom_of_wordNodes _ hcup
      rw [← h1] at hl1
      exact leaf_unique hl1 hl2
    have := hcol.1 qc (Or.inl hJ)
    rw [hfl] at this
    exact Bool.false_ne_true this
  obtain ⟨x₀, -, xs, -, -, is, hv, -, -, hkP, hyP, -⟩ :=
    publicHcoord_concrete X S h liftsP a₀ psC hps hlen yP hyC hM hnc
  have hsvt : svOf (𝐭𝐝) M = tl₀.2.1.1 := svOf_read_inl hdm
  rw [hsvt] at hv hkP hyP
  -- the private coordinate
  have hleafQ := mem_leavesFrom_of_wordNodes _ hoff
  have hltr := coreStripL_ne_trLabel X l hl
  obtain ⟨hh', o', q', hsite', -, hYw⟩ := hY _ hoff l s t rfl hltr hl
  rw [hsite] at hsite'
  have heq : qc = q' := by
    simp only [Option.some.injEq, Prod.mk.injEq, CExpr.cup.injEq] at hsite'
    exact hsite'.2.2
  subst q'
  rw [eraseDecorated_recordPlusDeco (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r rfl] at hYw
  have hs3 : (portWordAt (𝐰𝐬𝐩) s).length = 3 := by
    obtain ⟨en, hen⟩ := tableNode_entry hE (l, s, t) (tableNodes_of_leavesFrom _ _ _ _ _ _ hleafQ)
    obtain ⟨sd, hk⟩ : ∃ sd, (𝐤) l = some (.sl sd) := by
      unfold coreStripL at hl
      split at hl
      · exact ⟨_, by assumption⟩
      · cases hl
    obtain ⟨hsu, -⟩ := plusIslandTableI_stripShape X (routeBlocks X) (routeBanks X) hk
      (show plusIslandTableI X (routeBlocks X) (routeBanks X) l (portWordAt (𝐰𝐬𝐩) s) (portWordAt (𝐰𝐬𝐩) t) = some en
        from hen)
    rw [hsu]
    rfl
  have hnw : n = ((portWordAt (𝐰𝐬𝐩) t).length - (portWordAt (𝐰𝐬𝐩) s).length) / 2 := by
    rw [hn, show portWordAt (𝐰𝐬) qc = portWordAt ((𝐂𝐚).plusProgram r.program) qc from rfl, hYw,
      length_stripWord_word, hs3]
    rfl
  have hjn : j < ((portWordAt (𝐰𝐬𝐩) t).length - (portWordAt (𝐰𝐬𝐩) s).length) / 2 := by
    rw [← hnw, hjdef]; unfold cupIdx; split <;> omega
  have hTI : TurnsIn (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) (𝐓𝐓) (CarrierAt (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) (𝐞𝐯)) (𝐞𝐯) 0 0 :=
    privTurnsIn_carriers (routeRail X) (𝐰𝐬𝐩) (𝐞𝐯) (𝐞𝐯) 0 0 hE (fun e he => he)
  obtain ⟨hsvQ, hVQ⟩ := kit_hsv_strip X S h hY hE lifts' yP hTI hleafQ hl hjn hM' off hoff
  have hpl : Record.privStripLab (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) (Record.privVarOf (𝐬𝐫𝐜𝐬)) r
      off j = (Record.privVarOf (𝐬𝐫𝐜𝐬) (Record.pubCupLetter (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r qc j).2.1.1,
        (Record.pubCupLetter (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r qc j).2.1.2) := by
    unfold Record.privStripLab
    rw [hsite]
  rw [hpl] at hsvQ
  have hpv : Record.privStripVal (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) (concTL X) (concHτ X) (𝐜𝐨𝐝𝐞) r
      yP (Record.startValOf (𝐂𝐚) (𝐫𝐤) (concTL X) (concHτ X) (𝐜𝐨𝐝𝐞) r yP) off j =
      Record.memberValD (𝐂𝐚) (𝐫𝐤) (concTL X) (concHτ X) (𝐜𝐨𝐝𝐞) r yP qc.1 ⟨oP, 0, 0, qc.2⟩ *
        Record.decoProd (𝐂𝐚) (𝐫𝐤) r (concTL X) (concHτ X) (𝐜𝐨𝐝𝐞) yP
          (Record.startValR (𝐂𝐚) (𝐫𝐤) (concTL X) (concHτ X) (𝐜𝐨𝐝𝐞) r yP)
          (Record.pubCupLetter (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r qc j).2.2 := by
    unfold Record.privStripVal
    rw [hsite]
    rfl
  rw [hpv] at hVQ
  -- the variable of the start and its private copy
  have hvt : tl₀.2.1.1 = (Record.pubCupLetter (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r qc j).2.1.1 := by rw [hlab]
  rw [hvt] at hv hkP hyP
  have hkept := kit_some_mem_siteFrom_of_varLetters X (concTL X) ((𝐐).code (1 : (plusTDatum X 𝐑 𝐱).Perms)) hσ (𝐫𝐤)
    (recordKit_detached_src_false X Cp.tagPeriod) r hinv.backward (fun l : ℕ => l = plusTrLabel X 𝐑) hcov hsQ
    hsP (Option.isSome_iff_exists.mpr ⟨_, hEP⟩) hv
  have hvb := (varLetters_bounds (𝐃𝐩) 0 0 x₀ _ hv).2.2.2
  rw [Nat.zero_add] at hvb
  have hyD := getElem?_fillTuple_privVarOf dflt (𝐬𝐫𝐜𝐬) yP w hkept (by rw [hyl]; exact hvb)
  have hkP' := coordKind_liftKind (concTL X) (𝐐).X (𝐰𝐬) hEP a₀ hps hlen hvb hkP
  obtain ⟨more', hmore'⟩ := evalProgram_eq_append (𝐂𝐚) (𝐄) (𝐫𝐤) r
  have hkQ := kit_liftKind_privVarOf (X' := 𝐗) X (concTL X) ((𝐐).code (1 : (plusTDatum X 𝐑 𝐱).Perms)) hσ (𝐫𝐤)
    (recordKit_detached_src_false X Cp.tagPeriod) r hinv.backward more' hmore'
    (fun l : ℕ => l = plusTrLabel X 𝐑) hwt hcov hsQ hsP hEP rfl (by rw [← hmore']; exact hE) hkept hvb hkP'
  -- the bounds
  have hMl : M < wcP.length := by
    rw [hwcP]
    have hlt := lt_of_turnsIn (𝐃𝐩) 0 0 hTp _ M hM trivial
    rw [Nat.zero_add] at hlt
    exact hlt
  have hM'l : M' < wc.length := by
    rw [hwc]
    have hlt := lt_of_turnsIn (𝐞𝐯) 0 0 hTI _ M' hM' (fun q hq => by cases leaf_unique hq hleafQ)
    rw [Nat.zero_add] at hlt
    exact hlt
  refine turnEq_of_turnValuesAt htP ht hMl hM'l (hlitP M) (hlit M') (hrefP M) (href M') ?_ ?_ ?_
  · exact ((hVP M).trans hval).trans ((hVD M').trans hVQ).symm
  · exact (hkindP _).trans ((congrArg (fun u => (𝐤𝐢𝐧𝐝𝐏) (psC.getD u 0)) ((hsvP M).trans (hsvt.trans hvt))).trans
      (hkP.trans (hkQ.symm.trans (congrArg (fun u => (𝐤𝐢𝐧𝐝) (ps'.getD u 0)) ((hsvD M').trans hsvQ)).symm)))
  · exact (congrArg (fun u => (yP[u]?).map Fin.val) ((hsvP M).trans (hsvt.trans hvt))).trans
      ((congrArg (Option.map Fin.val) hyD).symm.trans
        (congrArg (fun u => ((𝐲𝐩)[u]?).map Fin.val) ((hsvD M').trans hsvQ)).symm)

end Kit

end SymPlGH.Paper.Section14Record
