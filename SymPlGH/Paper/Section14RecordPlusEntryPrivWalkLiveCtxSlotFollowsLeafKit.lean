module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxSlotFollowsLeafRecord
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxTurnValuesRoute
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandDecLeafCoord
public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoKitReads
public import SymPlGH.Paper.Section14RecordPlusEntryPrivDetachedDecs
public import SymPlGH.Paper.Section14RecordPlusEvalKitPortsBelow

/-!
# A reference slot of a leaf of an island core at the route kit (Section 14.10, Lemma 14.47; Lemma 14.37)

At a closed record at the end of the run, at the route kit, a reference slot of the private data carried by the letter
`k` of the target of a leaf of an island core is labelled `(v, 0)` by the start variable `v` of the walk of the letter,
and a bijection following its value carries a typed letter of a letter of `v` to a typed letter of the sort of the letter
of the slot (`slotFollows_decoderLeaf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

/-- **The leaves of an expression whose ports stand below have their ports below.** -/
theorem portsBelow_of_mem_leavesFrom {n : ℕ} {S : CouponSignature n} (m : ℕ) :
    ∀ (c : CExpr S) (o : ℕ), c.PortsBelow m → ∀ {p : ℕ} {J : CExpr S}, (p, J) ∈ leavesFrom c o → J.PortsBelow m
  | .comp f g, o, h, p, J, hJ => by
      rcases List.mem_append.mp hJ with hJ | hJ
      · exact portsBelow_of_mem_leavesFrom m f o h.1 hJ
      · exact portsBelow_of_mem_leavesFrom m g _ h.2 hJ
  | .tensor f g, o, h, p, J, hJ => by
      rcases List.mem_append.mp hJ with hJ | hJ
      · exact portsBelow_of_mem_leavesFrom m f o h.1 hJ
      · exact portsBelow_of_mem_leavesFrom m g _ h.2 hJ
  | .table _ _ _, _, h, _, _, hJ | .identity _, _, h, _, _, hJ | .cup _, _, h, _, _, hJ | .cap _, _, h, _, _, hJ
  | .occ _, _, h, _, _, hJ | .read _, _, h, _, _, hJ | .select _, _, h, _, _, hJ => by
      simp only [leavesFrom, List.mem_singleton, Prod.mk.injEq] at hJ
      obtain ⟨-, rfl⟩ := hJ
      exact h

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

open Classical in
/-- **A reference slot carried by a letter of the target of a leaf of an island core is reached from a typed letter of
its start variable along a bijection following its value, to a typed letter of the sort of its letter** (Lemma
14.47; Lemma 14.37), at a closed record at the end of the run, at the route kit,
the data read at the lifts of the turn coordinates: the label of the slot is the start variable `(v, 0)` of the walk
of the letter (`islLab_eq`), its value is the value of the walk (`privIslVal_eq`), the walk follows it from a typed
letter of a letter of `v` to the typed letter of the letter of the target (`islWalk_follows_ends`), and the four lifts
of the letter in the leaf entry read that letter or its dual (`leafLiftsL_sort`). -/
theorem slotFollows_decoderLeaf {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D}
    {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) (yP : List (Fin 𝐝))
    {e' : OExpr (𝐐).R.signature [] []} {ps' : List ℕ}
    (hE : CExpr.expandVars (𝐗) (𝐰𝐬𝐩) (𝐞𝐯) = some (⟨[], [], e'⟩, ps')) (NT : NodeTables (plusRD X 𝐑 𝐱).signature)
    {m : ℕ} {dl : ℕ × DecoLetter} (hdm : (𝐝𝐚𝐭𝐚)[m]? = some (.inl dl)) {o l : ℕ} {s t : ℕ × Bool}
    (hleaf : (o, CExpr.table l s t) ∈ leavesFrom (𝐞𝐯) 0) (hl : coreLeafL (𝐤) l = true) {k : ℕ}
    (hmk : ((o, (portWordAt (𝐰𝐬𝐩) s).length + k), m) ∈ turnLetters (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) (𝐓𝐓) (𝐞𝐯) 0 0) :
    dl.2.2.1.2 = 0 ∧ ∃ (x₀ : ℕ × ℕ) (a a' : Fin (plusTDatum X 𝐑 𝐱).letters) (φ : Equiv.Perm ℕ),
      (x₀, dl.2.2.1.1) ∈ varLetters (𝐞𝐯) 0 0 ∧
      LeafEntry (concTL X) (inPC (concTL X) (𝐗) (𝐰𝐬𝐩)) (outPC (concTL X) (𝐗) (𝐰𝐬𝐩)) (𝐗) (𝐰𝐬𝐩) 1 (𝐞𝐯) 0 x₀ a ∧
      Follows φ (turnValue (Equiv.Perm 𝐕) (plusTau X 𝐑 𝐱) (leafBase (𝐕𝐪).length) (𝐏𝐪) (𝐝𝐚𝐭𝐚) (𝐥𝐞𝐚𝐟𝐐) m) a a' ∧
      (plusTDatum X 𝐑 𝐱).letterSort a' = (plusTDatum X 𝐑 𝐱).letterSort ((plusTD X 𝐑 𝐱).lo dl.2.1) := by
  have : @RecordDatum.PrincipalReaders (𝐐).L (plusTDatum X 𝐑 𝐱) := concPrincipal X
  obtain ⟨hcl, -, -, -, hinv, hplus, -, -, -, -, -⟩ := H.concrete.pieces.outcome_spec h
  obtain ⟨hwt, hcov, -, -⟩ := outcome_facts (𝐂𝐚) (𝐫𝐤) hinv hplus hcl
  have hY := route_privStripWords X H h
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
  have hflat : (𝐂𝐚).flat r.program = flatD (routeBlocks X).wl r.program := rfl
  have hold := plusCatalogue_oldWords X (routeBlocks X) (routeBanks X) r.program
  have hltr := coreLeafL_ne_trLabel (X := X) l hl
  have hsl : coreStripL (𝐤) l = false := (coreLeaf_disj _ l hl).2
  obtain ⟨off, hoff⟩ := exists_wordNode_of_tableLeaf _ 0 0 hleaf
  -- the datum of the slot
  have hfR := privTurns_fit_kit X (routeBlocks X) (routeBanks X) (concTL X) (concTl X) (concReaders X)
    (fun y => plusWord_hmate X 𝐑 𝐱 y) (fun y l => plusWord_hdual X 𝐑 𝐱 y l) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭)
    (Record.privVarOf (𝐬𝐫𝐜𝐬)) r hwt hcov hflat hY (Option.isSome_iff_exists.mpr ⟨_, hE⟩) (𝐏𝐪).length (𝐥𝐢𝐟𝐭𝐬𝐪)
  have hTI := privTurnsIn_carriers (routeRail X) (𝐰𝐬𝐩) (𝐞𝐯) (𝐞𝐯) 0 0 hE (fun e he => he)
  have htab : (𝐓𝐓) l s t = privLeafTurns (𝐰𝐬𝐩) t := privTabTurns_leaf X _ hl s t
  have hu : CarrierAt (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) (𝐞𝐯) (o, (portWordAt (𝐰𝐬𝐩) s).length + k) := by
    intro q hq
    cases leaf_unique hq hleaf
  obtain ⟨i, t₀, hk, hi, hdata, hlab, hlet, hval⟩ := privHsv_leaf_datum (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭)
    (𝐗) (coreStripL (𝐤)) (coreLeafL (𝐤)) (concTL X) (concHτ X) (𝐜𝐨𝐝𝐞) (Record.privVarOf (𝐬𝐫𝐜𝐬)) (concTl X)
    (concReaders X) (fun y => plusWord_hmate X 𝐑 𝐱 y) (fun y l => plusWord_hdual X 𝐑 𝐱 y l) (𝐜𝐮) (𝐓𝐓) _
    (routeRail X) _ (𝐥𝐢𝐟𝐭𝐬𝐪) r yP (plusTD X 𝐑 𝐱).lo (fun y l => plusWord_hlo X 𝐑 𝐱 y l) hfR hTI hoff hltr hsl hl
    htab (kit_privSiteMap_island X H.concrete h hoff hltr) hmk hu
  have hdd := hdata.symm.trans hdm
  simp only [Option.some.injEq, Sum.inl.injEq] at hdd
  subst hdd
  -- the walk of the letter
  have hcont := kit_privLeafCont_leaf X (routeBlocks X) (routeBanks X) (𝐫𝐤) r hcov hold hin
    (Record.fwdOut (𝐂𝐚) (𝐫𝐤) r) (𝐬𝐭) (𝐰𝐬𝐩) ⟨[], (List.append_nil _).symm⟩ (routeRail X) hE hleaf hl k hk
  have hp : (𝐏𝐒) l s t k := Or.inr ⟨hl, hk, hcont⟩
  obtain ⟨v, i₀, hch⟩ := route_islLeafChain X (𝐫𝐤) NT r hcov hold hin hdec (Record.fwdOut (𝐂𝐚) (𝐫𝐤) r) (𝐬𝐭)
    (𝐰𝐬𝐩) ⟨[], (List.append_nil _).symm⟩ (routeRail X) hE hleaf hl hk hp
  have hw : islWalk (𝐰𝐬𝐩) (coreStripL (𝐤)) (coreLeafL (𝐤)) (𝐞𝐯) o (CExpr.table l s t) k = some (v,
      [(some (FlowStep.band (i₀ + 1) k), true), (some (FlowStep.band i₀ (1 + k)), true),
        (some (FlowStep.cross o k), true)]) := by
    simp only [islWalk, hsl, hl, and_self, ↓reduceIte]
    exact hch
  have hsb : islStripB (coreStripL (𝐤)) (CExpr.table l s t : CExpr (𝐐).R.signature) = false := by
    simp [islStripB, hsl]
  -- the label
  have hlab' := islLab_eq (𝐰𝐬𝐩) (coreStripL (𝐤)) (coreLeafL (𝐤))
    (Record.privStripLab (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) (Record.privVarOf (𝐬𝐫𝐜𝐬)) r)
    (𝐞𝐯) hoff k
  simp only [hsb, Bool.false_eq_true, ↓reduceIte, hw, Option.map_some, Option.getD_some] at hlab'
  have hL : t₀.2.1 = (v, 0) := hlab.trans hlab'
  -- the value
  have hv2 := privIslVal_eq (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (𝐗) (coreStripL (𝐤)) (coreLeafL (𝐤)) (concTL X)
    (concHτ X) (𝐜𝐨𝐝𝐞) r yP (Record.startValOf (𝐂𝐚) (𝐫𝐤) (concTL X) (concHτ X) (𝐜𝐨𝐝𝐞) r yP) hoff k
  simp only [hsb, Bool.false_eq_true, ↓reduceIte] at hv2
  erw [hw] at hv2
  simp only [Option.map_some, Option.getD_some] at hv2
  -- the chain of the walk
  have hcrossR := privCross_kit (X := X) (B := routeBlocks X) (V := routeBanks X) (routeRail X) (𝐰𝐬𝐩) _ hE
  have hshareR := privShare_kit (X := X) (B := routeBlocks X) (V := routeBanks X) (routeRail X) (𝐰𝐬𝐩)
    (fun a h => plusSm_of_routeRail X 𝐑 𝐱 a h) _ hE
  obtain ⟨x₀, s', a, a', hv, -, ha, ha', hf⟩ := islWalk_follows_ends (concTL X) (concHτ X) (𝐜𝐨𝐝𝐞) (𝐗) (𝐰𝐬𝐩)
    (plusSm X 𝐑 𝐱) (𝐜𝐮) (fun l s t j => decide ((𝐏𝐒) l s t j)) (𝐓𝐓) (coreStripL (𝐤)) (coreLeafL (𝐤)) (𝐞𝐯)
    (letTyped_of_expandVars _ _ _ hE) (fun x => plusLifts_mate X 𝐑 𝐱 x) (fun l x => plusLifts_dual X 𝐑 𝐱 l x)
    (plusTDatum_sort_dual X 𝐑 𝐱) (fun o l s t j hJ hj hp => hcrossR o l s t j hJ hj (of_decide_eq_true hp))
    hshareR yP hleaf (fun l' s' t' hJ' _ _ => by
      cases hJ'
      exact ⟨hk, decide_eq_true hp⟩) hw
  -- the typed letter of the end
  have hend := leafEntry_table_tgt (concTL X) (𝐗) (𝐰𝐬𝐩) hoff ha'
  -- the lifts of the turn coordinates of the leaf
  obtain ⟨more, hmore⟩ := eraseDecorated_privP0I (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤))
    (coreLeafL (𝐤)) (Record.privVarOf (𝐬𝐫𝐜𝐬)) r hflat
  have hports := Record.evalWith_portsBelow_kit X (routeBlocks X) (routeBanks X) (𝐫𝐤) (𝐬𝐭) r hwt hcov
  have hpt : (CExpr.table l s t : CExpr (𝐐).R.signature).PortsBelow (𝐰𝐬𝐩).length :=
    portsBelow_of_mem_leavesFrom _ (𝐞𝐯) 0 hports hleaf
  have hwn : off < wordCount (𝐞𝐯) := by
    have := offset_mem_wordNodesFrom hoff
    rw [← nWord_eq_wordCount]
    simpa using this.2
  set ρ := (wordLiftsC (outPC (concTL X) (𝐗) (𝐰𝐬𝐩)) 1 (𝐞𝐯)).getD off 1 with hρ
  have hlifts : (𝐥𝐢𝐟𝐭𝐬𝐪).getD off [] = leafLiftsL (leftLift (concTL X).σ ((portWordAt (𝐰𝐬𝐩) t).map (𝐗).letterOf) ρ)
      ((portWordAt (𝐰𝐬𝐩) t).map fun y => (concTL X).σ ((𝐗).letterOf y)) := by
    show (slotLiftsC (concTL X) (𝐗) (eraseDecorated (𝐏𝐪)) (turnCoords (𝐗) (𝐜𝐮) (eraseDecorated (𝐏𝐪)))
      (outPC (concTL X) (𝐗) (eraseDecorated (𝐏𝐪))) 1 (𝐞𝐯)).getD off [] = _
    rw [getD_slotLiftsC (concTL X) (𝐗) _ _ _ 1 (𝐞𝐯) hwn]
    erw [getD_wordNodesC hoff]
    rw [hmore]
    erw [wordLiftsC_append (concTL X) (𝐗) (𝐰𝐬𝐩) more 1 (𝐞𝐯) hports]
    have hEt := expandVars_append (𝐗) (𝐰𝐬𝐩) more (CExpr.table l s t) hpt
    obtain ⟨⟨E₀, ps₀⟩, hE₀⟩ := Option.isSome_iff_exists.mp
      (expands_of_mem_leavesFrom (𝐗) (𝐰𝐬𝐩) (𝐞𝐯) 0 (Option.isSome_iff_exists.mpr ⟨_, hE⟩) _ hleaf)
    change CExpr.expandVars (𝐗) (𝐰𝐬𝐩) (CExpr.table l s t) = _ at hE₀
    rw [← hEt] at hE₀
    have hE₀' := hE₀
    simp only [CExpr.expandVars, Option.map_eq_some_iff] at hE₀'
    obtain ⟨e, he, hEe⟩ := hE₀'
    cases hEe
    have hwp : turnCoords (𝐗) (𝐜𝐮) (𝐰𝐬𝐩 ++ more) (.table l s t) = readSlots e := by simp only [turnCoords, he]
    erw [nodeSlotLifts_eq_readLifts (T := concTL X) (ρ := ρ) hE₀ hwp]
    have hpw : portWordAt (𝐰𝐬𝐩 ++ more) t = portWordAt (𝐰𝐬𝐩) t := portWordAt_append _ more hpt.2
    obtain ⟨-, h2⟩ := plusIslandTableI_lifts X (routeBlocks X) (routeBanks X) l _ _ e he
    obtain ⟨Z, hZ1, hZ2⟩ := h2 hl
    have hrl := plusIslandTableI_islReads X (routeBlocks X) (routeBanks X) he
    unfold islReads at hrl
    rw [if_neg hltr, hsl, if_neg Bool.false_ne_true, hl, if_pos rfl, List.map_flatMap] at hrl
    simp only [List.map_cons, List.map_nil] at hrl
    have hZv := map_eq_of_flatMap_four (plusLo X 𝐑 𝐱) (fun y => plusLo X 𝐑 𝐱 (dualLetter y)) Z _
      (hZ2.symm.trans hrl)
    have h1 : Z.map (fun y => (concTL X).σ (plusLo X 𝐑 𝐱 y)) =
        (portWordAt (𝐰𝐬𝐩 ++ more) t).map (fun y => (concTL X).σ (plusLo X 𝐑 𝐱 y)) := by
      have hm : ∀ W : Word, W.map (fun y => (concTL X).σ (plusLo X 𝐑 𝐱 y)) =
          (W.map (plusLo X 𝐑 𝐱)).map (concTL X).σ := fun W => by erw [List.map_map]; rfl
      rw [hm Z, hm, hZv]
    erw [hZ1 ρ, h1, hpw]
    rfl
  obtain ⟨b, hb, hsort⟩ := leafLiftsL_sort (concTL X) (𝐗).letterOf (fun l y => plusLifts_dual X 𝐑 𝐱 l y)
    (plusTDatum_sort_dual X 𝐑 𝐱) (portWordAt (𝐰𝐬𝐩) t) (leftLift (concTL X).σ ((portWordAt (𝐰𝐬𝐩) t).map (𝐗).letterOf) ρ)
    k i hk hi
  have hb' : b = a' := Option.some.inj (hb.symm.trans hend)
  subst hb'
  have hs' : (plusTDatum X 𝐑 𝐱).letterSort b = (plusTDatum X 𝐑 𝐱).letterSort ((plusTD X 𝐑 𝐱).lo t₀.1) := by
    rw [hlet, hlifts]
    exact hsort.symm
  refine ⟨by rw [hL], x₀, a, b, chainTransportS (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (inPC (concTL X) (𝐗) (𝐰𝐬𝐩))
    (outPC (concTL X) (𝐗) (𝐰𝐬𝐩)) (𝐗) (𝐰𝐬𝐩) 1 (𝐞𝐯) yP s', by rw [hL]; exact hv, ha, ?_, hs'⟩
  erw [hval, hv2]
  exact hf

end Kit

end SymPlGH.Paper.Section14Record
