module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxHsvRecord
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxRootRoute
public import SymPlGH.Paper.Section14RecordPlusEntryPrivTablePorts

/-!
# The start variables and the values of the island coordinates at the closed records of the run (Section 14.10,
Lemma 14.47; Lemma 14.37)

At a closed record of the run of Lemma 14.23, at the route kit, the turn data of the private oracle are those of the
private decorated program with the input references, its oracle table renamed past it, read at the lifts `lifts'`;
its values are the private values at the public tuple. A turn coordinate carried by an island letter has the start
variable and the value of that letter:

* at the letter `k` of the target of a leaf table of a decoder leaf, those of the letter `k` of the copy of the leaf
  (`kit_hsv_decoderLeaf`);
* at the far letter `j` of a strip table, those of the letter `j` of the strip, read off the cup of `D⁺` that the
  strip stands for (`kit_hsv_strip`).

The word nodes of the island cores are off the site map, every table of `D⁺` being a transport (`kit_privSiteMap_island`);
a strip table reads from the enlarged leg (`plusIslandTableI_stripShape`).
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
local notation "𝐰𝐬𝐩" => (Record.evalWith (𝐂𝐚) (𝐄) (𝐫𝐤) (𝐬𝐭) r).1
set_option hygiene false in
local notation "𝐓𝐓" => privTabTurns (plusTrLabel X 𝐑) (coreStripL (𝐤)) (coreLeafL (𝐤)) (𝐰𝐬𝐩)
set_option hygiene false in
local notation "𝐃𝐩" => Record.plusD (𝐂𝐚) (𝐫𝐤) r
set_option hygiene false in
local notation "𝐬𝐫𝐜𝐬" => (siteFrom (𝐐).X (Record.tws (𝐂𝐚) (𝐫𝐤) r) (fun l : ℕ => l = plusTrLabel X (routeTyping X))
    (islandSitesB (kitForced X (routeBlocks X) (routeBanks X))
      ((𝐐).code (1 : (plusTDatum X (routeTyping X) (concExtra X)).Perms))) (𝐃𝐩) (𝐞𝐯)).1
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

/-- **A strip label is no transport label.** -/
theorem coreStripL_ne_trLabel (l : ℕ) (hl : coreStripL (𝐤) l = true) : l ≠ plusTrLabel X (𝐑) := by
  rintro rfl
  unfold coreStripL at hl
  rw [routeCoreOf_transportLabel X] at hl
  exact Bool.false_ne_true hl

/-- **A word node of the evaluation expression at a closed record with a table off the transport label is off the
site map**: every table of `D⁺` carries the transport label. -/
theorem kit_privSiteMap_island (S : Section14Concrete X Cp) {x : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run x).outcome = some (r, root)) {off o l : ℕ} {s t : ℕ × Bool}
    (hoff : (off, o, CExpr.table l s t) ∈ wordNodesFrom (𝐞𝐯) 0 0) (hl : l ≠ plusTrLabel X (𝐑)) :
    Record.privSiteMap (𝐂𝐚) (𝐄) (𝐫𝐤) (𝐬𝐭) r (off, o, CExpr.table l s t) = none := by
  obtain ⟨hcl, -, -, -, hinv, hplus, -, -, -, -, -⟩ := S.pieces.outcome_spec h
  obtain ⟨hT, -⟩ := plusD_tables_caps_outcome X Cp.tagPeriod hinv hplus hcl
  cases hs : Record.privSiteMap (𝐂𝐚) (𝐄) (𝐫𝐤) (𝐬𝐭) r (off, o, CExpr.table l s t) with
  | none => rfl
  | some e' =>
      exfalso
      obtain ⟨he', hJ⟩ := privSiteMap_spec (𝐂𝐚) (𝐄) (𝐫𝐤) (𝐬𝐭) r rfl
        (evalRoot_outcome X Cp.tagPeriod hinv hplus hcl) (plusRoot_outcome X Cp.tagPeriod hinv hplus hcl) hoff hs
      exact hl (hT e' he' l s t hJ)

/-- **A turn coordinate carried by the letter `k` of the target of a decoder leaf has the start variable and the value
of the letter `k` of the copy of the leaf** (the premise `hsv` of `kit_decoderLeafCoord`), at a closed record of the
run, at the route kit: the start variable of the label of the copy (`Record.privCopyLab`) and the value of the copy at
the public tuple (`Record.privIslVal`). -/
theorem kit_hsv_decoderLeaf (S : Section14Concrete X Cp) {x : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run x).outcome = some (r, root))
    (hY : ∀ e ∈ wordNodesFrom (𝐞𝐯) 0 0, ∀ l s t, e.2.2 = .table l s t →
      l ≠ (𝐂𝐚).transLabel → coreStripL (𝐤) l = true → ∃ hh o q,
        Record.privStripSite (𝐂𝐚) (𝐄) (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) r e.1 = some (hh, o, .cup q) ∧
        q.1 < (Record.plusDecoProgram (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r).length ∧
        portWordAt (eraseDecorated (Record.plusDecoProgram (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r)) q =
          stripWord (portWordAt (Record.evalProgram (𝐂𝐚) (𝐄) (𝐫𝐤) r) t))
    {e' : OExpr (𝐐).R.signature [] []} {ps' : List ℕ} (hE : CExpr.expandVars (𝐗) (𝐰𝐬𝐩) (𝐞𝐯) = some (⟨[], [], e'⟩, ps'))
    (lifts' : List (List (Equiv.Perm 𝐕))) (yP : List (Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X)))))
    (hTI : TurnsIn (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) (𝐓𝐓) (CarrierAt (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) (𝐞𝐯)) (𝐞𝐯) 0 0)
    {o l : ℕ} {s t : ℕ × Bool} (hleaf : (o, CExpr.table l s t) ∈ leavesFrom (𝐞𝐯) 0) (hl : coreLeafL (𝐤) l = true)
    {k m : ℕ} (hm : ((o, (portWordAt (𝐰𝐬𝐩) s).length + k), m) ∈ turnLetters (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) (𝐓𝐓) (𝐞𝐯) 0 0) :
    ∀ off, (off, o, CExpr.table l s t) ∈ wordNodesFrom (𝐞𝐯) 0 0 →
      svOf (𝐝𝐚𝐭𝐚) m = (Record.privCopyLab (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) (coreLeafL (𝐤))
        (Record.privVarOf (𝐬𝐫𝐜𝐬)) r off k).1 ∧
      turnValue (Equiv.Perm 𝐕) (plusTau X 𝐑 𝐱) (leafBase (𝐕𝐪).length) (𝐏𝐪) (𝐝𝐚𝐭𝐚) (𝐥𝐞𝐚𝐟𝐐) m =
        listHom (concHτ X).act (concHτ X).mul
          (Record.privIslVal (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (𝐗) (coreStripL (𝐤)) (coreLeafL (𝐤)) (concTL X)
            (concHτ X) (𝐜𝐨𝐝𝐞) r yP (Record.startValOf (𝐂𝐚) (𝐫𝐤) (concTL X) (concHτ X) (𝐜𝐨𝐝𝐞) r yP) off k) := by
  intro off hoff
  obtain ⟨hcl, -, -, -, hinv, hplus, -, -, -, -, -⟩ := S.pieces.outcome_spec h
  obtain ⟨hwt, hcov, -, -⟩ := outcome_facts (𝐂𝐚) (𝐫𝐤) hinv hplus hcl
  have hltr := coreLeafL_ne_trLabel (X := X) l hl
  have hsl : coreStripL (𝐤) l = false := (coreLeaf_disj _ l hl).2
  have hfR := privTurns_fit_kit X (routeBlocks X) (routeBanks X) (concTL X) (concTl X) (concReaders X)
    (fun y => plusWord_hmate X 𝐑 𝐱 y) (fun y l => plusWord_hdual X 𝐑 𝐱 y l) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭)
    (Record.privVarOf (𝐬𝐫𝐜𝐬)) r hwt hcov rfl hY (Option.isSome_iff_exists.mpr ⟨_, hE⟩) (𝐏𝐪).length lifts'
  have htab : (𝐓𝐓) l s t = privLeafTurns (𝐰𝐬𝐩) t := by
    unfold privTabTurns
    simp [hltr, hsl, hl]
  have hu : CarrierAt (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) (𝐞𝐯) (o, (portWordAt (𝐰𝐬𝐩) s).length + k) := by
    intro q hq
    cases leaf_unique hq hleaf
  exact privHsv_leaf_record (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (𝐗) (coreStripL (𝐤)) (coreLeafL (𝐤)) (concTL X)
    (concHτ X) (𝐜𝐨𝐝𝐞) (Record.privVarOf (𝐬𝐫𝐜𝐬)) (concTl X) (concReaders X) (fun y => plusWord_hmate X 𝐑 𝐱 y)
    (fun y l => plusWord_hdual X 𝐑 𝐱 y l) (𝐜𝐮) (𝐓𝐓) _ (routeRail X) _ lifts' r yP hfR hTI hoff hltr hsl hl htab
    (kit_privSiteMap_island X S h hoff hltr) hm hu

/-- **A turn coordinate carried by the far letter `j` of a strip has the start variable and the value of the letter
`j` of the strip** (the premise `hsv` of `kit_stripCoord`, at the strip labels `coreStripL`), at a closed record of the
run, at the route kit: the start variable of the label of the letter `j` of the strip (`Record.privStripLab`) and the
value of the turn slot `j` of the cup of `D⁺` that the strip stands for (`Record.privStripVal`), at the public tuple. -/
theorem kit_hsv_strip (S : Section14Concrete X Cp) {x : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run x).outcome = some (r, root))
    (hY : ∀ e ∈ wordNodesFrom (𝐞𝐯) 0 0, ∀ l s t, e.2.2 = .table l s t →
      l ≠ (𝐂𝐚).transLabel → coreStripL (𝐤) l = true → ∃ hh o q,
        Record.privStripSite (𝐂𝐚) (𝐄) (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) r e.1 = some (hh, o, .cup q) ∧
        q.1 < (Record.plusDecoProgram (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r).length ∧
        portWordAt (eraseDecorated (Record.plusDecoProgram (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r)) q =
          stripWord (portWordAt (Record.evalProgram (𝐂𝐚) (𝐄) (𝐫𝐤) r) t))
    {e' : OExpr (𝐐).R.signature [] []} {ps' : List ℕ} (hE : CExpr.expandVars (𝐗) (𝐰𝐬𝐩) (𝐞𝐯) = some (⟨[], [], e'⟩, ps'))
    (lifts' : List (List (Equiv.Perm 𝐕))) (yP : List (Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X)))))
    (hTI : TurnsIn (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) (𝐓𝐓) (CarrierAt (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) (𝐞𝐯)) (𝐞𝐯) 0 0)
    {o l : ℕ} {s t : ℕ × Bool} (hleaf : (o, CExpr.table l s t) ∈ leavesFrom (𝐞𝐯) 0) (hl : coreStripL (𝐤) l = true)
    {j m : ℕ} (hj : j < ((portWordAt (𝐰𝐬𝐩) t).length - (portWordAt (𝐰𝐬𝐩) s).length) / 2)
    (hm : ((o, (portWordAt (𝐰𝐬𝐩) s).length + j), m) ∈ turnLetters (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) (𝐓𝐓) (𝐞𝐯) 0 0) :
    ∀ off, (off, o, CExpr.table l s t) ∈ wordNodesFrom (𝐞𝐯) 0 0 →
      svOf (𝐝𝐚𝐭𝐚) m = (Record.privStripLab (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤))
        (Record.privVarOf (𝐬𝐫𝐜𝐬)) r off j).1 ∧
      turnValue (Equiv.Perm 𝐕) (plusTau X 𝐑 𝐱) (leafBase (𝐕𝐪).length) (𝐏𝐪) (𝐝𝐚𝐭𝐚) (𝐥𝐞𝐚𝐟𝐐) m =
        listHom (concHτ X).act (concHτ X).mul
          (Record.privStripVal (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) (concTL X) (concHτ X) (𝐜𝐨𝐝𝐞) r yP
            (Record.startValOf (𝐂𝐚) (𝐫𝐤) (concTL X) (concHτ X) (𝐜𝐨𝐝𝐞) r yP) off j) := by
  intro off hoff
  obtain ⟨hcl, -, -, -, hinv, hplus, -, -, -, -, -⟩ := S.pieces.outcome_spec h
  obtain ⟨hwt, hcov, -, -⟩ := outcome_facts (𝐂𝐚) (𝐫𝐤) hinv hplus hcl
  have hltr := coreStripL_ne_trLabel X l hl
  have hfR := privTurns_fit_kit X (routeBlocks X) (routeBanks X) (concTL X) (concTl X) (concReaders X)
    (fun y => plusWord_hmate X 𝐑 𝐱 y) (fun y l => plusWord_hdual X 𝐑 𝐱 y l) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭)
    (Record.privVarOf (𝐬𝐫𝐜𝐬)) r hwt hcov rfl hY (Option.isSome_iff_exists.mpr ⟨_, hE⟩) (𝐏𝐪).length lifts'
  have htab : (𝐓𝐓) l s t = privStripTurns (𝐰𝐬𝐩) s t := by
    unfold privTabTurns
    rw [if_neg hltr, if_pos hl]
  have hu : CarrierAt (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) (𝐞𝐯) (o, (portWordAt (𝐰𝐬𝐩) s).length + j) := by
    intro q hq
    cases leaf_unique hq hleaf
  obtain ⟨hh, o', q, hsite, hq, hYw⟩ := hY _ hoff l s t rfl hltr hl
  -- the strip reads from the enlarged leg
  have hs3 : (portWordAt (𝐰𝐬𝐩) s).length = 3 := by
    obtain ⟨en, hen⟩ := tableNode_entry hE (l, s, t) (tableNodes_of_leavesFrom _ _ _ _ _ _ hleaf)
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
  exact privHsv_strip_record (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (𝐗) (coreStripL (𝐤)) (coreLeafL (𝐤)) (concTL X)
    (concHτ X) (𝐜𝐨𝐝𝐞) (Record.privVarOf (𝐬𝐫𝐜𝐬)) (concTl X) (concReaders X) (fun y => plusWord_hmate X 𝐑 𝐱 y)
    (fun y l => plusWord_hdual X 𝐑 𝐱 y l) (𝐜𝐮) (𝐓𝐓) _ (routeRail X) _ lifts' r yP hfR hTI hoff hltr hl htab
    (kit_privSiteMap_island X S h hoff hltr) hsite hq hYw hs3 hj hm hu

end Kit

end SymPlGH.Paper.Section14Record
