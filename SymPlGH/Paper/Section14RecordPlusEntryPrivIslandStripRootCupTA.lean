module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripRootSlots
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripRootCodesKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxStripPremBends

/-!
# The agreement of the second cups of a detached hole at the oracle tuples (Section 14.10, Lemma 14.47; Lemma
14.37)

At a closed record of the run of Lemma 14.23, at the route kit, a strip standing for a cup of `D⁺` has as many far
letters as the word of the cup (`kit_strip_width`), and at a detached hole of the context of the sites the agreement
of the second cups of the node (`kitIslandCupTA`) holds on the slices of two turn tuples at the values of the group
words of the two oracles (`kit_islandCupTA_root`): the codes at the cups of the tree and the strips of its enlarged
tree (`kitIslandCupTA_of_codes`) are the codes at the slots of a cup and of a strip standing for it
(`privStripSite_ctxHole`, `kit_stripSlot_turnEq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

theorem stripTurnsL_nil_of_stripOffs {L' : ExactFieldPresentation} {R' : RecordDatum L'}
    (X' : CompressedExpansion R'.signature) (ws' : WordProgram)
    (letterCup' : ∀ a : Letter, OExpr R'.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)])
    (stripL : ℕ → Bool) (c : CExpr R'.signature) (h : stripOffs stripL c 0 = []) (o : ℕ) :
    stripTurnsL X' ws' letterCup' stripL c o = [] := by
  have := length_stripTurnsL X' ws' letterCup' stripL c o
  rw [h] at this
  exact List.eq_nil_of_length_eq_zero this

section Shapes

variable {L' : ExactFieldPresentation} {R' : RecordDatum L'} (X' : CompressedExpansion R'.signature) (ws' : WordProgram)
  (letterCup' : ∀ a : Letter, OExpr R'.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)])

/-- **The cups of the expansion of a detached node begin with those of its tree**, after an inclusion and an equality
tensor without cup and turn slot. -/
theorem cupTurnsL_detached_shape (incl one tm rest : CExpr R'.signature) (p p' : ℕ × Bool)
    (hci : ∀ o, cupTurnsL X' ws' letterCup' incl o = []) (hco : ∀ o, cupTurnsL X' ws' letterCup' one o = [])
    (hni : nTurns X' ws' letterCup' incl = 0) (hno : nTurns X' ws' letterCup' one = 0) :
    (∃ RP, cupTurnsL X' ws' letterCup' (.comp incl (.comp (.tensor (.identity p) (.tensor (.comp one tm)
        (.identity p'))) rest)) 0 = cupTurnsL X' ws' letterCup' tm 0 ++ RP) ∧
      nTurns X' ws' letterCup' tm ≤ nTurns X' ws' letterCup' (.comp incl (.comp (.tensor (.identity p)
        (.tensor (.comp one tm) (.identity p'))) rest)) := by
  refine ⟨⟨cupTurnsL X' ws' letterCup' rest (0 + nTurns X' ws' letterCup' incl +
      nTurns X' ws' letterCup' (.tensor (.identity p) (.tensor (.comp one tm) (.identity p')))), ?_⟩, ?_⟩
  · simp only [cupTurnsL, hci, hco, hni, hno, SymPlGH.Evaluation.Odd.Record.nTurns_identity, List.nil_append,
      Nat.add_zero, Nat.zero_add, List.append_nil]
  · simp only [SymPlGH.Evaluation.Odd.Record.nTurns_comp, SymPlGH.Evaluation.Odd.Record.nTurns_tensor, hni, hno,
      SymPlGH.Evaluation.Odd.Record.nTurns_identity]
    omega

/-- **The strips of an island core are those of its enlarged tree**, after its bank leg, its closure and its unit,
which have no strip. -/
theorem stripTurnsL_island_shape (stripL : ℕ → Bool) (p : ℕ × Bool) (rd : CExpr R'.signature) (l₁ l₂ : ℕ)
    (a₁ b₁ a₂ b₂ : ℕ × Bool) (body : CExpr R'.signature) (hrd : ∀ o, stripTurnsL X' ws' letterCup' stripL rd o = [])
    (h₁ : stripL l₁ = false) (h₂ : stripL l₂ = false) :
    stripTurnsL X' ws' letterCup' stripL (.tensor (.identity p) (.comp rd (.comp (.table l₁ a₁ b₁)
        (.comp (.table l₂ a₂ b₂) body)))) 0 =
      stripTurnsL X' ws' letterCup' stripL body (nTurns X' ws' letterCup' (.tensor (.identity p) (.comp rd
        (.comp (.table l₁ a₁ b₁) (.comp (.table l₂ a₂ b₂) body)))) - nTurns X' ws' letterCup' body) ∧
      nTurns X' ws' letterCup' body ≤ nTurns X' ws' letterCup' (.tensor (.identity p) (.comp rd
        (.comp (.table l₁ a₁ b₁) (.comp (.table l₂ a₂ b₂) body)))) := by
  refine ⟨?_, ?_⟩
  · simp only [stripTurnsL, hrd, h₁, h₂, Bool.false_eq_true, ↓reduceIte, List.nil_append,
      SymPlGH.Evaluation.Odd.Record.nTurns_comp, SymPlGH.Evaluation.Odd.Record.nTurns_tensor]
    congr 1
    omega
  · simp only [SymPlGH.Evaluation.Odd.Record.nTurns_comp, SymPlGH.Evaluation.Odd.Record.nTurns_tensor]
    omega

theorem cupTurnsL_getElem_shift (c : CExpr R'.signature) {n x m : ℕ}
    (h : (cupTurnsL X' ws' letterCup' c 0)[n]? = some (x, m)) (tb : ℕ) :
    (cupTurnsL X' ws' letterCup' c tb)[n]? = some (x + tb, m) := by
  have e := cupTurnsL_shift X' ws' letterCup' c 0 tb
  rw [Nat.zero_add] at e
  rw [e, List.getElem?_map, h]
  rfl

theorem stripTurnsL_getElem_shift (stripL : ℕ → Bool) (c : CExpr R'.signature) {n y nt : ℕ}
    (h : (stripTurnsL X' ws' letterCup' stripL c 0)[n]? = some (y, nt)) (tb : ℕ) :
    (stripTurnsL X' ws' letterCup' stripL c tb)[n]? = some (y + tb, nt) := by
  have e := stripTurnsL_shift X' ws' letterCup' stripL c 0 tb
  rw [Nat.zero_add] at e
  rw [e, List.getElem?_map, h]
  rfl

theorem cupOffs_getElem_unshift (c : CExpr R'.signature) {o n oc' : ℕ} (h : (cupOffs c o)[n]? = some oc') :
    ∃ oc, (cupOffs c 0)[n]? = some oc ∧ oc' = oc + o := by
  rw [cupOffs_shift, List.getElem?_map] at h
  obtain ⟨oc, hoc, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨oc, hoc, rfl⟩

theorem stripOffs_getElem_unshift (stripL : ℕ → Bool) (c : CExpr R'.signature) {o n os' : ℕ}
    (h : (stripOffs stripL c o)[n]? = some os') : ∃ os, (stripOffs stripL c 0)[n]? = some os ∧ os' = os + o := by
  rw [stripOffs_shift, List.getElem?_map] at h
  obtain ⟨os, hos, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨os, hos, rfl⟩

theorem leavesFrom_unshift (c : CExpr R'.signature) {o p : ℕ} {J : CExpr R'.signature}
    (h : (p + o, J) ∈ leavesFrom c o) : (p, J) ∈ leavesFrom c 0 := by
  rw [leavesFrom_offShift c o 0]
  exact List.mem_map.mpr ⟨_, h, by simp⟩

theorem leavesFrom_shift (c : CExpr R'.signature) {o p : ℕ} {J : CExpr R'.signature}
    (h : (p, J) ∈ leavesFrom c 0) : (p + o, J) ∈ leavesFrom c o := by
  rw [leavesFrom_offShift c 0 o]
  exact List.mem_map.mpr ⟨_, h, by simp⟩

end Shapes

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

set_option maxHeartbeats 4000000 in
/-- **A strip standing for a cup of `D⁺` has as many far letters as the word of the cup, and twice as many turn
slots**, at a closed record of the run, at the route kit. -/
theorem kit_strip_width {r : Record}
    (hY : ∀ e ∈ wordNodesFrom (𝐞𝐯) 0 0, ∀ l s t, e.2.2 = .table l s t →
      l ≠ (𝐂𝐚).transLabel → coreStripL (𝐤) l = true → ∃ hh o q,
        Record.privStripSite (𝐂𝐚) (𝐄) (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) r e.1 = some (hh, o, .cup q) ∧
        q.1 < (Record.plusDecoProgram (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r).length ∧
        portWordAt (eraseDecorated (Record.plusDecoProgram (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r)) q =
          stripWord (portWordAt (Record.evalProgram (𝐂𝐚) (𝐄) (𝐫𝐤) r) t))
    {e' : OExpr (𝐐).R.signature [] []} {ps' : List ℕ}
    (hE : CExpr.expandVars (𝐗) (𝐰𝐬𝐩) (𝐞𝐯) = some (⟨[], [], e'⟩, ps'))
    {hh oP : ℕ} {qc : ℕ × Bool} {off oQ l : ℕ} {s t : ℕ × Bool}
    (hoff : (off, oQ, CExpr.table l s t) ∈ wordNodesFrom (𝐞𝐯) 0 0) (hl : coreStripL (𝐤) l = true)
    (hsite : Record.privStripSite (𝐂𝐚) (𝐄) (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) r off = some (hh, oP, .cup qc)) :
    (portWordAt (𝐰𝐬) qc).length = ((portWordAt (𝐰𝐬𝐩) t).length - (portWordAt (𝐰𝐬𝐩) s).length) / 2 ∧
      nTurns (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) (.table l s t) =
        ((portWordAt (𝐰𝐬𝐩) t).length - (portWordAt (𝐰𝐬𝐩) s).length) / 2 +
          ((portWordAt (𝐰𝐬𝐩) t).length - (portWordAt (𝐰𝐬𝐩) s).length) / 2 := by
  have hleafQ := mem_leavesFrom_of_wordNodes _ hoff
  have hltr := coreStripL_ne_trLabel X l hl
  obtain ⟨hh', o', q', hsite', -, hYw⟩ := hY _ hoff l s t rfl hltr hl
  rw [hsite] at hsite'
  obtain ⟨-, -, rfl⟩ : hh = hh' ∧ oP = o' ∧ qc = q' := by
    simp only [Option.some.injEq, Prod.mk.injEq, CExpr.cup.injEq] at hsite'
    exact hsite'
  rw [eraseDecorated_recordPlusDeco (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r rfl] at hYw
  obtain ⟨en, hen⟩ := tableNode_entry hE (l, s, t) (tableNodes_of_leavesFrom _ _ _ _ _ _ hleafQ)
  have hs3 : (portWordAt (𝐰𝐬𝐩) s).length = 3 := by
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
  refine ⟨?_, (privStrip_nTurns (routeRail X) (𝐰𝐬𝐩) hl hen).2.1⟩
  rw [show portWordAt (𝐰𝐬) qc = portWordAt ((𝐂𝐚).plusProgram r.program) qc from rfl, hYw,
    length_stripWord_word, hs3]
  rfl

set_option maxHeartbeats 16000000 in
/-- **The agreement of the second cups of a detached hole at the oracle tuples** (Lemma 14.43's private ledger, (R2)
at the strips), at a closed record of the run, at the route kit: at a hole of a context of `D⁺` and the evaluation
expression whose holes are the blocks of special nodes, the expansion and the evaluation of a covered detached node,
whose letters carry their turn coordinates in `D⁺` and in the evaluation expression from the turn slots `tb` and `tb'`,
the agreement of the second cups of the node (`kitIslandCupTA`) holds on the slices at `tb` and `tb'` of a turn tuple of
`D⁺` at the values of the public group words and of a turn tuple of the evaluation expression at the values of the
private group words, every reference slot read: every slot of the cup `2n + 1` of the tree and the slot at its place
of the strip `n` of the enlarged tree are the slots of one cup and of a strip standing for it
(`privStripSite_ctxHole`), which carry one value (`kit_stripSlot_turnEq`). -/
theorem kit_islandCupTA_root (S : Section14Concrete X Cp) {x : Input D} {r : Record} {root : ℕ}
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
    {Kc : SiteCtx (𝐐).R.signature} (hStrip : Record.StripSiteCtx (𝐂𝐚) (𝐄) (𝐫𝐤) (𝐬𝐭) r Kc)
    {eP eQ : CExpr (𝐐).R.signature} {vbE vbE' : ℕ} {ρE : Equiv.Perm 𝐕} {oE oE' : ℕ}
    (hH : CtxHole (concTL X) (𝐐).X (𝐰𝐬) Kc 0 0 1 0 0 eP eQ vbE vbE' ρE oE oE') (tb tb' : ℕ)
    (hsubP : ∀ y k, (y, k) ∈ turnLetters (𝐐).X (𝐰𝐬) (𝐜𝐮) plusTabTurns eP tb oE →
      (y, k) ∈ turnLetters (𝐐).X (𝐰𝐬) (𝐜𝐮) plusTabTurns (𝐃𝐩) 0 0)
    (hsubQ : ∀ y k, (y, k) ∈ turnLetters (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) (𝐓𝐓) eQ tb' oE' →
      (y, k) ∈ turnLetters (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) (𝐓𝐓) (𝐞𝐯) 0 0)
    {i : ℕ} {t : RTree} {wd : ℕ} (hi : r.exprs.getD i (.cup 0) = .detached t wd)
    (hdP : (𝐂𝐚).nodePlus r.program ((𝐂𝐚).stdLegS r.program (Record.fwdOut (𝐂𝐚) (𝐫𝐤) r) (𝐬𝐭)) (𝐫𝐤)
      (r.exprLegs (𝐫𝐤)) (fun _ => none) i (.detached t wd) = some eP)
    (hdE : evalIsland (𝐂𝐚) (𝐄) (𝐫𝐤) ((𝐂𝐚).stdLegS r.program (Record.fwdOut (𝐂𝐚) (𝐫𝐤) r) (𝐬𝐭)) r i t wd = some eQ) :
    kitIslandCupTA X (routeRail X) (𝐜𝐮) (𝐜𝐮) (𝐫𝐤) r i t wd eQ ((tP.drop tb).take (nTurns (𝐐).X (𝐰𝐬) (𝐜𝐮) eP))
      ((tQ.drop tb').take (nTurns (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) eQ)) := by
  obtain ⟨hcl, -, -, -, hinv, hplus, -, -, -, -, -⟩ := S.pieces.outcome_spec h
  obtain ⟨hwt, hcovR, -, -⟩ := outcome_facts (𝐂𝐚) (𝐫𝐤) hinv hplus hcl
  have hsQ := plusRoot_outcome X Cp.tagPeriod hinv hplus hcl
  have hsP := evalRoot_outcome X Cp.tagPeriod hinv hplus hcl
  have hlt : i < r.exprs.length := by
    by_contra hc
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hi
    cases hi
  have hcovN : (𝐂𝐚).NodeCovered r.program (𝐫𝐤) (.detached t wd) := by
    refine hcovR _ ?_
    rw [← hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    exact List.getElem_mem hlt
  obtain ⟨-, -, -, -, H⟩ := privStripSite_ctxHole (𝐂𝐚) (𝐄) (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) r hsP hsQ hStrip hH
  set lg := (𝐂𝐚).stdLegS r.program (Record.fwdOut (𝐂𝐚) (𝐫𝐤) r) (𝐬𝐭) with hlg
  have hleg : ∀ i j o a, legPiece (lg i j o a) = true := fun i j o a =>
    legPiece_stdLegS (𝐂𝐚) r.program _ _ i j o a
  obtain ⟨-, -, -, hCl₀, hCu₀⟩ := kitStripL_labels X (routeBlocks X) (routeBanks X)
  refine kitIslandCupTA_of_codes X (routeRail X) (𝐜𝐮) (𝐜𝐮) (𝐫𝐤) r hinv.backward (fun _ => none) hi hcovN hdP eQ _ _
    (fun m hm => ?_)
  set s := (𝐂𝐚).side m with hs
  -- the tree in the expansion of the node
  have hdP' := hdP
  simp only [PlusCatalogue.nodePlus, hm, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    PlusCatalogue.occAt] at hdP'
  obtain ⟨incl, ⟨kincl, -, hincl⟩, one, ⟨kone, -, hone⟩, tm, htm, two, ⟨ktwo, -, htwo⟩, its, -, heP⟩ := hdP'
  have htmE : treeMapE (𝐂𝐚) r.program lg i s t 2 = tm.1 := by
    unfold treeMapE
    rw [htm]
    rfl
  have hcw : ∀ (j : ℕ) (k₀ : Fin (𝐐).R.signature.coupons) (u v : Word) (o : ℕ),
      cupTurnsL (𝐐).X (𝐰𝐬) (𝐜𝐮) ((𝐂𝐚).wrapOcc r.program (lg i j) k₀ u v) o = [] :=
    fun j k₀ u v o => cupTurnsL_nil_of_cupOffs _ _ _ _ (cupOffs_wrapOcc (𝐂𝐚) r.program _ (hleg i j) k₀ u v) o
  have hnw : ∀ (j : ℕ) (k₀ : Fin (𝐐).R.signature.coupons) (u v : Word),
      nTurns (𝐐).X (𝐰𝐬) (𝐜𝐮) ((𝐂𝐚).wrapOcc r.program (lg i j) k₀ u v) = 0 :=
    fun j k₀ u v => nTurns_wrapOcc_stdLegS (𝐂𝐚) r.program _ _ i j k₀ u v
  obtain ⟨⟨RP, hRP⟩, hnP⟩ : (∃ RP, cupTurnsL (𝐐).X (𝐰𝐬) (𝐜𝐮) eP 0 = cupTurnsL (𝐐).X (𝐰𝐬) (𝐜𝐮) tm.1 0 ++ RP) ∧
      nTurns (𝐐).X (𝐰𝐬) (𝐜𝐮) tm.1 ≤ nTurns (𝐐).X (𝐰𝐬) (𝐜𝐮) eP := by
    rw [← heP, ← hincl, ← hone, ← htwo]
    exact cupTurnsL_detached_shape (𝐐).X (𝐰𝐬) (𝐜𝐮) _ _ tm.1 _ _ _ (hcw 0 kincl _ _) (hcw 1 kone _ _) (hnw 0 kincl _ _)
      (hnw 1 kone _ _)
  -- the enlarged tree in the island core
  have hdet : evalDetached (𝐂𝐚) (𝐄) (𝐫𝐤) r.program t wd = some (s, m.1, (𝐂𝐚).detachedP r.program t) := by
    simp only [evalDetached, hm]
    rfl
  have hdE' := hdE
  unfold evalIsland at hdE'
  rw [hdet, Option.bind_some] at hdE'
  obtain ⟨cc, hcc, hcq⟩ := Option.map_eq_some_iff.mp hdE'
  unfold islandCore at hcc
  obtain ⟨body, hbody, hbq⟩ := Option.map_eq_some_iff.mp hcc
  have hbE : islandBodyE
      (islandPortsAt (𝐄.leafP r.program) ((𝐂𝐚).colourLetter s false) (𝐄.decZ s) (evalBase (𝐂𝐚) (𝐄) (𝐫𝐤) r i)
        ((𝐂𝐚).detachedP r.program t) ((𝐂𝐚).emptyAddr r.program, false) (𝐄.labCl s m.1) (𝐄.labCu s) (𝐄.labDp s)
        (𝐄.labSl s) (𝐄.labDl s) (𝐄.decs s))
      ((𝐂𝐚).plusProgram r.program).word (𝐄.decL s) (𝐄.decZ s) ((𝐂𝐚).detachedP r.program t) 0 = body := by
    unfold islandBodyE
    rw [hbody]
    rfl
  have hrd : ∀ (w₀ : Word) (o : ℕ), stripTurnsL (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) (kitStripL X (routeBlocks X) (routeBanks X))
      ((𝐂𝐚).readsAt r.program (lg i 0) 0 w₀) o = [] := fun w₀ o =>
    stripTurnsL_nil_of_stripOffs _ _ _ _ _ (stripOffs_readsAt (𝐂𝐚) r.program _ _ (hleg i 0) 0 w₀ 0) o
  have hClF := hCl₀ s m.1
  have hCuF := hCu₀ s
  obtain ⟨hstr, hnQ⟩ : stripTurnsL (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) (kitStripL X (routeBlocks X) (routeBanks X)) eQ 0 =
      stripTurnsL (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) (kitStripL X (routeBlocks X) (routeBanks X)) body
        (nTurns (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) eQ - nTurns (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) body) ∧
      nTurns (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) body ≤ nTurns (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) eQ := by
    rw [← hcq, ← hbq]
    exact stripTurnsL_island_shape (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) (kitStripL X (routeBlocks X) (routeBanks X)) _ _ _ _ _ _ _ _ body
      (hrd _) hClF hCuF
  rw [htmE, hbE]
  refine codesOK_slices (𝐐).X (𝐗) (𝐰𝐬) (𝐰𝐬𝐩) (𝐜𝐮) (𝐜𝐮) (kitStripL X (routeBlocks X) (routeBanks X)) tP tQ tb tb'
    _ _ _ tm.1 body hnP (Nat.sub_add_cancel hnQ).le (fun n x m' y nt hx hy k hk => ?_)
  -- the cup in the expansion of the node and its letters
  have hx0 : (cupTurnsL (𝐐).X (𝐰𝐬) (𝐜𝐮) eP 0)[2 * n + 1]? = some (x, m') := by
    rw [hRP, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).1]
    exact hx
  have hxb := cupTurnsL_getElem_shift (𝐐).X (𝐰𝐬) (𝐜𝐮) eP hx0 tb
  obtain ⟨oc', q, hoc', hlq', rfl, hcar⟩ :=
    cupTurnsL_carriers (𝐐).X (𝐰𝐬) (𝐜𝐮) plusTabTurns eP tb oE _ _ _ hxb
  obtain ⟨oc, hoc, rfl⟩ := cupOffs_getElem_unshift eP hoc'
  -- the strip in the island core and its letters
  have hy0 : (stripTurnsL (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) (kitStripL X (routeBlocks X) (routeBanks X)) eQ 0)[n]? = some (y, nt) :=
    hstr ▸ hy
  have hyb := stripTurnsL_getElem_shift (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) (kitStripL X (routeBlocks X) (routeBanks X)) eQ hy0 tb'
  obtain ⟨os', l, s₁, t₁, hos', hls', hsl, rfl, hcarQ⟩ :=
    stripTurnsL_carriers (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) (𝐓𝐓) (kitStripL X (routeBlocks X) (routeBanks X)) eQ tb' oE' n _ _ hyb
  obtain ⟨os, hos, rfl⟩ := stripOffs_getElem_unshift (kitStripL X (routeBlocks X) (routeBanks X)) eQ hos'
  have hls0 : (os, CExpr.table l s₁ t₁) ∈ leavesFrom eQ 0 := leavesFrom_unshift eQ hls'
  obtain ⟨kk, hkk⟩ := exists_wordNode_of_tableLeaf eQ 0 0 hls0
  -- the strip stands for the cup
  obtain ⟨off, hh, q', hoffG, hsite, hcupG, hlq⟩ := H hkk hsl hos hoc
  have hqq : q' = q := by
    have h1 : (oc + oE, CExpr.cup q') ∈ leavesFrom eP oE := leavesFrom_shift eP hlq
    have := leaf_unique h1 hlq'
    cases this
    rfl
  subst hqq
  obtain ⟨hfl, hX⟩ := detached_cup_flat (𝐂𝐚) (routeBlocks X).wl r.program rfl (fun _ => rfl) _ hleg (𝐫𝐤)
    (r.exprLegs (𝐫𝐤)) (fun _ => none) i t wd hdP hlq
  have hlc : coreStripL (𝐤) l = true := by
    simp only [kitStripL, Bool.and_eq_true] at hsl
    exact hsl.2
  obtain ⟨hwid, hnT⟩ := kit_strip_width X hY hE hoffG hlc hsite
  have htab : (𝐓𝐓) l s₁ t₁ = privStripTurns (𝐰𝐬𝐩) s₁ t₁ := by
    unfold privTabTurns
    rw [if_neg (coreStripL_ne_trLabel X l hlc), if_pos hlc]
  have hp : (cupIdx (portWordAt (𝐰𝐬) q').length k, k) ∈ (𝐓𝐓) l s₁ t₁ := by
    rw [htab]
    unfold privStripTurns
    simp only [List.mem_append, List.mem_map, List.mem_range]
    rw [← hwid]
    unfold cupIdx
    by_cases hkm : k < (portWordAt (𝐰𝐬) q').length
    · rw [if_pos hkm]
      exact Or.inl ⟨k, hkm, rfl⟩
    · rw [if_neg hkm]
      refine Or.inr (Or.inr (Or.inl ⟨2 * (portWordAt (𝐰𝐬) q').length - 1 - k, by omega, ?_⟩))
      simp only [Prod.mk.injEq, true_and]
      omega
  have hM := hsubP _ _ (hcar k hk)
  have hM' := hsubQ _ _ (hcarQ _ hp)
  rw [Nat.add_comm oc oE] at hM
  rw [Nat.add_comm os oE'] at hM'
  refine ⟨?_, by rw [hnT, ← hwid]; omega⟩
  rw [show tb + x + k = x + tb + k by omega, show tb' + y + k = y + tb' + k by omega]
  exact kit_stripSlot_turnEq X S h hY hE liftsP lifts' dflt yP w hyl a₀ psC hps hlen hyC htP hwcP hlitP hrefP
    hkindP hsvP hVP ht hwc hlit href hsvD hVD hcupG hfl hX hoffG hlc hsite hk hM hM'

end Kit

end SymPlGH.Paper.Section14Record
