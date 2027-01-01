module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxSlotFollowsLeafKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxSlotFollowsKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingOccsKit

/-!
# A reference slot of a leaf of an island core at the route kit, with its private variable (Section 14.10,
Lemma 14.47; Lemma 14.23, Lemma 14.43)

At a closed record at the end of the run every reader variable of the evaluation expression is the private copy of a
reader variable of `D⁺` or an added variable (`privVarOf_or_added_outcome`): the sites of the comparison send
occurrences to occurrences and keep each public variable at one private variable at most. So a reference slot carried
by a letter of the target of a leaf of an island core has, beside the bijection following its value
(`slotFollows_decoderLeaf`), its label at the private copy of a reader variable of `D⁺` or at an added variable
(`slotFollows_decoderLeaf_priv`).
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

/-- **A reader variable of the evaluation expression is the private copy of a reader variable of `D⁺` or an added
variable**, at a closed record at the end of the run. -/
theorem privVarOf_or_added_outcome {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D}
    {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) {x₀ : ℕ × ℕ} {v : ℕ}
    (hv : (x₀, v) ∈ varLetters (𝐞𝐯) 0 0) :
    (∃ (u : ℕ) (x₁ : ℕ × ℕ), (x₁, u) ∈ varLetters (𝐃𝐩) 0 0 ∧ v = Record.privVarOf (𝐬𝐫𝐜𝐬) u) ∨
      (𝐬𝐫𝐜𝐬)[v]? = some none := by
  obtain ⟨hcl, -, -, -, hinv, hplus, -, -, -, hs0, ht0⟩ := H.concrete.pieces.outcome_spec h
  obtain ⟨hwt, hcov, hroot, -⟩ := outcome_facts (𝐂𝐚) (𝐫𝐤) hinv hplus hcl
  obtain ⟨eP, psP, hEP⟩ := Record.plusWith_closes (𝐂𝐚) (𝐬𝐭) (𝐫𝐤) r
    (plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X) r.program)
    (plusCatalogue_oldWords X (routeBlocks X) (routeBanks X) r.program) hwt hcov hroot ⟨hs0, ht0⟩
  rcases kit_privVarOf_or_added X ((𝐐).code (1 : (plusTDatum X 𝐑 𝐱).Perms)) (𝐫𝐤)
      (recordKit_detached_src_false X Cp.tagPeriod) r (fun l : ℕ => l = plusTrLabel X 𝐑) hcov
      (plusRoot_outcome X Cp.tagPeriod hinv hplus hcl) (evalRoot_outcome X Cp.tagPeriod hinv hplus hcl)
      (Option.isSome_iff_exists.mpr ⟨_, hEP⟩) hv with ⟨u, b, hb, hu⟩ | hadd
  · obtain ⟨x₁, hx₁⟩ := exists_varLetters_of_kind (𝐃𝐩) 0 0 u hb
    rw [Nat.zero_add] at hx₁
    exact Or.inl ⟨u, x₁, hx₁, hu⟩
  · exact Or.inr hadd

open Classical in
/-- **A reference slot carried by a letter of the target of a leaf of an island core is reached from a typed letter of
its start variable along a bijection following its value, to a typed letter of the sort of its letter, and its label
is at the private copy of a reader variable of `D⁺` or at an added variable** (Lemma 14.47; Lemma 14.37), at a closed record at the end of the run, at the route kit, the data read at the lifts of the
turn coordinates (`slotFollows_decoderLeaf`, `privVarOf_or_added_outcome`). -/
theorem slotFollows_decoderLeaf_priv {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D}
    {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) (yP : List (Fin 𝐝))
    {e' : OExpr (𝐐).R.signature [] []} {ps' : List ℕ}
    (hE : CExpr.expandVars (𝐗) (𝐰𝐬𝐩) (𝐞𝐯) = some (⟨[], [], e'⟩, ps')) (NT : NodeTables (plusRD X 𝐑 𝐱).signature)
    {m : ℕ} {dl : ℕ × DecoLetter} (hdm : (𝐝𝐚𝐭𝐚)[m]? = some (.inl dl)) {o l : ℕ} {s t : ℕ × Bool}
    (hleaf : (o, CExpr.table l s t) ∈ leavesFrom (𝐞𝐯) 0) (hl : coreLeafL (𝐤) l = true) {k : ℕ}
    (hmk : ((o, (portWordAt (𝐰𝐬𝐩) s).length + k), m) ∈ turnLetters (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) (𝐓𝐓) (𝐞𝐯) 0 0) :
    (dl.2.2.1.2 = 0 ∧ ∃ (x₀ : ℕ × ℕ) (a a' : Fin (plusTDatum X 𝐑 𝐱).letters) (φ : Equiv.Perm ℕ),
      (x₀, dl.2.2.1.1) ∈ varLetters (𝐞𝐯) 0 0 ∧
      LeafEntry (concTL X) (inPC (concTL X) (𝐗) (𝐰𝐬𝐩)) (outPC (concTL X) (𝐗) (𝐰𝐬𝐩)) (𝐗) (𝐰𝐬𝐩) 1 (𝐞𝐯) 0 x₀ a ∧
      Follows φ (turnValue (Equiv.Perm 𝐕) (plusTau X 𝐑 𝐱) (leafBase (𝐕𝐪).length) (𝐏𝐪) (𝐝𝐚𝐭𝐚) (𝐥𝐞𝐚𝐟𝐐) m) a a' ∧
      (plusTDatum X 𝐑 𝐱).letterSort a' = (plusTDatum X 𝐑 𝐱).letterSort ((plusTD X 𝐑 𝐱).lo dl.2.1)) ∧
    ((∃ (u : ℕ) (x₁ : ℕ × ℕ), (x₁, u) ∈ varLetters (𝐃𝐩) 0 0 ∧ dl.2.2.1.1 = Record.privVarOf (𝐬𝐫𝐜𝐬) u) ∨
      (𝐬𝐫𝐜𝐬)[dl.2.2.1.1]? = some none) := by
  have hf := slotFollows_decoderLeaf X H h yP hE NT hdm hleaf hl hmk
  obtain ⟨-, x₀, -, -, -, hv, -⟩ := id hf
  exact ⟨hf, privVarOf_or_added_outcome X H h hv⟩

end Kit

end SymPlGH.Paper.Section14Record
