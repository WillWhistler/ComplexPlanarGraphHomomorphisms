module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxSlotFollowsLeafKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxSlotFollowsStripCoord
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxSlotFollowsStripRecord
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxRootHoleStrip
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkRootKeepsKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingNodeRefsKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingNodeRefsPorts

/-!
# A reference slot of a strip at the route kit (Section 14.10, Lemma 14.47;
Lemma 14.37)

A slot of the value of a strip reads the far letter of its place or its dual (`strip_slot_sort`). At a closed record at
the end of the run, at the route kit, along a matched context of `D⁺` and the evaluation expression and a relation of
the starts of its holes, a reference slot of the private data carried by a far letter of a strip in a hole is labelled
`(varOf v, 0)` by the private copy of the variable `v` of the letter of the cup of `D⁺` the strip stands for, and a
bijection following its value carries a typed letter of a letter of `varOf v` to a typed letter of the sort of the
letter of the slot (`slotFollows_strip`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Generic

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters)

/-- **A slot of the value of a strip reads a letter of the sort of the far letter of its place**: the node of the strip
read forwards from the lift `L` at the slot `j`, or backwards from the lift after the node at the slot `2 n - 1 - j`,
reads the typed letter `j` of the node or its dual. -/
theorem strip_slot_sort (hσ : ∀ x, T.σ (lo (dualLetter x)) * T.σ (lo x) = 1)
    (hdualL : ∀ (l : H) (x : Letter), T.lo (T.σ (lo x) * l) (lo (dualLetter x)) = RT.dual (T.lo l (lo x)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b) (A : Word) (L₀ : H) {j i : ℕ} (hj : j < A.length)
    (hi : i = j ∨ i = 2 * A.length - 1 - j) {b c : Fin RT.letters} (hb : (T.word (A.map lo) L₀)[j]? = some b)
    (hfwd : i < A.length → (T.word (A.map lo) L₀)[i]? = some c)
    (hbwd : A.length ≤ i →
      (T.word ((WordNode.dualWord A).map lo) (wordPerm T.σ (A.map lo) * L₀))[i - A.length]? = some c) :
    RT.letterSort c = RT.letterSort b := by
  rcases hi with rfl | rfl
  · rw [hfwd hj] at hb
    cases hb
    rfl
  · have h2 := hbwd (by omega)
    rw [LiftedLetters.word_dualWord T lo hσ hdualL A L₀] at h2
    have hlen : (T.word (A.map lo) L₀).length = A.length := by rw [LiftedLetters.length_word, List.length_map]
    have hb' : (T.word (A.map lo) L₀)[j]'(by omega) = b := (List.getElem?_eq_some_iff.mp hb).2
    obtain ⟨hlt, hc⟩ := List.getElem?_eq_some_iff.mp h2
    simp only [RecordDatum.revDual, List.getElem_reverse, List.getElem_map, List.length_map] at hc
    have e : (T.word (A.map lo) L₀).length - 1 - (2 * A.length - 1 - j - A.length) = j := by omega
    simp only [e, hb'] at hc
    rw [← hc]
    exact hds b

end Generic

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

set_option maxHeartbeats 8000000 in
open Classical in
/-- **A reference slot carried by a far letter of a strip in a hole is reached from a typed letter of its start variable
along a bijection following its value, to a typed letter of the sort of its letter, and its variable is the private
copy of a variable of `D⁺`** (Lemma 14.47; Lemma 14.37), at a closed record at the end
of the run, at the route kit, the data read at the lifts of the turn coordinates, along a matched context of `D⁺` and the
evaluation expression whose holes are its sites and a relation of the starts of the holes along which the chains of
`D⁺` from the readers of the variables inside the holes splice, reading the private copies of the variables: the
label of the slot is the label `(varOf v, 0)` of the letter of the cup of `D⁺` the strip stands for, and the chain of
`kit_stripCoordF_ends` follows its value from a letter reading `varOf v` to a typed letter of the sort of the far letter,
which the slot reads forwards or backwards (`strip_slot_sort`). -/
theorem slotFollows_strip {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D}
    {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (couponOutL : Equiv.Perm 𝐕 → Fin (𝐐).R.signature.coupons → (plusTDatum X 𝐑 𝐱).Perms → TSel (𝐐).R.readerCount →
      TSel (𝐐).R.readerCount) (carries : Fin (𝐐).R.signature.coupons → Bool)
    (dflt : Fin 𝐝) (yP w : List (Fin 𝐝)) (hyl : yP.length = nVars (𝐃𝐩)) (hForced : ForcedOK (𝐬𝐫𝐜𝐬𝐅) yP)
    {e' : OExpr (𝐐).R.signature [] []} {ps' : List ℕ}
    (hE : CExpr.expandVars (𝐗) (𝐰𝐬𝐩) (𝐞𝐯) = some (⟨[], [], e'⟩, ps'))
    {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → Equiv.Perm 𝐕 → List (Fin 𝐝) → TSel (𝐐).R.readerCount →
      TSel (𝐐).R.readerCount} {tt tt' : List (Fin 𝐝)} {σ : TSel (𝐐).R.readerCount}
    (Kc : SiteCtx (𝐐).R.signature) (hKL : Kc.fillL = 𝐃𝐩) (hKR : Kc.fillR = 𝐞𝐯) (hHO : Kc.HolesOK (𝐒𝐒))
    (hStrip : Record.StripSiteCtx (𝐂𝐚) (𝐄) (𝐫𝐤) (𝐬𝐭) r Kc)
    (hM : CtxMatch (concTL X) (concReaders X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) couponOutL carries (𝐐).X (𝐗) (𝐰𝐬) (𝐰𝐬𝐩) (𝐜𝐮) (𝐜𝐮)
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
    {m : ℕ} {dl : ℕ × DecoLetter} (hdm : (𝐝𝐚𝐭𝐚)[m]? = some (.inl dl))
    {eH eH' : CExpr (𝐐).R.signature} {vbE vbE' : ℕ} {ρE : Equiv.Perm 𝐕} {oE oE' p l : ℕ} {s t : ℕ × Bool}
    (hH : CtxHole (concTL X) (𝐐).X (𝐰𝐬) Kc 0 0 1 0 0 eH eH' vbE vbE' ρE oE oE')
    (hJe : (p, .table l s t) ∈ leavesFrom eH' oE') (hs : coreStripL (𝐤) l = true) (hl : l ≠ plusTrLabel X 𝐑)
    {j : ℕ} (hj : j < ((portWordAt (𝐰𝐬𝐩) t).length - (portWordAt (𝐰𝐬𝐩) s).length) / 2)
    (hjm : ((p, (portWordAt (𝐰𝐬𝐩) s).length + j), m) ∈ turnLetters (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) (𝐓𝐓) Kc.fillR 0 0) :
    (dl.2.2.1.2 = 0 ∧ ∃ (x₀ : ℕ × ℕ) (a a' : Fin (plusTDatum X 𝐑 𝐱).letters) (φ : Equiv.Perm ℕ),
      (x₀, dl.2.2.1.1) ∈ varLetters (𝐞𝐯) 0 0 ∧
      LeafEntry (concTL X) (inPC (concTL X) (𝐗) (𝐰𝐬𝐩)) (outPC (concTL X) (𝐗) (𝐰𝐬𝐩)) (𝐗) (𝐰𝐬𝐩) 1 (𝐞𝐯) 0 x₀ a ∧
      Follows φ (turnValue (Equiv.Perm 𝐕) (plusTau X 𝐑 𝐱) (leafBase (𝐕𝐪).length) (𝐏𝐪) (𝐝𝐚𝐭𝐚) (𝐥𝐞𝐚𝐟𝐐) m) a a' ∧
      (plusTDatum X 𝐑 𝐱).letterSort a' = (plusTDatum X 𝐑 𝐱).letterSort ((plusTD X 𝐑 𝐱).lo dl.2.1)) ∧
    ∃ (u : ℕ) (x₁ : ℕ × ℕ), (x₁, u) ∈ varLetters (𝐃𝐩) 0 0 ∧ dl.2.2.1.1 = Record.privVarOf (𝐬𝐫𝐜𝐬) u := by
  obtain ⟨hcl, -, -, -, hinv, hplus, -, -, -, -, -⟩ := H.concrete.pieces.outcome_spec h
  obtain ⟨hwt, hcov, hroot, -⟩ := outcome_facts (𝐂𝐚) (𝐫𝐤) hinv hplus hcl
  have hsQ := plusRoot_outcome X Cp.tagPeriod hinv hplus hcl
  have hsP := evalRoot_outcome X Cp.tagPeriod hinv hplus hcl
  have hSiteT : ∀ (e e' : CExpr (𝐐).R.signature) (l : ℕ) (s t : ℕ × Bool), (𝐒𝐒) e e' → e' = .table l s t →
      l = plusTrLabel X 𝐑 := fun e e' l s t hS he =>
    specSite_not_table (𝐂𝐚) (𝐄) (𝐫𝐤) r _ (fun l : ℕ => l = plusTrLabel X 𝐑) e e' l s t hS he
  obtain ⟨more, hmore⟩ := evalProgram_eq_append (𝐂𝐚) (𝐄) (𝐫𝐤) r
  have hEpS := (kit_plus_root X (𝐫𝐤) r (𝐬𝐭) hwt hcov hroot).2
  obtain ⟨⟨Ep, psp⟩, hEp⟩ := Option.isSome_iff_exists.mp hEpS
  have hER : CExpr.expandVars (𝐗) (𝐰𝐬𝐩) Kc.fillR = some (⟨[], [], e'⟩, ps') := by rw [hKR]; exact hE
  have hσ : ∀ s c, (concTL X).σ ((𝐐).X.letterOf ((𝐂𝐚).colourLetter s c)) = 1 := fun s c => by
    rw [kitCatalogue_colourLetter X (routeBlocks X) (routeBanks X) s c]
    exact kit_sigma_colour X 𝐑 𝐱 s c
  have hsL : (l != (𝐂𝐚).transLabel && coreStripL (𝐤) l) = true := by
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
    exact ⟨hl, hs⟩
  obtain ⟨os, kw, n, rfl, hkw, hn⟩ := leaf_stripPlace (fun l => l != (𝐂𝐚).transLabel && coreStripL (𝐤) l) eH' hJe hsL
  haveI : @RecordDatum.PrincipalReaders (𝐐).L (plusTDatum X 𝐑 𝐱) := concPrincipal X
  obtain ⟨l1, l2, l3, l4, l5⟩ := kitStripL_labels X (routeBlocks X) (routeBanks X)
  obtain ⟨a1, a2, a3, a4⟩ := plusAct_laws X
  obtain ⟨hpass, hspec⟩ := route_stripPassSpec X H.concrete h
  have hseg := route_hseg X H _ h rfl couponOutL carries dflt yP w hyl hForced (Option.isSome_iff_exists.mpr ⟨_, hE⟩)
    Kc hKL hKR hHO hStrip hM
  have hEpK : CExpr.expandVars (𝐐).X (𝐰𝐬) Kc.fillL = some (Ep, psp) := by rw [hKL]; exact hEp
  obtain ⟨-, -, hcrossP, hfree⟩ := privCtx_premises X (routeBlocks X) (routeBanks X) (𝐰𝐬𝐩) Kc (𝐰𝐬) more hmore
    hEpK (holesNotAtoms_specSite (𝐂𝐚) (𝐄) (𝐫𝐤) r _ hHO)
  have hoff : ∀ (x₀ : ℕ × ℕ) (v : ℕ), (x₀, v) ∈ varLetters Kc.fillL 0 0 → Kc.OffAt 0 x₀.1 →
      Record.privVarOf (𝐬𝐫𝐜𝐬) v = Kc.varMap 0 0 0 x₀.1 v := fun x₀ v hv hx => by
    have H := privVarOf_root_outcome X Cp.tagPeriod hinv hplus hcl hSiteT Kc hHO hKL hKR x₀ v hx hv
    rw [hKL, hKR] at H
    exact H.2.2
  have hlet : ∀ (x₀ u : ℕ × ℕ) (v : ℕ) (a a' : Fin (plusTDatum X 𝐑 𝐱).letters), (x₀, v) ∈ varLetters Kc.fillL 0 0 →
      (u, Record.privVarOf (𝐬𝐫𝐜𝐬) v) ∈ varLetters Kc.fillR 0 0 →
      LeafEntry (concTL X) (inPC (concTL X) (𝐐).X (𝐰𝐬)) (outPC (concTL X) (𝐐).X (𝐰𝐬)) (𝐐).X (𝐰𝐬) 1 Kc.fillL 0 x₀ a →
      LeafEntry (concTL X) (inPC (concTL X) (𝐗) (𝐰𝐬𝐩)) (outPC (concTL X) (𝐗) (𝐰𝐬𝐩)) (𝐗) (𝐰𝐬𝐩) 1 Kc.fillR 0 u a' →
      a' = a := by
    intro x₀ u v a a' hv hu ha ha'
    rw [hKL] at hv ha
    rw [hKR] at hu ha'
    exact kit_leafEntry_privVarOf X (concTL X) ((𝐐).code (1 : (plusTDatum X 𝐑 𝐱).Perms)) hσ (𝐫𝐤)
      (recordKit_detached_src_false X Cp.tagPeriod) r hinv.backward more hmore (fun l : ℕ => l = plusTrLabel X 𝐑)
      hwt hcov hsQ hsP hEpS (privLetterOf_eq X (routeBlocks X) (routeBanks X)) hv hu ha ha'
  have hstart := stripStarts (privLetterOf_eq X (routeBlocks X) (routeBanks X)) hM hcrossP hfree hseg StartCorr hsegS
    (Record.privVarOf (𝐬𝐫𝐜𝐬)) hoff hhole hlet
  have hY := route_privStripWords X H h
  have hflat : (𝐂𝐚).flat r.program = flatD (routeBlocks X).wl r.program := rfl
  have hTIe := privTurnsIn_carriers (routeRail X) (𝐰𝐬𝐩) (𝐞𝐯) (𝐞𝐯) 0 0 hE (fun e he => he)
  -- the tables of the island core are untwisted
  obtain ⟨iE, iE', hE₁, hE₁'⟩ := posAtL_ctxHole (privLetterOf_eq X (routeBlocks X) (routeBanks X)) hH hM
    (PosAtL.refl (outP := outPC (concTL X) (𝐐).X (𝐰𝐬)) (ρ := 1) (c := Kc.fillL))
    (PosAtL.refl (outP := outPC (concTL X) (𝐗) (𝐰𝐬𝐩)) (ρ := 1) (c := Kc.fillR))
  have htwU : ∀ (o l : ℕ) (s₁ u : ℕ × Bool), (o, CExpr.table l s₁ u) ∈ leavesFrom eH' 0 →
      wordPerm (concTL X).σ ((portWordAt (𝐰𝐬𝐩) u).map (𝐗).letterOf) =
        wordPerm (concTL X).σ ((portWordAt (𝐰𝐬𝐩) s₁).map (𝐗).letterOf) := by
    intro o l' s₁ u hou
    have hlR : (oE' + o, CExpr.table l' s₁ u) ∈ leavesFrom Kc.fillR 0 := by
      refine leavesFrom_posAt hE₁'.posAt _ ?_
      erw [leavesFrom_offShift eH' 0 oE']
      exact List.mem_map.mpr ⟨(o, CExpr.table l' s₁ u), hou, by simp only [Nat.sub_zero, Nat.add_comm]; rfl⟩
    obtain ⟨⟨E₀, ps₀⟩, hE₀⟩ := Option.isSome_iff_exists.mp
      (expands_of_mem_leavesFrom (𝐗) (𝐰𝐬𝐩) Kc.fillR 0 (Option.isSome_iff_exists.mpr ⟨_, hER⟩) _ hlR)
    have hE₀' := hE₀
    simp only [CExpr.expandVars, Option.map_eq_some_iff] at hE₀'
    obtain ⟨e₁, he₁, -⟩ := hE₀'
    exact (wordPerm_eq_of_untwisted e₁ (plusIslandI_untwistedAll X (routeBlocks X) (routeBanks X) l' _ _ e₁ he₁)).symm
  obtain ⟨u', s', a, a', hu'v, hLE, hF, ⟨a'', ha'', hsa''⟩, off, hh, o₁, q, x₁, hoff, hsite, hX, hv, hsvm⟩ :=
    kit_stripCoordF_ends X (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (𝐗) (privLetterOf_eq X (routeBlocks X) (routeBanks X))
    ((𝐐).code (1 : (plusTDatum X 𝐑 𝐱).Perms)) (Expr.decodePerm_code _ _) a1 a2 a3 a4 hσ (concHτ X) (𝐫𝐤)
    (recordKit_detached_src_false X Cp.tagPeriod) r hinv.backward more hmore hcov hsP hsQ hKL hStrip hM hH
    (fun hc hc' => by
      obtain ⟨h1, h2, h3, h4⟩ := kit_holeSlices X Cp.tagPeriod hinv hplus hcl hSiteT Kc hHO hKL hKR hH hc hc' dflt yP w
        (by rw [hKL]; exact hyl)
      rw [hKL, hKR] at h2 h3 h4
      exact ⟨h1, h2, h3, h4 hForced⟩)
    (coreStripL (𝐤)) l1 l2 l3 l4 l5 hkw hsL hn hj (routeBlocks X).wl rfl (fun _ => rfl)
    (plusCatalogue_transColour X (routeBlocks X) (routeBanks X)) (letTyped_of_expandVars _ _ _ hEp) hpass
    (plusLifts_mate X 𝐑 𝐱) (plusLifts_dual X 𝐑 𝐱) (plusTDatum_sort_dual X 𝐑 𝐱) hspec
    (Record.startValOf (𝐂𝐚) (𝐫𝐤) (concTL X) (concHτ X) (𝐜𝐨𝐝𝐞) r yP) (route_stripNames X H.concrete h yP) hjm
    (Record.privVarOf (𝐬𝐫𝐜𝐬)) (sv := svOf (𝐝𝐚𝐭𝐚))
    (V := turnValue (Equiv.Perm 𝐕) (plusTau X 𝐑 𝐱) (leafBase (𝐕𝐪).length) (𝐏𝐪) (𝐝𝐚𝐭𝐚) (𝐥𝐞𝐚𝐟𝐐))
    (fun off' hoff' => kit_hsv_strip X H.concrete h hY hE (𝐥𝐢𝐟𝐭𝐬𝐪) yP hTIe (mem_leavesFrom_of_wordNodes _ hoff') hs hj
        (by rw [← hKR]; exact hjm) off' hoff')
    hstart (plusRD_readerCount_pos X 𝐑 𝐱) (by rw [hKR]; exact letTyped_of_expandVars _ _ _ hE) htwU
  -- the datum of the slot
  have hleaf := mem_leavesFrom_of_wordNodes _ hoff
  have hltr := coreStripL_ne_trLabel X l hs
  obtain ⟨hh', o', q', hsite', hq', hYw⟩ := hY _ hoff l s t rfl hltr hs
  rw [hsite] at hsite'
  have hqq : q = q' := by
    simp only [Option.some.injEq, Prod.mk.injEq, CExpr.cup.injEq] at hsite'
    exact hsite'.2.2
  subst hqq
  have hfR := privTurns_fit_kit X (routeBlocks X) (routeBanks X) (concTL X) (concTl X) (concReaders X)
    (fun y => plusWord_hmate X 𝐑 𝐱 y) (fun y l => plusWord_hdual X 𝐑 𝐱 y l) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭)
    (Record.privVarOf (𝐬𝐫𝐜𝐬)) r hwt hcov hflat hY (Option.isSome_iff_exists.mpr ⟨_, hE⟩) (𝐏𝐪).length (𝐥𝐢𝐟𝐭𝐬𝐪)
  have htab : (𝐓𝐓) l s t = privStripTurns (𝐰𝐬𝐩) s t := by
    unfold privTabTurns
    rw [if_neg hltr, if_pos hs]
  have hu : CarrierAt (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) (𝐞𝐯) (oE' + os, (portWordAt (𝐰𝐬𝐩) s).length + j) := by
    intro q₀ hq₀
    cases leaf_unique hq₀ hleaf
  have hs3 : (portWordAt (𝐰𝐬𝐩) s).length = 3 := by
    obtain ⟨en, hen⟩ := tableNode_entry hE (l, s, t) (tableNodes_of_leavesFrom _ _ _ _ _ _ hleaf)
    obtain ⟨sd, hk⟩ : ∃ sd, (𝐤) l = some (.sl sd) := by
      unfold coreStripL at hs
      split at hs
      · exact ⟨_, by assumption⟩
      · cases hs
    obtain ⟨hsu, -⟩ := plusIslandTableI_stripShape X (routeBlocks X) (routeBanks X) hk
      (show plusIslandTableI X (routeBlocks X) (routeBanks X) l (portWordAt (𝐰𝐬𝐩) s) (portWordAt (𝐰𝐬𝐩) t) = some en
        from hen)
    rw [hsu]
    rfl
  have hjm' : ((oE' + os, (portWordAt (𝐰𝐬𝐩) s).length + j), m) ∈ turnLetters (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) (𝐓𝐓) (𝐞𝐯) 0 0 := by
    rw [← hKR]; exact hjm
  obtain ⟨i, t₀, hi, hdata, hlab, hword, hK, hfwd, hbwd, hval⟩ := privHsv_strip_datum (𝐂𝐚) (𝐄) (routeBlocks X).wl
    (𝐫𝐤) (𝐬𝐭) (𝐗) (coreStripL (𝐤)) (coreLeafL (𝐤)) (concTL X) (concHτ X) (𝐜𝐨𝐝𝐞) (Record.privVarOf (𝐬𝐫𝐜𝐬)) (concTl X)
    (concReaders X) (fun y => plusWord_hmate X 𝐑 𝐱 y) (fun y l => plusWord_hdual X 𝐑 𝐱 y l) (𝐜𝐮) (𝐓𝐓) _
    (routeRail X) _ (𝐥𝐢𝐟𝐭𝐬𝐪) r yP (plusTD X 𝐑 𝐱).lo (fun y l => plusWord_hlo X 𝐑 𝐱 y l) hfR hTIe hoff hltr hs htab
    (kit_privSiteMap_island X H.concrete h hoff hltr) hsite hq' hYw hs3 hj hjm' hu
  have hdd := hdata.symm.trans hdm
  simp only [Option.some.injEq, Sum.inl.injEq] at hdd
  subst hdd
  have hsvt : svOf (𝐝𝐚𝐭𝐚) m = t₀.2.1.1 := by
    unfold svOf
    erw [hdm]
  -- the label: the private copy of the variable of the letter of the cup, and zero
  have hpl : Record.privStripLab (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) (Record.privVarOf (𝐬𝐫𝐜𝐬)) r
      off j = (Record.privVarOf (𝐬𝐫𝐜𝐬) (Record.pubCupLetter (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r q j).2.1.1,
        (Record.pubCupLetter (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r q j).2.1.2) := by
    unfold Record.privStripLab
    rw [hsite]
  rw [hpl] at hlab
  have hWl : ((Record.plusDecoProgram (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r).word q.1).length =
      ((portWordAt (𝐰𝐬𝐩) t).length - (portWordAt (𝐰𝐬𝐩) s).length) / 2 := by
    have h1 : ((𝐏𝐪).word (Record.privCopyBase (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤))
        (coreLeafL (𝐤)) (Record.privVarOf (𝐬𝐫𝐜𝐬)) r off)).length =
        ((Record.plusDecoProgram (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r).word q.1).length := by
      rw [hword]
      unfold stripRefWord
      split <;> simp
    exact h1.symm.trans hK
  have hz : (Record.pubCupLetter (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r q j).2.1.2 = 0 := by
    have hidx : (if q.2 then ((Record.plusDecoProgram (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r).word q.1).length - 1 - j
        else j) < ((Record.plusDecoProgram (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r).word q.1).length := by
      split <;> omega
    have hmem : Record.pubCupLetter (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r q j ∈
        (Record.plusP0R (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r).word q.1 := by
      obtain ⟨rest, hrest⟩ := plusP0R_eq_append (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r
      unfold Record.pubCupLetter
      rw [hrest, DecoProgram.word_append _ _ hq', List.getD_eq_getElem _ _ hidx]
      exact List.getElem_mem hidx
    obtain ⟨X₀, -, -, hlb⟩ := label_word_plusP0R_flatNode (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r (fun _ => rfl) hX hmem
    rw [hlb]
  -- the letters of the strip node and its lifts
  set v := portWordAt (𝐰𝐬𝐩) t with hv'
  have hvl : v.length = (portWordAt (𝐰𝐬𝐩) t).length := by rw [hv']
  set A := stripWord v with hA
  have hAl : A.length = ((portWordAt (𝐰𝐬𝐩) t).length - (portWordAt (𝐰𝐬𝐩) s).length) / 2 := by
    rw [hA, length_stripWord_word, hs3]
  have hAt : (decoWordAt (𝐏𝐪) (Record.privCopyBase (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤))
      (coreLeafL (𝐤)) (Record.privVarOf (𝐬𝐫𝐜𝐬)) r off) true).map Prod.fst = A := by
    have hYw' : portWordAt (eraseDecorated (Record.plusDecoProgram (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r)) q = A := hYw
    rw [← hYw']
    simp only [decoWordAt, ↓reduceIte]
    erw [hword]
    obtain ⟨q1, q2⟩ := q
    cases q2 <;> simp [stripRefWord, portWordAt, ← word_eraseDecorated, WordNode.dualWord, DecoLetter.dual,
      DecoLetter.decorate, relabelLetterD, List.map_reverse, Function.comp_def]
  have hAf : (decoWordAt (𝐏𝐪) (Record.privCopyBase (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤))
      (coreLeafL (𝐤)) (Record.privVarOf (𝐬𝐫𝐜𝐬)) r off) false).map Prod.fst = WordNode.dualWord A := by
    rw [← hAt]
    simp [decoWordAt, WordNode.dualWord, DecoLetter.dual, List.map_reverse, Function.comp_def]
  set ρw := (wordLiftsC (outPC (concTL X) (𝐗) (𝐰𝐬𝐩)) 1 (𝐞𝐯)).getD off 1 with hρw
  set L₀ := leftLift (concTL X).σ (v.map (𝐗).letterOf) ρw with hL₀
  obtain ⟨more₁, hmore₁⟩ := eraseDecorated_privP0I (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤))
    (coreLeafL (𝐤)) (Record.privVarOf (𝐬𝐫𝐜𝐬)) r hflat
  have hports := Record.evalWith_portsBelow_kit X (routeBlocks X) (routeBanks X) (𝐫𝐤) (𝐬𝐭) r hwt hcov
  have hpt : (CExpr.table l s t : CExpr (𝐐).R.signature).PortsBelow (𝐰𝐬𝐩).length :=
    portsBelow_of_mem_leavesFrom _ (𝐞𝐯) 0 hports hleaf
  have hwn : off < wordCount (𝐞𝐯) := by
    have := offset_mem_wordNodesFrom hoff
    rw [← nWord_eq_wordCount]
    simpa using this.2
  have hlifts : (𝐥𝐢𝐟𝐭𝐬𝐪).getD off [] = runLifts L₀ (((A ++ WordNode.dualWord A).map (𝐗).letterOf).map (concTL X).σ) := by
    show (slotLiftsC (concTL X) (𝐗) (eraseDecorated (𝐏𝐪)) (turnCoords (𝐗) (𝐜𝐮) (eraseDecorated (𝐏𝐪)))
      (outPC (concTL X) (𝐗) (eraseDecorated (𝐏𝐪))) 1 (𝐞𝐯)).getD off [] = _
    rw [getD_slotLiftsC (concTL X) (𝐗) _ _ _ 1 (𝐞𝐯) hwn]
    erw [getD_wordNodesC hoff]
    rw [hmore₁]
    erw [wordLiftsC_append (concTL X) (𝐗) (𝐰𝐬𝐩) more₁ 1 (𝐞𝐯) hports]
    have hEt := expandVars_append (𝐗) (𝐰𝐬𝐩) more₁ (CExpr.table l s t) hpt
    obtain ⟨⟨E₀, ps₀⟩, hE₀⟩ := Option.isSome_iff_exists.mp
      (expands_of_mem_leavesFrom (𝐗) (𝐰𝐬𝐩) (𝐞𝐯) 0 (Option.isSome_iff_exists.mpr ⟨_, hE⟩) _ hleaf)
    change CExpr.expandVars (𝐗) (𝐰𝐬𝐩) (CExpr.table l s t) = _ at hE₀
    rw [← hEt] at hE₀
    have hE₀' := hE₀
    simp only [CExpr.expandVars, Option.map_eq_some_iff] at hE₀'
    obtain ⟨e, he, hEe⟩ := hE₀'
    cases hEe
    have hwp : turnCoords (𝐗) (𝐜𝐮) (𝐰𝐬𝐩 ++ more₁) (.table l s t) = readSlots e := by simp only [turnCoords, he]
    erw [nodeSlotLifts_eq_readLifts (T := concTL X) (ρ := ρw) hE₀ hwp]
    have hpw : portWordAt (𝐰𝐬𝐩 ++ more₁) t = portWordAt (𝐰𝐬𝐩) t := portWordAt_append _ more₁ hpt.2
    have hnl : coreLeafL (𝐤) l = false := by
      cases hc : coreLeafL (𝐤) l
      · rfl
      · have := (coreLeaf_disj _ l hc).2
        rw [hs] at this
        cases this
    obtain ⟨h1, -⟩ := plusIslandTableI_lifts X (routeBlocks X) (routeBanks X) l _ _ e he
    have hrl := plusIslandTableI_islReads X (routeBlocks X) (routeBanks X) he
    unfold islReads at hrl
    rw [if_neg hltr, if_pos hs] at hrl
    erw [h1 hnl ρw, hrl, hpw]
    rfl
  have hA0 : 0 < A.length := by rw [hAl]; omega
  have hhead : ((𝐥𝐢𝐟𝐭𝐬𝐪).getD off []).headD 1 = L₀ := by
    rw [hlifts]
    obtain ⟨a₀, A', hA'⟩ : ∃ a₀ A', A = a₀ :: A' := by
      cases hAc : A with
      | nil => rw [hAc] at hA0; simp at hA0
      | cons a₀ A' => exact ⟨a₀, A', rfl⟩
    rw [hA']
    rfl
  have hdrop : (((𝐥𝐢𝐟𝐭𝐬𝐪).getD off []).drop A.length).headD 1 =
      wordPerm (concTL X).σ (A.map (𝐗).letterOf) * L₀ := by
    rw [hlifts, List.map_append]
    erw [runLifts_map_append]
    rw [List.drop_append_of_le_length (by
      rw [length_runLifts]; exact ((List.length_map _).trans (List.length_map _)).symm.le),
      List.drop_of_length_le (by
      rw [length_runLifts]; exact ((List.length_map _).trans (List.length_map _)).le), List.nil_append]
    obtain ⟨a₀, A', hA'⟩ : ∃ a₀ A', WordNode.dualWord A = a₀ :: A' := by
      cases hAc : WordNode.dualWord A with
      | nil =>
          have h1 : (WordNode.dualWord A).length = A.length := by simp [WordNode.dualWord]
          rw [hAc] at h1
          simp only [List.length_nil] at h1
          omega
      | cons a₀ A' => exact ⟨a₀, A', rfl⟩
    rw [hA']
    rfl
  -- the typed letter of the far letter
  have hend := leafEntry_table_tgt (concTL X) (𝐗) (𝐰𝐬𝐩) hoff (by rw [← hKR]; exact ha'')
  have hb : ((concTL X).word (A.map (𝐗).letterOf) L₀)[j]? = some a'' := by
    have hvA : v = A ++ v.drop A.length := by
      rw [hA]; unfold stripWord
      rw [List.length_take, Nat.min_eq_left (by omega), List.take_append_drop]
    have h2 := hend
    simp only [outLettersC] at h2
    erw [show permLift (outPC (concTL X) (𝐗) (𝐰𝐬𝐩) (.table l s t)) ρw = L₀ from rfl] at h2
    rw [← hv', hvA, List.map_append, (concTL X).word_append, List.getElem?_append_left (by
      rw [LiftedLetters.length_word, List.length_map]; omega)] at h2
    exact h2
  have hsort := strip_slot_sort (concTL X) (𝐗).letterOf (plusLifts_mate X 𝐑 𝐱) (plusLifts_dual X 𝐑 𝐱)
    (plusTDatum_sort_dual X 𝐑 𝐱) A L₀ (by omega) (by rw [hAl]; exact hi) hb
    (fun hiA => by
      have := hfwd (lt_of_lt_of_eq hiA (hAl.trans hK.symm))
      rw [hAt, hhead] at this
      exact this)
    (fun hiA => by
      have hKA : (𝐏𝐪).len (Record.privCopyBase (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤))
          (coreLeafL (𝐤)) (Record.privVarOf (𝐬𝐫𝐜𝐬)) r off) = A.length := hK.trans hAl.symm
      have := hbwd (by rw [hKA]; exact hiA)
      rw [hAf, hKA, hdrop] at this
      exact this)
  refine ⟨⟨by rw [hlab]; exact hz, u', a, a', chainTransportS (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱)
    (inPC (concTL X) (𝐗) (𝐰𝐬𝐩)) (outPC (concTL X) (𝐗) (𝐰𝐬𝐩)) (𝐗) (𝐰𝐬𝐩) 1 Kc.fillR (𝐲𝐩) s', ?_, ?_, hF, ?_⟩,
    _, x₁, by rw [← hKL]; exact hv, by rw [hlab]⟩
  · rw [← hKR, show t₀.2.1.1 = svOf (𝐝𝐚𝐭𝐚) m from hsvt.symm]
    exact hu'v
  · rw [← hKR]; exact hLE
  · rw [← hsa'']
    exact hsort.symm

end Kit

end SymPlGH.Paper.Section14Record
