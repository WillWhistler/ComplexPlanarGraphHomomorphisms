module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxRootHoleDetached
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxHsvKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxStripPremCoord
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxStripPremRoute
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxStripPremStart

/-!
# The turn coordinates of the strips at the closed records of the run (Section 14.10, Lemma 14.47; Lemma 14.37)

At a closed record of the run of Lemma 14.23, at the route kit, along a matched context of `D⁺` and its evaluation
expression whose holes are its sites, a turn coordinate carried by a far letter of a strip of a hole has the coordinate
data of the public form (`route_hislStrip`, the first branch of `IslCoordCarriers`): `kit_stripCoordF` at the strip
leaf placed among the strips of the hole (`leaf_stripPlace`), with the tuples at the hole from `kit_holeSlices`, the
crossing steps, the chains and the names of the read bends of `D⁺` (`route_stripPassSpec`, `route_stripNames`), the start
variables and values of the far letters (`kit_hsv_strip`), and the chains from the readers of the variables spliced into
the evaluation expression (`stripStarts`) along the chains inside the holes (`route_hseg`) and the relation of the starts
of the holes.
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

/-- **A strip leaf has its place among the strips** of the expression it lies in: read from the leaf `oE`, a strip leaf
`p` of `e` is the leaf `p - oE` of a word node of `e` read from the leaf `0`, listed among the strips of `e`. -/
theorem leaf_stripPlace {L : ExactFieldPresentation} {R₀ : RecordDatum L} (stripL : ℕ → Bool)
    (e : CExpr R₀.signature) {oE p l : ℕ} {s t : ℕ × Bool} (h : (p, CExpr.table l s t) ∈ leavesFrom e oE)
    (hl : stripL l = true) :
    ∃ os kw n : ℕ, p = oE + os ∧ (kw, os, CExpr.table l s t) ∈ wordNodesFrom e 0 0 ∧
      (stripOffs stripL e 0)[n]? = some os := by
  rw [leavesFrom_offShift e 0 oE] at h
  obtain ⟨⟨os, c⟩, hm, heq⟩ := List.mem_map.mp h
  simp only [Nat.sub_zero, Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  obtain ⟨kw, hkw⟩ := exists_wordNode_of_tableLeaf e 0 0 hm
  obtain ⟨n, hn⟩ := exists_stripOffs stripL e hm hl
  exact ⟨os, kw, n, by omega, hkw, hn⟩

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
set_option hygiene false in
local notation "𝐬𝐫𝐜𝐬𝐅" => (siteFrom (𝐐).X (𝐰𝐬) (fun l : ℕ => l = plusTrLabel X (routeTyping X))
    (islandSitesB (kitForced X (routeBlocks X) (routeBanks X))
      ((𝐐).code (1 : (plusTDatum X (routeTyping X) (concExtra X)).Perms))) (𝐃𝐩) (𝐞𝐯)).2


set_option maxHeartbeats 8000000 in
/-- **A turn coordinate carried by a far letter of a strip of a hole has the coordinate data of the public form** at a
closed record of the run, at the route kit (Lemma 14.47; the first branch of `IslCoordCarriers`): along a
matched context of `D⁺` and its evaluation expression whose holes are its sites, at a public tuple with the forced
values of the comparison, the data of the turn slots of the private decorated program giving the start variables and
the values of the coordinates, and a relation of the starts of the holes along which the chains of `D⁺` from the
readers of the variables inside the holes splice, reading the private copies of the variables. -/
theorem route_hislStrip {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) (ws : WordProgram) {x : Input D}
    {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) (hwsE : ws = 𝐰𝐬𝐩)
    (couponOutL : Equiv.Perm 𝐕 → Fin (𝐐).R.signature.coupons → (plusTDatum X 𝐑 𝐱).Perms → TSel (𝐐).R.readerCount →
      TSel (𝐐).R.readerCount) (carries : Fin (𝐐).R.signature.coupons → Bool)
    (dflt : Fin 𝐝) (yP w : List (Fin 𝐝)) (hyl : yP.length = nVars (𝐃𝐩)) (hForced : ForcedOK (𝐬𝐫𝐜𝐬𝐅) yP)
    (hY : ∀ e ∈ wordNodesFrom (𝐞𝐯) 0 0, ∀ l s t, e.2.2 = .table l s t →
      l ≠ (𝐂𝐚).transLabel → coreStripL (𝐤) l = true → ∃ hh o q,
        Record.privStripSite (𝐂𝐚) (𝐄) (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) r e.1 = some (hh, o, .cup q) ∧
        q.1 < (Record.plusDecoProgram (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r).length ∧
        portWordAt (eraseDecorated (Record.plusDecoProgram (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r)) q =
          stripWord (portWordAt (Record.evalProgram (𝐂𝐚) (𝐄) (𝐫𝐤) r) t))
    {e' : OExpr (𝐐).R.signature [] []} {ps' : List ℕ}
    (hE : CExpr.expandVars (𝐗) ws (𝐞𝐯) = some (⟨[], [], e'⟩, ps'))
    {wc : List ℕ} {sv : ℕ → ℕ}
    {Vl : ℕ → Equiv.Perm (Σ s, Fin ((plusTDatum X 𝐑 𝐱).slots s))}
    {lit : ℕ → Option (Σ a : Fin (plusTDatum X 𝐑 𝐱).letters, Fin ((plusTDatum X 𝐑 𝐱).readerCount a))}
    (hlit : ∀ m, lit m = none) (t : List (Fin 𝐝))
    {refOK : ℕ → Prop} (href : ∀ m, refOK m) (ht : TurnValuesAt refOK (𝐤𝐢𝐧𝐝) wc ps' sv Vl lit (𝐲𝐩) t)
    (lifts' : List (List (Equiv.Perm 𝐕)))
    (hsvD : ∀ m, sv m = svOf (turnDataL (concTL X) (𝐗).letterOf (concTl X) (concReaders X) (𝐭𝐮𝐫𝐧𝐬𝐪) lifts' (𝐏𝐪) (𝐞𝐯) 0) m)
    (hVD : ∀ m, Vl m = turnValue (Equiv.Perm 𝐕) (plusTau X 𝐑 𝐱) (leafBase (𝐕𝐪).length) (𝐏𝐪)
      (turnDataL (concTL X) (𝐗).letterOf (concTl X) (concReaders X) (𝐭𝐮𝐫𝐧𝐬𝐪) lifts' (𝐏𝐪) (𝐞𝐯) 0) (𝐥𝐞𝐚𝐟𝐐) m)
    {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → Equiv.Perm 𝐕 → List (Fin 𝐝) → TSel (𝐐).R.readerCount →
      TSel (𝐐).R.readerCount} {tt tt' : List (Fin 𝐝)} {σ : TSel (𝐐).R.readerCount}
    (Kc : SiteCtx (𝐐).R.signature) (hKL : Kc.fillL = 𝐃𝐩) (hKR : Kc.fillR = 𝐞𝐯) (hHO : Kc.HolesOK (𝐒𝐒))
    (hStrip : Record.StripSiteCtx (𝐂𝐚) (𝐄) (𝐫𝐤) (𝐬𝐭) r Kc)
    (hM : CtxMatch (concTL X) (concReaders X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) couponOutL carries (𝐐).X (𝐗) (𝐰𝐬) ws (𝐜𝐮) (𝐜𝐮)
      tabF tabF' yP (𝐲𝐩) tt tt' Kc 0 0 0 0 1 σ)
    (StartCorr : ℕ × ℕ → ℕ × ℕ → Prop)
    (hsegS : ∀ (e e' : CExpr (𝐐).R.signature) (vbE vbE' : ℕ) (ρE : Equiv.Perm 𝐕) (oE oE' : ℕ),
      CtxHole (concTL X) (𝐐).X (𝐰𝐬) Kc 0 0 1 0 0 e e' vbE vbE' ρE oE oE' →
      ∀ (u : ℕ × ℕ) (bv : Bool) (jv : ℕ) (v v' : ℕ × ℕ) (s : List (FlowStep × Bool)),
        oE ≤ u.1 → u.1 < oE + leafCount e → holeBnd (𝐰𝐬) e oE bv jv = some v → holeBnd ws e' oE' bv jv = some v' →
        LetterChainIn (ws := (𝐰𝐬)) (passes := (plusPasses (𝐰𝐬))) (fun z => oE ≤ z.1 ∧ z.1 < oE + leafCount e) Kc.fillL
          u s v →
        ∃ u' s', StartCorr u u' ∧ LetterChainS (plusSm X 𝐑 𝐱) (𝐗) ws (𝐜𝐮) (𝐏𝐒) (𝐓𝐓) Kc.fillR u' s' v' ∧
          (holeCorr (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (𝐗) ws ρE e' vbE' (𝐲𝐩) bv jv)⁻¹ *
              chainTransportS (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (inPC (concTL X) (𝐗) ws) (outPC (concTL X) (𝐗) ws) (𝐗) ws
                1 Kc.fillR (𝐲𝐩) s' =
            (holeCorr (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (𝐐).X (𝐰𝐬) ρE e vbE yP bv jv)⁻¹ *
              chainTransport (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (inPC (concTL X) (𝐐).X (𝐰𝐬))
                (outPC (concTL X) (𝐐).X (𝐰𝐬)) (𝐐).X (𝐰𝐬) 1 Kc.fillL yP s)
    (hhole : ∀ (x₀ : ℕ × ℕ) (v : ℕ), (x₀, v) ∈ varLetters Kc.fillL 0 0 →
      ∀ (e e' : CExpr (𝐐).R.signature) (vbE vbE' : ℕ) (ρE : Equiv.Perm 𝐕) (oE oE' : ℕ),
      CtxHole (concTL X) (𝐐).X (𝐰𝐬) Kc 0 0 1 0 0 e e' vbE vbE' ρE oE oE' → oE ≤ x₀.1 → x₀.1 < oE + leafCount e →
      ∀ u', StartCorr x₀ u' → (u', Record.privVarOf (𝐬𝐫𝐜𝐬) v) ∈ varLetters Kc.fillR 0 0) :
    ∀ m < wc.length, ∀ (eH eH' : CExpr (𝐐).R.signature) (vbE vbE' : ℕ) (ρE : Equiv.Perm 𝐕) (oE oE' p l : ℕ)
        (s t : ℕ × Bool), CtxHole (concTL X) (𝐐).X (𝐰𝐬) Kc 0 0 1 0 0 eH eH' vbE vbE' ρE oE oE' →
        (p, .table l s t) ∈ leavesFrom eH' oE' → coreStripL (𝐤) l = true → l ≠ plusTrLabel X 𝐑 →
        ∀ j < ((portWordAt ws t).length - (portWordAt ws s).length) / 2,
        ((p, (portWordAt ws s).length + j), m) ∈ turnLetters (𝐗) ws (𝐜𝐮) (𝐓𝐓) Kc.fillR 0 0 →
      IslCoordCarriers (T := concTL X) (code := 𝐜𝐨𝐝𝐞) (X := 𝐗) (ws := ws) (sm := plusSm X 𝐑 𝐱) (letterCup := 𝐜𝐮)
        (tabTurns := 𝐓𝐓) (concHτ X) (coreStripL (𝐤)) (coreLeafL (𝐤)) (𝐏𝐒) Kc.fillR (𝐤𝐢𝐧𝐝) ps' sv Vl (𝐲𝐩) m := by
  subst hwsE
  intro m hm eH eH' vbE vbE' ρE oE oE' p l s t hH hJe hs hl j hj hjm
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
  obtain ⟨-, htv⟩ := ht
  obtain ⟨u, xx, ii, -, -, -, hrd⟩ := htv m hm
  obtain ⟨xs, is, hk1, hk2⟩ := hrd (hlit m) (href m)
  exact kit_stripCoordF X (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (𝐗) (privLetterOf_eq X (routeBlocks X) (routeBanks X))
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
    (Record.privVarOf (𝐬𝐫𝐜𝐬))
    (fun off hoff' => by
      have hb := kit_hsv_strip X H.concrete h hY hE lifts' yP
        (privTurnsIn_carriers (routeRail X) (𝐰𝐬𝐩) (𝐞𝐯) (𝐞𝐯) 0 0 hE (fun e he => he))
        (mem_leavesFrom_of_wordNodes _ hoff') hs hj (by rw [← hKR]; exact hjm) off hoff'
      rw [hsvD m, hVD m]
      exact hb)
    hstart
    ⟨xs, is, hk1, hk2.1, fun x₀ a hv hle => by
      rw [leafEntry_eq_of_liftKind (concTL X) (𝐗) (𝐰𝐬𝐩) hER _ hv hle hk1]⟩
    (privTurnsIn_carriers (routeRail X) (𝐰𝐬𝐩) Kc.fillR Kc.fillR 0 0 hER (fun e he => he))
    (fun p l s₁ t₁ hpl hl => kit_stripTablesL X (routeBlocks X) (routeBanks X) (routeRail X) (𝐰𝐬𝐩) (c := Kc.fillR)
      (Option.isSome_iff_exists.mpr ⟨_, hER⟩) (𝐂𝐚).transLabel p l s₁ t₁ hpl hl)
    (coreStripL (𝐤)) (coreLeafL (𝐤))

end Kit

end SymPlGH.Paper.Section14Record
