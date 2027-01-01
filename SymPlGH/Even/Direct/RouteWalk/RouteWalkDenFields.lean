module

public import SymPlGH.Even.Direct.DenCapRoute
public import SymPlGH.Even.Direct.DenCapLetters
public import SymPlGH.Even.Direct.Route.RouteLeafRefs
public import SymPlGH.Even.Direct.Cut.CutTableShapes
public import SymPlGH.Even.Direct.Route.RouteTabTurns
public import SymPlGH.Even.Direct.Elim.ElimValueFollow
public import SymPlGH.Even.Direct.RouteStrip.RouteStripPremises
public import SymPlGH.Even.Direct.Route.RouteSplitAligned
public import SymPlGH.Util.WithoutInfoTrees

/-!
# The lifts of the walk of an entry of the route at its word nodes

See Lemma 14.37, at the typed datum of Lemmas 13.25 and 14.37.

At a key without rails of a word node of the expression of an entry other than an island leaf, the lifts of the turn
coordinates run along the letters of the split merged value (`routeWalk_hrunNodes`: `routeWalk_runsN` with the lifts
of the word nodes of `routeWalk_nodeLifts` and the letters of `routeWalk_hlet`), and at a read cap along the letters
of the merged value (`routeWalk_hrunCaps`), whose compact value has its letter midpoint aligned
(`routeWalk_hmidCaps`). At an island leaf, and at every table other than an island strip, the merged value over the
compressed program and the value of the replay have references of at most one letter: the compact value by the
segments of the tables (`tableRefsOne_route`), the value of the replay by the segments of one letter of the recipe
words (`routeTabOK_route`); so the lifts run inside the references of both (`routeWalk_runLiftsIn_table`,
`routeReplay_runLiftsIn_table`, `routeWalk_hleafNodes`).

The kind of a word node at its place is its own kind (`getD_wordKinds_of_wordNodeAt`), and a term whose references
have at most one letter has its lifts running inside its references at any lifts (`runLiftsIn_of_refsOneLetter`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Algorithm.Bands SymPlGH.Record.Direct.KeyRuns SymPlGH.Record.Direct.CutGraph
open PlanarCounting.Statement (ExactFieldPresentation)

section Generic

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]

/-- **A term whose references have at most one letter has its lifts running inside its references**, at any lifts. -/
theorem runLiftsIn_of_refsOneLetter (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters)
    (P : DecoProgram) {G : Type} : ∀ (σ : DecoSel R₀ G) (ls : List H), RefsOneLetter P σ → RunLiftsIn T lo P σ ls
  | .lit _, _, _ => trivial
  | .ref j g b, ls, h => runLiftsIn_ref_of_length_le_one T lo P j g b ls h
  | .cat x y, ls, h => ⟨runLiftsIn_of_refsOneLetter T lo P x ls h.1, runLiftsIn_of_refsOneLetter T lo P y _ h.2⟩
  | .dupRef _ _ _ _, _, _ => trivial

/-- **The kind of a word node of an expression at its place is the kind of the node.** -/
theorem getD_wordKinds_of_wordNodeAt (stripL : ℕ → Bool) (trLabel : ℕ) :
    ∀ (c : CExpr R₀.signature) (k : ℕ) (J : CExpr R₀.signature), CutGraph.WordNodeAt c k J →
      (wordKinds stripL trLabel c).getD k 0 = (wordKinds stripL trLabel J).getD 0 0
  | .comp f g, k, J, h => by
      simp only [wordKinds]
      rcases h with h | ⟨hle, h⟩
      · have hk := CutGraph.wordNodeAt_lt f k _ h
        rw [List.getD_append _ _ _ _ (by rw [length_wordKinds, nWord_eq_wordCount]; exact hk)]
        exact getD_wordKinds_of_wordNodeAt stripL trLabel f k J h
      · rw [List.getD_append_right _ _ _ _ (by rw [length_wordKinds, nWord_eq_wordCount]; exact hle),
          length_wordKinds, nWord_eq_wordCount]
        exact getD_wordKinds_of_wordNodeAt stripL trLabel g _ J h
  | .tensor f g, k, J, h => by
      simp only [wordKinds]
      rcases h with h | ⟨hle, h⟩
      · have hk := CutGraph.wordNodeAt_lt f k _ h
        rw [List.getD_append _ _ _ _ (by rw [length_wordKinds, nWord_eq_wordCount]; exact hk)]
        exact getD_wordKinds_of_wordNodeAt stripL trLabel f k J h
      · rw [List.getD_append_right _ _ _ _ (by rw [length_wordKinds, nWord_eq_wordCount]; exact hle),
          length_wordKinds, nWord_eq_wordCount]
        exact getD_wordKinds_of_wordNodeAt stripL trLabel g _ J h
  | .table _ _ _, _, _, h => by
      obtain ⟨rfl, rfl⟩ := h
      rfl
  | .identity _, _, _, h => by
      obtain ⟨rfl, rfl⟩ := h
      rfl
  | .cup _, _, _, h => by
      obtain ⟨rfl, rfl⟩ := h
      rfl
  | .cap _, _, _, h => by
      obtain ⟨rfl, rfl⟩ := h
      rfl
  | .occ _, _, _, h => h.elim
  | .read _, _, _, h => h.elim
  | .select _, _, _, h => h.elim

end Generic

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false
set_option hygiene false

without_info_trees
local notation "𝐓" => (routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
without_info_trees
local notation "𝐓₀" => (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
without_info_trees
local notation "𝐋" => routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))
without_info_trees
local notation "𝐆" => (𝐓).Perms ⋊[actHom (routeSlotTwistR X).act (routeSlotTwistR X).mul]
  Equiv.Perm (ClassVariant D DL DR C)
without_info_trees
local notation "TT" => routeTable X (routeTyping X)
without_info_trees
local notation "TLab" => (routeTable X (routeTyping X)).transportLabel
without_info_trees
local notation "CO" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
without_info_trees
local notation "LO" => (routeTableSide X).NT.listOne
without_info_trees
local notation "TS" => letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
without_info_trees
local notation "FK" =>
  finalKt (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X) (respellState p)
without_info_trees
local notation "DFW" =>
  decoFinalW (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X) (respellState p)
without_info_trees
local notation "OT" => (FK).2.2.1.map fun t => (t.1, originPieces (routeEx X) (routeTableSide X).NT (routeDeco X p)
  hpos TLab CO (routeRail X) (respellState p) t.2)
without_info_trees
local notation "CRB" =>
  (cutReadsOf (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X) LO TS (respellState p)
    TP ss rd).build
without_info_trees
local notation "PZ" => (routeDeco X p).prog (respellState p)
without_info_trees
local notation "PCW" => compactDecoW (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts
without_info_trees
local notation "PHI" =>
  phiTableW (fun _ => routeRecipeDatum X p) (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts
without_info_trees
local notation "PF" => compactProg CRB PCW
without_info_trees
local notation "CF" => routeExpr (DFW).1 PHI
without_info_trees
local notation "CR" => compressReplayC (routeEx X) (routeTableSide X).NT TT (routeDeco X p).progOf
  (routeDeco X p).addrOf (routeDeco X p).raOf (decoCapOf (routeTableSide X).NT (routeDeco X p)) (respellState p)
without_info_trees
local notation "KD" => wordKinds (routeStripL X) TLab CF
without_info_trees
local notation "LW" => liftLeaf 𝐋 code (EvenProg.outPC 𝐋 (routeEx X) (eraseDecorated PF)) CF Y
without_info_trees
local notation "LR" => liftLeaf 𝐋 code (EvenProg.outPC 𝐋 (routeEx X) ((routeDeco X p).words (respellState p))) CR Y
without_info_trees
local notation "PVW" => pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul (CRB).words LW
without_info_trees
local notation "WPW" => turnCoords (routeEx X) (routeLetterCup X) (eraseDecorated PF)
without_info_trees
local notation "LIW" =>
  slotLiftsC 𝐋 (routeEx X) (eraseDecorated PF) WPW (EvenProg.outPC 𝐋 (routeEx X) (eraseDecorated PF)) 1 CF
without_info_trees
local notation "ORG" => fun o => ((OT).lookup o).getD []
without_info_trees
local notation "RV" => fun k => ((Tm.lookup k).getD (.lit [])).map pvO
without_info_trees
local notation "MO" k:max => normAt (compactProg CRB PZ).len ((KD).getD k 0)
  (mergedOracle (compactProg CRB PZ) PVW (routeRail X) ((CRB).turns.map fun t => (t.1, t.2.shiftRefs (PZ).length))
    ORG k)
without_info_trees
local notation "MM" k:max => mergedOracle (compactProg CRB PZ) PVW (routeRail X)
  ((CRB).turns.map fun t => (t.1, t.2.shiftRefs (PZ).length)) ORG k
without_info_trees
local notation "TAU" k:max => (((CRB).turns.lookup k).getD (.lit []))

/-- **The lifts of the walk of an entry of the route run along the letters of the split merged value at every word
node other than an island leaf whose key carries no rail** (Lemma 13.25; the premise `hrunN` of `routeWalk_turns`):
`routeWalk_runsN` with the lifts of the word nodes of the expression of the entry (`routeWalk_nodeLifts`) and the
letters of the split at the read cups and caps (`routeWalk_hlet`). -/
theorem routeWalk_hrunNodes {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hcaps : PureCapsAt (routeRail X) p)
    (hcups : CupsOffAt (routeRail X) p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S) (TP : TablePieces LO TS)
    {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList (routeTableSide X).NT (routeDeco X p) (routeRail X) LO TS (respellState p) ss)
    (hrd : ReadsList (routeTableSide X).NT (routeDeco X p) (respellState p) rd) {d : ℕ} (code : (𝐓).Perms ↪ Fin d)
    (Y : List (Fin d)) {E : Σ u v, OExpr (routeRd X).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (routeEx X) (eraseDecorated PF) CF = some (E, ps)) :
    ∀ k J, CutGraph.WordNodeAt CF k J → leafFlagOf (leafOfCore CO) J = false →
      ((ORG) k).any (pieceHasRail (compactProg CRB PZ) (routeRail X)) = false →
      RunsAlong 𝐋 ((LIW).getD k []) (decoSelLetters (routeEx X).letterOf (compactProg CRB PZ) (MO k)) :=
  fun k J hJ hleaf hrf =>
    routeWalk_runsN X hT hprobes typed hlabels hLC hpos hS TP ss rd code (routeLetterCup X) Y (fun _ => 1)
      (leafOfCore CO)
      (routeWalk_nodeLifts X hT hprobes typed hlabels hLC hcaps hcups hpos hS TP hss hrd (fun _ => 1) 1 hE) hJ hleaf
      hrf (routeWalk_hlet X hT hprobes typed hlabels hLC hcaps hcups hpos hS TP hss hrd code Y hJ hrf)

/-- **At a read cap whose key carries no rail the lifts of the walk of an entry of the route run along the letters of
the merged value** (Lemma 13.25; the premise `hrunM` of `routeWalk_turns`): `routeWalk_runsM` at the cap. -/
theorem routeWalk_hrunCaps {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hcaps : PureCapsAt (routeRail X) p)
    (hcups : CupsOffAt (routeRail X) p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S) (TP : TablePieces LO TS)
    {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList (routeTableSide X).NT (routeDeco X p) (routeRail X) LO TS (respellState p) ss)
    (hrd : ReadsList (routeTableSide X).NT (routeDeco X p) (respellState p) rd) {d : ℕ} (code : (𝐓).Perms ↪ Fin d)
    (Y : List (Fin d)) {E : Σ u v, OExpr (routeRd X).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (routeEx X) (eraseDecorated PF) CF = some (E, ps)) :
    ∀ k, (KD).getD k 0 = 2 → ((ORG) k).any (pieceHasRail (compactProg CRB PZ) (routeRail X)) = false →
      RunsAlong 𝐋 ((LIW).getD k []) (decoSelLetters (routeEx X).letterOf (compactProg CRB PZ) (MM k)) := by
  intro k h2 hrf
  obtain ⟨q, hq⟩ := cap_of_wordKinds (routeStripL X) TLab CF k h2
  exact routeWalk_runsM X hT hprobes typed hlabels hLC hpos hS TP ss rd code (routeLetterCup X) Y (fun _ => 1)
    (leafOfCore CO)
    (routeWalk_nodeLifts X hT hprobes typed hlabels hLC hcaps hcups hpos hS TP hss hrd (fun _ => 1) 1 hE) hq rfl hrf

/-- **At a read cap whose key carries no rail the compact value of the walk of an entry of the route has its letter
midpoint aligned** (Lemma 14.37; the premise `hmid` of `routeWalk_turns`): the merged value is aligned at
the read caps (`routeMidSpell_route`), so its compact value is (`aligned_of_routeMerged_free`). -/
theorem routeWalk_hmidCaps {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hcaps : PureCapsAt (routeRail X) p)
    (hcups : CupsOffAt (routeRail X) p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S) (TP : TablePieces LO TS)
    {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList (routeTableSide X).NT (routeDeco X p) (routeRail X) LO TS (respellState p) ss)
    (hrd : ReadsList (routeTableSide X).NT (routeDeco X p) (respellState p) rd) :
    ∀ k, (KD).getD k 0 = 2 → ((ORG) k).any (pieceHasRail (compactProg CRB PZ) (routeRail X)) = false →
      2 * (((TAU k).refs.take (midRefs (CRB).extra.len (TAU k))).map fun r => (CRB).extra.len r.1).sum =
        ((TAU k).refs.map fun r => (CRB).extra.len r.1).sum := by
  intro k h2 hrf
  obtain ⟨q, hq⟩ := cap_of_wordKinds (routeStripL X) TLab CF k h2
  have hlf := routeWalk_letterFit_route X hT hprobes typed hlabels hLC hcaps hcups hpos hS TP hss hrd (routeTL X) 1
  have hsp := routeMidSpell_route X hT hprobes typed hlabels hLC hcaps hcups hpos hS TP hss hrd (routeTL X) 1
    (routeMovedPieces_pure X hT hprobes typed hlabels hLC hcaps hcups hpos hS TP ss rd) hlf
  obtain ⟨-, -, hQ⟩ := wordNodesFit_slotLifts_at (routeTL X) (routeEx X) (eraseDecorated PF)
    (turnCoords (routeEx X) (routeLetterCup X) (eraseDecorated PF)) _ 1 CF 0 hsp k _ hq
  rw [Nat.zero_add] at hQ
  obtain ⟨⟨-, hmF⟩, -⟩ := hQ
  have hk : (wordKinds (routeStripL X) TLab (.cap q : CExpr (𝐓₀).signature)).getD 0 0 = 2 := rfl
  have hm := hmF (Or.inr hk)
  have h1 := aligned_of_routeMerged_free CRB (P₀ := PZ) (Pc := PCW) PHI (routeRail X) OT (build_words_zero _) (off := k)
  have h2 := h1 (routeDen_moved X hT hprobes typed hlabels hLC hpos hS k)
  have h3 := h2 hrf
  have h4 := h3 hm
  exact h4

/-- **At a table of the expression of an entry of the route other than an island strip whose key carries no rail, the
lifts run inside the references of the split merged value** (Lemma 14.37): the table has the kind `0`
(`getD_wordKinds_of_wordNodeAt`), the split keeps the merged value, which is its compact value
(`mergedOracle_railFree_compact`), whose references have at most one letter (`tableRefsOne_route` at the word node of
the compiled expression, `wordNodeAt_mapAddr`, `finalExpr_route`). -/
theorem routeWalk_runLiftsIn_table {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (TP : TablePieces LO TS) (ss : List CEnd) (rd : ℕ → ℕ → List (ℕ × ℕ)) {d : ℕ}
    (code : (𝐓).Perms ↪ Fin d) (Y : List (Fin d)) {k l : ℕ} {s t : ℕ × Bool}
    (hJ : CutGraph.WordNodeAt CF k (.table l s t)) (hst : routeStripL X l = false)
    (hrf : ((ORG) k).any (pieceHasRail (compactProg CRB PZ) (routeRail X)) = false)
    (ls : List (Equiv.Perm (ClassVariant D DL DR C))) :
    RunLiftsIn 𝐋 (routeEx X).letterOf (compactProg CRB PZ) (MO k) ls := by
  have hk0 : (KD).getD k 0 = 0 := by
    rw [getD_wordKinds_of_wordNodeAt (routeStripL X) TLab CF k _ hJ]
    simp [wordKinds, hst]
  have hMk₀ := mergedOracle_railFree_compact CRB PZ PVW (routeRail X) ORG k hrf
  have hMk : (MM k) = ((TAU k).shiftRefs (PZ).length).map PVW := hMk₀
  rw [hk0, normAt_of_ne _ (by decide : (0 : ℕ) ≠ 1) (by decide : (0 : ℕ) ≠ 2) (by decide : (0 : ℕ) ≠ 3), hMk,
    runLiftsIn_map]
  refine runLiftsIn_of_refsOneLetter 𝐋 (routeEx X).letterOf _ _ ls ?_
  obtain ⟨J₀, hJ₀, hJe⟩ := wordNodeAt_mapAddr (fun q => (phiOf PHI q.1, q.2)) (DFW).1 k _ hJ
  cases J₀ with
  | table l₀ s₀ t₀ =>
      simp only [CExpr.mapAddr, CExpr.table.injEq] at hJe
      obtain ⟨hl, -, -⟩ := hJe
      have hJ₁ : CutGraph.WordNodeAt (FK).1 k (.table l s₀ t₀) := by
        rw [← finalExpr_route X hT hprobes typed hlabels hLC hpos, hl]
        exact hJ₀
      have h1 := tableRefsOne_route X hpos TP ss rd k _ hJ₁ l s₀ t₀ rfl hst
      rw [lookup_compactTurns] at h1
      cases hτ : (CRB).turns.lookup k with
      | none => trivial
      | some σ =>
          rw [hτ] at h1
          exact h1
  | _ => simp [CExpr.mapAddr] at hJe

/-- **At a table of the expression of an entry of the route the lifts run inside the references of the value of the
replay** (Lemma 14.37): the value of the replay read through its table `Tm` is the value of the
instrumented elimination (`hTm`), whose values at the tables have references of at most one letter
(`routeTabOK_route`, the word node at its place `getD_wordNodesC_of_wordNodeAt`). -/
theorem routeReplay_runLiftsIn_table {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} {d : ℕ} (code : (𝐓).Perms ↪ Fin d) (Y : List (Fin d)) (Tm : List (ℕ × DecoSel (𝐓₀) ℕ))
    (pvO : ℕ → 𝐆)
    (hTm : ∀ k, ((Tm.lookup k).getD (.lit [])).map pvO =
      (((DFW).2.2.1.lookup k).getD (.lit [])).map (AccTerm.eval (fun j => (⟨(LR j).1, (LR j).2⟩ : 𝐆)) fun _ => 1))
    {k l : ℕ} {s t : ℕ × Bool} (hJ : CutGraph.WordNodeAt CF k (.table l s t))
    (ls : List (Equiv.Perm (ClassVariant D DL DR C))) :
    RunLiftsIn 𝐋 (routeEx X).letterOf PZ ((RV) k) ls := by
  obtain ⟨J₀, hJ₀, hJe⟩ := wordNodeAt_mapAddr (fun q => (phiOf PHI q.1, q.2)) (DFW).1 k _ hJ
  have hRV : (RV) k = (((DFW).2.2.1.lookup k).getD (.lit [])).map
      (AccTerm.eval (fun j => (⟨(LR j).1, (LR j).2⟩ : 𝐆)) fun _ => 1) := hTm k
  rw [hRV]
  refine runLiftsIn_of_refsOneLetter 𝐋 (routeEx X).letterOf _ _ ls ?_
  cases hσ : (DFW).2.2.1.lookup k with
  | none => trivial
  | some σ =>
      have hmem : (k, σ) ∈ (DFW).2.2.1 := by
        obtain ⟨l₁, l₂, he, -⟩ := List.lookup_eq_some_iff.mp hσ
        rw [he]
        exact List.mem_append_right _ List.mem_cons_self
      refine refsOneLetter_map_of_oneLetterRefs _ σ
        (routeTabOK_route X hT hprobes typed hlabels hLC hpos (k, σ) hmem ?_)
      show IsTableC ((wordNodesC (DFW).1).getD k (.identity (0, false)))
      rw [(getD_wordNodesC_of_wordNodeAt (DFW).1 k J₀ hJ₀).2]
      cases J₀ with
      | table _ _ _ => trivial
      | _ => simp [CExpr.mapAddr] at hJe

/-- **At an island leaf of the expression of an entry of the route whose key carries no rail the lifts run inside the
references of the split merged value and of the value of the replay** (Lemma 14.37; the premise `hleafR` of
`routeWalk_turns`): an island leaf is no island strip (`routeLeaf_stripL`), so `routeWalk_runLiftsIn_table` and
`routeReplay_runLiftsIn_table` apply. -/
theorem routeWalk_hleafNodes {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (TP : TablePieces LO TS) (ss : List CEnd) (rd : ℕ → ℕ → List (ℕ × ℕ)) {d : ℕ}
    (code : (𝐓).Perms ↪ Fin d) (Y : List (Fin d)) (Tm : List (ℕ × DecoSel (𝐓₀) ℕ)) (pvO : ℕ → 𝐆)
    (hTm : ∀ k, ((Tm.lookup k).getD (.lit [])).map pvO =
      (((DFW).2.2.1.lookup k).getD (.lit [])).map (AccTerm.eval (fun j => (⟨(LR j).1, (LR j).2⟩ : 𝐆)) fun _ => 1)) :
    ∀ k J, CutGraph.WordNodeAt CF k J → leafFlagOf (leafOfCore CO) J = true →
      ((ORG) k).any (pieceHasRail (compactProg CRB PZ) (routeRail X)) = false →
      RunLiftsIn 𝐋 (routeEx X).letterOf (compactProg CRB PZ) (MO k) ((LIW).getD k []) ∧
        RunLiftsIn 𝐋 (routeEx X).letterOf PZ ((RV) k) ((LIW).getD k []) := by
  intro k J hJ hleaf hrf
  cases J with
  | table l s t =>
      have hst : routeStripL X l = false := routeLeaf_stripL X l hleaf
      exact ⟨routeWalk_runLiftsIn_table X hT hprobes typed hlabels hLC hpos TP ss rd code Y hJ hst hrf _,
        routeReplay_runLiftsIn_table X hT hprobes typed hlabels hLC hpos code Y Tm pvO hTm hJ _⟩
  | _ => simp [leafFlagOf] at hleaf

end Route

end SymPlGH.Record.Direct
