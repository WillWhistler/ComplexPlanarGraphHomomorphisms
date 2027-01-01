module

public import SymPlGH.Even.Direct.RouteWalk.RouteWalkDenPaths
public import SymPlGH.Even.Direct.Route.RouteFamValues
public import SymPlGH.Even.Direct.Route.RouteNormTyping
public import SymPlGH.Util.WithoutInfoTrees

/-!
# The split merged values of the walk of an entry of the route are typed over the replay program

See Lemmas 14.36 and 14.37, at the typed datum of Lemmas 13.25 and 14.37: every key generated this way is typed
by the propagation rules.

The merged values of the walk of an entry over the compressed program are typed at the lifts of the turn coordinates
(`routeFam_typedMerged_full`). Over the replay program followed by the standalone nodes they are typed too
(`routeWalk_typedMergedKeys`): at a key of a read cup, a read cap or a strip, which carries no rail, both merged values
read the same words (`termsAlong_mergedOracle_whole`, `typedSelM_of_termsAlong`); at the other keys the lifts run
along the stretches of the pieces (`routeWalk_hrunKeys`), so the data of the two merged values read the same selected
letters (`selDataM_mergeKey_sameDatum`, `typedSelM_of_sameData`). The split keeps the typing (`typedSelM_normAt`): the
split values are along one path (`routeDen_pathKinds`), the halves of a read cap have one number of letters
(`routeWalk_hmidCaps`), and the lifts run along the letters of the split at the read cups and caps
(`routeWalk_hrunNodes`); this is the premise `hty` of `routeWalk_turns` (`routeWalk_htyKeys`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Algorithm.Bands SymPlGH.Record.Direct.KeyRuns SymPlGH.Record.Direct.CutGraph
open PlanarCounting.Statement (ExactFieldPresentation)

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

without_info_trees
local notation "STW" => routeStart 𝐋 (routeEx X) (eraseDecorated PF) CF (routeFamMarks X p, [])
  (labelDefault (routeEx X) PF)

/-- **The merged values of the walk of an entry of the route over the replay program are typed at the lifts of the
turn coordinates** (Lemmas 14.36 and 14.37), at every key of the instrumented elimination:
from their typing over the compressed program (`routeFam_typedMerged_full`), through the same words at the keys of the
read cups, read caps and strips (`termsAlong_mergedOracle_whole`), through the same data elsewhere
(`selDataM_mergeKey_sameDatum`, the lifts running along the stretches of the pieces by `routeWalk_hrunKeys`). -/
theorem routeWalk_typedMergedKeys {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hshp : routeShapes X p)
    (hcaps : PureCapsAt (routeRail X) p) (hcups : CupsOffAt (routeRail X) p)
    (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S) (TP : TablePieces LO TS)
    {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList (routeTableSide X).NT (routeDeco X p) (routeRail X) LO TS (respellState p) ss)
    (hrd : ReadsList (routeTableSide X).NT (routeDeco X p) (respellState p) rd) {d : ℕ} (code : (𝐓).Perms ↪ Fin d)
    (Y : List (Fin d)) {E : Σ u v, OExpr (routeRd X).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (routeEx X) (eraseDecorated PF) CF = some (E, ps)) :
    ∀ off, off ∈ (DFW).2.2.1.map Prod.fst →
      TypedSelM (routeSlotTwistR X) PVW (routeEx X).letterOf (compactProg CRB PZ) STW (MM off) ((LIW).getD off []) := by
  intro k hk
  have hoff' : k ∈ (FK).2.2.1.map Prod.fst := by
    rw [← keys_fst_route X hT hprobes typed hlabels hLC hpos]
    exact hk
  obtain ⟨o, ho⟩ := mem_map_fst_iff_lookup.mp hoff'
  obtain ⟨J, hJ⟩ := routeKey_wordNode X hpos ho
  have hJF : CutGraph.WordNodeAt CF k (J.mapAddr fun q => (phiOf PHI q.1, q.2)) :=
    wordNodeAt_mapAddr_of _ _ k _ (by rw [finalExpr_route X hT hprobes typed hlabels hLC hpos]; exact hJ)
  have hlt : k < nWord CF := by
    rw [nWord_eq_wordCount]
    exact CutGraph.wordNodeAt_lt _ _ _ hJF
  have hTM := (routeFam_typedMerged_full X hT hprobes typed hlabels hLC hshp hcaps hcups hpos hS TP hss hrd
    (routeSlotTwistR X) (routeWord_hdual X) (routeWord_hlo X) (routeWord_hsd X) code Y hE).1 k hlt
  have hO : routeMovedOrigins X p hpos S = fun o => ((ORG) o).map (movePiece (phiOf PHI)) := by
    funext o
    simp only [routeMovedOrigins_eq, lookup_map_snd]
  rw [hO] at hTM
  have hmv := routeDen_moved X hT hprobes typed hlabels hLC hpos hS k
  by_cases hk123 : (KD).getD k 0 = 1 ∨ (KD).getD k 0 = 2 ∨ (KD).getD k 0 = 3
  · have hrf : ((ORG) k).any (pieceHasRail (compactProg CRB PZ) (routeRail X)) = false := by
      by_contra hr
      have hr' : ((ORG) k).any (pieceHasRail (compactProg CRB PZ) (routeRail X)) = true := by
        simpa only [Bool.not_eq_false] using hr
      obtain ⟨h1, h2, h3⟩ := routeKey_rail_kind X hT hprobes typed hlabels hLC hcaps hcups hpos TP ss rd hr'
      rcases hk123 with h | h | h
      · exact h1 h
      · exact h2 h
      · exact h3 h
    have hTA := termsAlong_mergedOracle_whole (routeSlotTwistR X) PVW (routeRail X) CRB (phiOf PHI) (CRB).turns ORG k
      hmv (fun hr => absurd hr (by rw [hrf]; decide))
    exact (typedSelM_of_termsAlong (routeSlotTwistR X) PVW STW hpos (routeWord_hlo X) (routeWord_hmate X)
      (routeWord_hdual X) (routeWord_hsd X) hTA ((LIW).getD k [])).mpr hTM
  · simp only [not_or] at hk123
    obtain ⟨h1, h2, h3⟩ := hk123
    have hrun := routeWalk_hrunKeys X hT hprobes typed hlabels hLC hcaps hcups hpos hS TP hss hrd hE k hk h1 h2 h3
    have hpm := piecesMoved_compactProg CRB (phiOf PHI) ((ORG) k) hmv
    have hσ := termsAlong_compactValue CRB PZ PCW PVW ((CRB).turns.lookup k)
    rw [← lookup_map_snd, ← lookup_map_snd] at hσ
    have hm : RefsAlong (compactProg CRB PZ) PF
        ((((CRB).turns.map fun t => (t.1, t.2.shiftRefs (PZ).length)).lookup k).getD (.lit []))
        ((((CRB).turns.map fun t => (t.1, t.2.shiftRefs (PCW).length)).lookup k).getD (.lit [])) := by
      rw [lookup_map_snd, lookup_map_snd]
      exact refsAlong_compactValue CRB PZ PCW _
    refine typedSelM_of_sameData (routeSlotTwistR X) PVW (compactProg CRB PZ) STW hpos (routeWord_hlo X)
      (routeWord_hsd X) (fun _ => false) PF _ _ ((LIW).getD k []) ((LIW).getD k []) hTM ?_
      fun _ _ h => (Bool.false_ne_true h).elim
    simp only [Bool.not_false, List.filter_true]
    exact selDataM_mergeKey_sameDatum_or (routeSlotTwistR X) PVW (phiOf PHI) (routeWord_hmate X)
      (routeWord_hdual X) (routeRail X) hσ hm ((ORG) k) ((LIW).getD k []) hpm (Or.inr hrun)

set_option maxHeartbeats 800000 in
/-- **The split merged values of the walk of an entry of the route are typed over the replay program at the lifts of
the turn coordinates** (Lemmas 13.25 and 14.37; the premise `hty` of `routeWalk_turns`):
the merged values are typed (`routeWalk_typedMergedKeys`) and the split keeps the typing (`typedSelM_normAt`), the
merged value along one path at the read cups, read caps and strips (`routeDen_pathKinds`), its halves of one number of
letters at the read caps (`routeWalk_hmidCaps`), the lifts running along the letters of the split at the read cups and
caps (`routeWalk_hrunNodes`). -/
theorem routeWalk_htyKeys {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hshp : routeShapes X p)
    (hcaps : PureCapsAt (routeRail X) p) (hcups : CupsOffAt (routeRail X) p)
    (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S) (TP : TablePieces LO TS)
    {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList (routeTableSide X).NT (routeDeco X p) (routeRail X) LO TS (respellState p) ss)
    (hrd : ReadsList (routeTableSide X).NT (routeDeco X p) (respellState p) rd) {d : ℕ} (code : (𝐓).Perms ↪ Fin d)
    (Y : List (Fin d)) {E : Σ u v, OExpr (routeRd X).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (routeEx X) (eraseDecorated PF) CF = some (E, ps)) :
    ∀ off, off ∈ (DFW).2.2.1.map Prod.fst →
      TypedSelM (routeSlotTwistR X) PVW (routeEx X).letterOf (compactProg CRB PZ) STW (MO off) ((LIW).getD off []) := by
  intro k hk
  have hA := routeWalk_typedMergedKeys X hT hprobes typed hlabels hLC hshp hcaps hcups hpos hS TP hss hrd code Y hE k hk
  by_cases hk123 : (KD).getD k 0 = 1 ∨ (KD).getD k 0 = 2 ∨ (KD).getD k 0 = 3
  · have hrf : ((ORG) k).any (pieceHasRail (compactProg CRB PZ) (routeRail X)) = false := by
      by_contra hr
      have hr' : ((ORG) k).any (pieceHasRail (compactProg CRB PZ) (routeRail X)) = true := by
        simpa only [Bool.not_eq_false] using hr
      obtain ⟨h1, h2, h3⟩ := routeKey_rail_kind X hT hprobes typed hlabels hLC hcaps hcups hpos TP ss rd hr'
      rcases hk123 with h | h | h
      · exact h1 h
      · exact h2 h
      · exact h3 h
    have hpM : PathTerm (MM k) :=
      routeDen_pathKinds X hT hprobes typed hlabels hLC hpos TP ss rd PHI PVW k hrf hk123
    refine typedSelM_normAt (routeSlotTwistR X) PVW (routeEx X).letterOf (compactProg CRB PZ) STW (routeWord_hmate X)
      _ (fun _ => hpM) (fun h2 => ?_) (fun h12 => ?_) hA
    · have hmid := routeWalk_hmidCaps X hT hprobes typed hlabels hLC hcaps hcups hpos hS TP hss hrd k h2 hrf
      have hM0 := mergedOracle_railFree_compact CRB PZ PVW (routeRail X) ORG k hrf
      have hM : (MM k) = ((TAU k).shiftRefs (PZ).length).map PVW := hM0
      have hmidM : 2 * (((MM k).refs.take (midRefs (compactProg CRB PZ).len (MM k))).map
          fun r => (compactProg CRB PZ).len r.1).sum =
            ((MM k).refs.map fun r => (compactProg CRB PZ).len r.1).sum := by
        have hal0 := aligned_shiftRefs_map (len := (CRB).extra.len) (len' := (compactProg CRB PZ).len) (PZ).length
          (len_compactProg CRB PZ) PVW (TAU k)
        have hal := hal0 hmid
        rw [hM]
        exact hal
      refine ⟨(MM k).refs.take (midRefs (compactProg CRB PZ).len (MM k)),
        (MM k).refs.drop (midRefs (compactProg CRB PZ).len (MM k)), (List.take_append_drop _ _).symm, ?_⟩
      have hsplit : ((MM k).refs.map fun r => (compactProg CRB PZ).len r.1).sum =
          (((MM k).refs.take (midRefs (compactProg CRB PZ).len (MM k))).map
            fun r => (compactProg CRB PZ).len r.1).sum +
          (((MM k).refs.drop (midRefs (compactProg CRB PZ).len (MM k))).map
            fun r => (compactProg CRB PZ).len r.1).sum := by
        rw [← List.sum_append, ← List.map_append, List.take_append_drop]
      omega
    · obtain ⟨q, hq⟩ := cupCap_of_wordKinds (routeStripL X) TLab CF k h12
      rcases hq with hq | hq
      · exact routeWalk_hrunNodes X hT hprobes typed hlabels hLC hcaps hcups hpos hS TP hss hrd code Y hE k _ hq rfl hrf
      · exact routeWalk_hrunNodes X hT hprobes typed hlabels hLC hcaps hcups hpos hS TP hss hrd code Y hE k _ hq rfl hrf
  · simp only [not_or] at hk123
    obtain ⟨h1, h2, h3⟩ := hk123
    rw [normAt_of_ne _ h1 h2 h3]
    exact hA

end Route

end SymPlGH.Record.Direct
