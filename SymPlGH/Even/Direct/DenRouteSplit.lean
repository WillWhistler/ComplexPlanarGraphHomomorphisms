module

public import SymPlGH.Even.Direct.DenRouteSlots
public import SymPlGH.Even.Direct.DenKindNodes
public import SymPlGH.Even.Direct.SplitTyping
public import SymPlGH.Even.Direct.Cut.CutGraphRouteStrips
public import SymPlGH.Even.Direct.Route.RouteSplitAligned

/-!
# The split values of the route at the keys without rails

Lemma 14.37 (the split at the letter midpoint of the read cups, the strips
read as two halves), at the merged values of an entry of the route over the compact program of the positions with
sharing, at the kinds of the word nodes of the expression of the entry.

At a key without rails the merged value is the compact value placed after the program
(`mergedOracle_railFree_compact`), a term along one path at a read cup, a read cap and a strip
(`routeDen_pathKinds`: `cupKey_pathTerm`, `capKey_pathTerm`, and the two runs of a strip, `pathTerm_buildKey`). At a
read cup its split reads the letter values of the value at every assignment of the leaves in any group with a solution
of the cut graph (`routeDen_cupPalindrome`, from `cupMidPalindrome_sol` over the standalone nodes and
`cupNorm_compact_letterValue`). So the slots of the split merged values are those of the values of the elimination
at the read cups and the strips (`routeDen_slotsKinds`), and at the read caps where their split reads the letter values
of the value (`hcap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Algorithm.Bands SymPlGH.Record.Direct.KeyRuns
open PlanarCounting.Statement (ExactFieldPresentation)

namespace CutGraph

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

local notation "TT" => routeTable X (routeTyping X)
local notation "TLab" => (routeTable X (routeTyping X)).transportLabel
local notation "CO" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
local notation "LO" => (routeTableSide X).NT.listOne
local notation "TS" => letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
local notation "FK[" p ", " hpos "]" =>
  finalKt (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X) (respellState p)
local notation "DFW[" p ", " hpos "]" =>
  decoFinalW (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X) (respellState p)
local notation "OP[" p ", " hpos "]" =>
  originPieces (routeEx X) (routeTableSide X).NT (routeDeco X p) hpos TLab CO (routeRail X) (respellState p)
local notation "OT[" p ", " hpos "]" => (FK[p, hpos]).2.2.1.map fun t => (t.1, OP[p, hpos] t.2)
local notation "CRB[" p ", " hpos ", " TP ", " ss ", " rd "]" =>
  (cutReadsOf (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X) LO TS (respellState p)
    TP ss rd).build
local notation "CR[" p ", " hpos ", " TP ", " ss ", " rd "]" =>
  cutReadsOf (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X) LO TS (respellState p)
    TP ss rd
local notation "PZ[" p "]" => (routeDeco X p).prog (respellState p)
local notation "KD[" p ", " hpos ", " tab "]" =>
  wordKinds (routeStripL X) TLab (routeExpr (DFW[p, hpos]).1 tab)

/-- **At a key of the route without rails, of a read cup, a read cap or a strip, the merged value is along one path**
(the premise `hpk` of `routeDen_slots`, Lemma 14.37): the compact value of the key is the join of the runs of
its origin. -/
theorem routeDen_pathKinds {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (TP : TablePieces LO TS) (ss : List CEnd) (rd : ℕ → ℕ → List (ℕ × ℕ)) (tab : List (ℕ × ℕ)) {G : Type} [Group G]
    (dv : ℕ → G) (k : ℕ)
    (hrf : (((OT[p, hpos]).lookup k).getD []).any
      (pieceHasRail (compactProg CRB[p, hpos, TP, ss, rd] PZ[p]) (routeRail X)) = false)
    (hk : (KD[p, hpos, tab]).getD k 0 = 1 ∨ (KD[p, hpos, tab]).getD k 0 = 2 ∨ (KD[p, hpos, tab]).getD k 0 = 3) :
    PathTerm (mergedOracle (compactProg CRB[p, hpos, TP, ss, rd] PZ[p]) dv (routeRail X)
      (compactTurns CRB[p, hpos, TP, ss, rd] (PZ[p]).length) (fun o => ((OT[p, hpos]).lookup o).getD []) k) := by
  rw [mergedOracle_railFree_compact _ _ _ _ _ k hrf]
  refine CutGraph.pathTerm_map _ _ (pathTerm_shiftRefs_nodes _ _ ?_)
  have hcoupon : ∀ v ∈ (respellState p).1.2.2, ∀ l, v.1 = .inl l → (routeTableSide X).NT.listOne l = false :=
    fun v hv l hl => (routeDeco_couponNodes X hT hprobes typed v hv l hl).1
  unfold routeExpr at hk
  rw [wordKinds_mapAddr] at hk
  rcases hk with h1 | h2 | h3
  · obtain ⟨q, hq⟩ := cup_of_wordKinds (routeStripL X) TLab _ k h1
    rw [finalExpr_route X hT hprobes typed hlabels hLC hpos] at hq
    exact cupKey_pathTerm (routeEx X) (routeTableSide X).NT TT hpos TLab CO LO TS (routeRail X) (respellState p) TP ss
      rd joinSels (fun l h => pathTerm_joinSels l h) (CutReads.buildJoins_joinSels _) hcoupon hq
  · obtain ⟨q, hq⟩ := cap_of_wordKinds (routeStripL X) TLab _ k h2
    rw [finalExpr_route X hT hprobes typed hlabels hLC hpos] at hq
    exact capKey_pathTerm (routeEx X) (routeTableSide X).NT TT hpos TLab CO LO TS (routeRail X) (respellState p) TP ss
      rd joinSels (fun l h => pathTerm_joinSels l h) (CutReads.buildJoins_joinSels _) hcoupon hq
  · obtain ⟨l, s, t, hJ, hsl, -⟩ := strip_of_wordKinds (routeStripL X) TLab _ k h3
    have hs := stripAt_of_wordNodeAt (routeStripL X) hsl _ k hJ
    obtain ⟨v, k', r, hlook, hvr, hstrip, hl1, hne, b, hb⟩ :=
      stripAt_origin_route X hT hprobes typed hlabels hLC hpos hs
    obtain ⟨st, len, hseg⟩ := stripAt_passReadSegs (X := routeEx X) (hpos := hpos) (rail := routeRail X) (vi := v)
      (r := r) (routeStripL X) hl1 hne hb r 0 k' s t hstrip
    rw [Nat.zero_add] at hseg
    have horig : originSegs (routeEx X) (routeTableSide X).NT (routeDeco X p) hpos TLab CO (routeRail X)
        (respellState p) (.word v k') = [.run st len false false .one, .run st len true true .one] := by
      simp only [originSegs, hvr]
      rw [hseg]
      rfl
    refine pathTerm_buildKey (routeEx X) (routeTableSide X).NT TT hpos TLab CO LO TS (routeRail X) (respellState p) TP
      ss rd joinSels (fun l h => pathTerm_joinSels l h) (CutReads.buildJoins_joinSels _) hlook fun x hx => ?_
    have hx' : x ∈ originSegs (routeEx X) (routeTableSide X).NT (routeDeco X p) hpos TLab CO (routeRail X)
        (respellState p) (.word v k') := hx
    rw [horig] at hx'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
    rcases hx' with rfl | rfl <;> trivial

variable {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] [Fintype H]
  {TL : LiftedLetters RT (routeRd X).letters H} {A : H → Matrix RT.Reg RT.Reg (routeLetters X).K.K}
  {act : H → RT.Perms → RT.Perms} {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = (routeRd X).readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act (routeRd X).readerCount hreaders τ)

set_option maxHeartbeats 250000 in
/-- **At a read cup of the route without rails the split merged value reads the letter values of the merged value**
(the premise `hcc` of `routeDen_slots` at a read cup, Lemma 14.37), at every assignment of the leaves in the group of
the twisted datum: the cut graph has a solution there (`CutGraphCorrect.sol`), so the two slices of the words of the
cups of the owners read one list of values (`cupMidPalindrome_sol`), moved after the program by
`cupNorm_compact_letterValue`. -/
theorem routeDen_cupPalindrome {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (TP : TablePieces LO TS) {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList (routeTableSide X).NT (routeDeco X p) (routeRail X) LO TS (respellState p) ss)
    (hrd : ReadsList (routeTableSide X).NT (routeDeco X p) (respellState p) rd) (tab : List (ℕ × ℕ))
    (leaf : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (k : ℕ)
    (hrf : (((OT[p, hpos]).lookup k).getD []).any
      (pieceHasRail (compactProg CRB[p, hpos, TP, ss, rd] PZ[p]) (routeRail X)) = false)
    (h1 : (KD[p, hpos, tab]).getD k 0 = 1) :
    PathTerm (normAt (compactProg CRB[p, hpos, TP, ss, rd] PZ[p]).len ((KD[p, hpos, tab]).getD k 0)
        (mergedOracle (compactProg CRB[p, hpos, TP, ss, rd] PZ[p])
          (groupWordValue (CR[p, hpos, TP, ss, rd]).members.1 leaf) (routeRail X)
          (compactTurns CRB[p, hpos, TP, ss, rd] (PZ[p]).length) (fun o => ((OT[p, hpos]).lookup o).getD []) k)) ∧
      (expandM (compactProg CRB[p, hpos, TP, ss, rd] PZ[p])
        (normAt (compactProg CRB[p, hpos, TP, ss, rd] PZ[p]).len ((KD[p, hpos, tab]).getD k 0)
          (mergedOracle (compactProg CRB[p, hpos, TP, ss, rd] PZ[p])
            (groupWordValue (CR[p, hpos, TP, ss, rd]).members.1 leaf) (routeRail X)
            (compactTurns CRB[p, hpos, TP, ss, rd] (PZ[p]).length)
            (fun o => ((OT[p, hpos]).lookup o).getD []) k))).map
          (letterValue (groupWordValue (CR[p, hpos, TP, ss, rd]).members.1 leaf)) =
      (expandM (compactProg CRB[p, hpos, TP, ss, rd] PZ[p])
        (mergedOracle (compactProg CRB[p, hpos, TP, ss, rd] PZ[p])
          (groupWordValue (CR[p, hpos, TP, ss, rd]).members.1 leaf) (routeRail X)
          (compactTurns CRB[p, hpos, TP, ss, rd] (PZ[p]).length)
          (fun o => ((OT[p, hpos]).lookup o).getD []) k)).map
          (letterValue (groupWordValue (CR[p, hpos, TP, ss, rd]).members.1 leaf)) := by
  have hT' := respellState_terminal TT p hT hprobes
  have hB := baseFacts_route X hT hprobes typed hlabels hLC
  have hSF := startsFacts_route X hT hprobes typed hlabels hLC
  have hC := cutGraphCorrect_route X hT hprobes typed hlabels hLC hpos
  have hE := partnersClosed_route X hT hprobes typed hlabels hLC
  have hpr := portsOff_route X hT'
  have hseg : ∀ v < (respellState p).1.2.2.length, ∀ r, (vertexAt (respellState p) v).1 = .inr r →
      ∀ a ∈ r.addresses, ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) a)).length =
        ((respellState p).1.1.word a).length :=
    fun v hv r hr a ha => routeDeco_segs_length X hT hprobes typed hlabels (vertexAt_mem _ hv) hr ha
  have hcoupon : ∀ v ∈ (respellState p).1.2.2, ∀ l, v.1 = .inl l → (routeTableSide X).NT.listOne l = false :=
    fun v hv l hl => (routeDeco_couponNodes X hT hprobes typed v hv l hl).1
  have hk1 := h1
  unfold routeExpr at hk1
  rw [wordKinds_mapAddr] at hk1
  obtain ⟨q, hq⟩ := cup_of_wordKinds (routeStripL X) TLab _ k hk1
  rw [finalExpr_route X hT hprobes typed hlabels hLC hpos] at hq
  have hfree := hrf
  rw [lookup_map_snd] at hfree
  obtain ⟨v, hv, hvals, -⟩ := vals_cutReadsOf_of_sol (TP := TP) hseg hss hrd hC hE hSF.ports hSF.rails hpr leaf
    (hC.sol leaf)
  have hpal := cupMidPalindrome_sol (routeEx X) (routeTableSide X).NT TT _ _ (routeStripL X) hpos TLab CO
    (routeChartL TT) LO TS (routeRail X) (respellState p) hB hC hE hSF.ports hSF.rails hpr hseg TP hss hrd joinSels
    refs_joinSels (fun l h => pathTerm_joinSels l h) (CutReads.buildJoins_joinSels _) hcoupon hq hfree leaf
    ⟨v, hv, hvals⟩
  rw [h1, normAt_cup, mergedOracle_railFree_compact _ _ _ _ _ k hrf]
  exact ⟨pathTerm_cupNorm _ _, cupNorm_compact_letterValue _ _ _ _ hpal⟩

set_option maxHeartbeats 470000 in
/-- **At a key of the route without rails the split merged value has the slots of the value of the instrumented
elimination** (the premise `hsl` of the den bridge at the kinds of the word nodes of the expression of the entry):
`routeDen_slots` with the merged values along one path (`routeDen_pathKinds`) and the palindromes at the read cups
(`routeDen_cupPalindrome`); at a read cap when its split reads the letter values of the merged value (`hcap`). -/
theorem routeDen_slotsKinds {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (TP : TablePieces LO TS) {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList (routeTableSide X).NT (routeDeco X p) (routeRail X) LO TS (respellState p) ss)
    (hrd : ReadsList (routeTableSide X).NT (routeDeco X p) (respellState p) rd) (tab : List (ℕ × ℕ))
    (leaf : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (k : ℕ)
    (hcap : (KD[p, hpos, tab]).getD k 0 = 2 →
      (expandM (compactProg CRB[p, hpos, TP, ss, rd] PZ[p])
        (normAt (compactProg CRB[p, hpos, TP, ss, rd] PZ[p]).len ((KD[p, hpos, tab]).getD k 0)
          (mergedOracle (compactProg CRB[p, hpos, TP, ss, rd] PZ[p])
            (groupWordValue (CR[p, hpos, TP, ss, rd]).members.1 leaf) (routeRail X)
            (compactTurns CRB[p, hpos, TP, ss, rd] (PZ[p]).length)
            (fun o => ((OT[p, hpos]).lookup o).getD []) k))).map
          (letterValue (groupWordValue (CR[p, hpos, TP, ss, rd]).members.1 leaf)) =
      (expandM (compactProg CRB[p, hpos, TP, ss, rd] PZ[p])
        (mergedOracle (compactProg CRB[p, hpos, TP, ss, rd] PZ[p])
          (groupWordValue (CR[p, hpos, TP, ss, rd]).members.1 leaf) (routeRail X)
          (compactTurns CRB[p, hpos, TP, ss, rd] (PZ[p]).length)
          (fun o => ((OT[p, hpos]).lookup o).getD []) k)).map
          (letterValue (groupWordValue (CR[p, hpos, TP, ss, rd]).members.1 leaf)))
    (hrf : (((OT[p, hpos]).lookup k).getD []).any
      (pieceHasRail (compactProg CRB[p, hpos, TP, ss, rd] PZ[p]) (routeRail X)) = false) :
    slotDataM hτ (groupWordValue (CR[p, hpos, TP, ss, rd]).members.1 leaf) PZ[p]
        ((((DFW[p, hpos]).2.2.1.lookup k).getD (.lit [])).map (AccTerm.eval leaf fun _ => 1)) =
      slotDataM hτ (groupWordValue (CR[p, hpos, TP, ss, rd]).members.1 leaf)
        (compactProg CRB[p, hpos, TP, ss, rd] PZ[p])
        (normAt (compactProg CRB[p, hpos, TP, ss, rd] PZ[p]).len ((KD[p, hpos, tab]).getD k 0)
          (mergedOracle (compactProg CRB[p, hpos, TP, ss, rd] PZ[p])
            (groupWordValue (CR[p, hpos, TP, ss, rd]).members.1 leaf) (routeRail X)
            ((CRB[p, hpos, TP, ss, rd]).turns.map fun t => (t.1, t.2.shiftRefs (PZ[p]).length))
            (fun o => ((OT[p, hpos]).lookup o).getD []) k)) :=
  routeDen_slots X hτ hT hprobes typed hlabels hLC hpos TP hss hrd (KD[p, hpos, tab]) leaf k
    (fun hk => routeDen_pathKinds X hT hprobes typed hlabels hLC hpos TP ss rd tab _ k hrf hk)
    (fun hk => hk.elim
      (fun h1 => routeDen_cupPalindrome X hτ hT hprobes typed hlabels hLC hpos TP hss hrd tab leaf k hrf h1)
      fun h2 => ⟨by
        rw [h2, normAt_cap, mergedOracle_railFree_compact _ _ _ _ _ k hrf]
        exact pathTerm_capSegs_refs _, hcap h2⟩)
    hrf

end Route

end CutGraph

end SymPlGH.Record.Direct
