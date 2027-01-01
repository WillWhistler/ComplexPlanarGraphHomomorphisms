module

public import SymPlGH.Even.Direct.Route.RouteFamRoute
public import SymPlGH.Even.Direct.Elim.ElimValueDeco
public import SymPlGH.Even.Direct.Route.RouteValueMarks
public import SymPlGH.Even.Direct.Route.RouteMergedFollow
public import SymPlGH.Even.Direct.SlotDataTyped
public import SymPlGH.Even.Direct.Route.RouteTabTurns
public import SymPlGH.Even.Direct.Route.RouteFinalFlags
public import SymPlGH.Even.Direct.Route.RouteOwnerWrap

/-!
# The values of the elimination and the compact values of the walk of the route are typed

Lemmas 14.34 and 14.37, at the typed datum of Lemma 14.24.

At the respelled terminal state of the route every node of the decorated replay is in order for the typing at the
start readers of the labels of the compiled state (`elimInv_routeNodes`, the owners by `elimInv_routeOwners`), the
labels of its typing starts are distinct (`routeTypingMarks_fst_nodup`) and its compiled state is the instrumented
elimination (`routeDecoFinal_fst_decoFinalW`). So every value of the elimination is typed at the lifts of the turn
coordinates of the expression of the walk (`routeFam_hWT`, from `typedSelM_decoNodesFinal_moved`). At a key without
rails the merged value has the slot data of the value of the elimination (`routeFam_hslotsF`, from
`mergedSlotData_railFree_moved`) and both follow the lifts (`routeMergedFollow_railFree`, `routeSelLiftsFollow_valueW`),
so the compact value is typed (`routeFam_hcompT`, from `typedSelM_of_slotData_eq`). With the tables of the elimination
referencing one letter at a time (`routeTabOK_route`) the merged values of the walk of the route are typed
(`routeFam_typedMerged_full`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

/-- **Two tables with the same keys have no value at the same keys.** -/
theorem lookup_none_of_fst_eq {β γ : Type} : ∀ {l : List (ℕ × β)} {l' : List (ℕ × γ)},
    l.map Prod.fst = l'.map Prod.fst → ∀ a, l.lookup a = none → l'.lookup a = none
  | [], [], _, _, _ => rfl
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | x :: l, x' :: l', h, a, ha => by
      simp only [List.map_cons, List.cons.injEq] at h
      by_cases hx : a = x.1
      · simp [List.lookup, hx] at ha
      · have hb : (a == x.1) = false := beq_false_of_ne hx
        have hb' : (a == x'.1) = false := beq_false_of_ne (h.1 ▸ hx)
        simp only [List.lookup, hb] at ha
        simp only [List.lookup, hb']
        exact lookup_none_of_fst_eq h.2 a ha

section Route

open SymPlGH.CopyPartition SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Record.Direct.KeyRuns SymPlGH.Record.Direct.CutGraph

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false in
local notation "TT" => routeTable X (routeTyping X)

set_option quotPrecheck false in
local notation "LO" => (routeTableSide X).NT.listOne

set_option quotPrecheck false in
local notation "TS" => letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)

set_option quotPrecheck false in
local notation "TLab" => (routeTable X (routeTyping X)).transportLabel

set_option quotPrecheck false in
local notation "CO" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel

set_option quotPrecheck false in
local notation "CRT[" p ", " hpos ", " TP ", " ss ", " rd "]" =>
  cutReadsOf (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
    (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
    (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
    (respellState p) TP ss rd

set_option quotPrecheck false in
local notation "PCW[" p ", " S "]" =>
  compactDecoW (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts

set_option quotPrecheck false in
local notation "PHI[" p ", " S "]" =>
  phiTableW (fun _ => routeRecipeDatum X p) (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts

set_option quotPrecheck false in
local notation "WF[" p ", " hpos "]" =>
  (decoFinalW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
    (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
    (respellState p)).1

set_option quotPrecheck false in
local notation "PF[" p ", " hpos ", " TP ", " ss ", " rd ", " S "]" =>
  compactProg (CRT[p, hpos, TP, ss, rd]).build PCW[p, S]

set_option quotPrecheck false in
local notation "WSF[" p ", " hpos ", " TP ", " ss ", " rd ", " S "]" =>
  eraseDecorated (compactProg (CRT[p, hpos, TP, ss, rd]).build PCW[p, S])

set_option quotPrecheck false in
local notation "TLr" => routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))

set_option quotPrecheck false in
local notation "QR" => railTyped (ClassVariant D DL DR C) (routeKeyData X (routeTyping X)).names (routeRail X)

set_option quotPrecheck false in
local notation "DD[" p "]" => routeDeco X p

set_option quotPrecheck false in
local notation "RP[" p "]" => respellState p

set_option quotPrecheck false in
local notation "PVR[" hτ ", " p ", " hpos ", " TP ", " ss ", " rd ", " S ", " code ", " y "]" =>
  pairValue (hτ).act (hτ).mul (CRT[p, hpos, TP, ss, rd]).build.words
    (liftLeaf TLr code (EvenProg.outPC TLr (routeEx X) WSF[p, hpos, TP, ss, rd, S]) (routeExpr WF[p, hpos] PHI[p, S]) y)

set_option quotPrecheck false in
local notation "LFR[" hτ ", " p ", " hpos ", " TP ", " ss ", " rd ", " S ", " code ", " y "]" =>
  fun j => (⟨(liftLeaf TLr code (EvenProg.outPC TLr (routeEx X) WSF[p, hpos, TP, ss, rd, S])
      (routeExpr WF[p, hpos] PHI[p, S]) y j).1,
    (liftLeaf TLr code (EvenProg.outPC TLr (routeEx X) WSF[p, hpos, TP, ss, rd, S])
      (routeExpr WF[p, hpos] PHI[p, S]) y j).2⟩ :
    (routeTDatum X).Perms ⋊[actHom (hτ).act (hτ).mul] Equiv.Perm (ClassVariant D DL DR C))

/-- **At every key without rails of the merged table of the route the merged value has the slot data of the value of
the instrumented elimination** (Lemmas 14.34 and 14.37): `mergedSlotData_railFree_moved` at the respelled terminal
state; a key without a value of the elimination has no compact value either, the keys being those of the tracking
elimination. -/
theorem routeFam_hslotsF {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S) (TP : TablePieces LO TS)
    {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList (routeTableSide X).NT (routeDeco X p) (routeRail X) LO TS (respellState p) ss)
    (hrd : ReadsList (routeTableSide X).NT (routeDeco X p) (respellState p) rd)
    {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] [Fintype H]
    {TL : LiftedLetters RT (routeRd X).letters H} {A : H → Matrix RT.Reg RT.Reg (routeLetters X).K.K}
    {act : H → RT.Perms → RT.Perms} {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = (routeRd X).readerCount a}
    {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act (routeRd X).readerCount hreaders τ)
    (leaf : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) :
    ∀ off, (routeMovedOrigins X p hpos S off).any
        (pieceHasRail (compactProg (CRT[p, hpos, TP, ss, rd]).build PCW[p, S]) (routeRail X)) = false →
      slotDataM hτ (groupWordValue (CRT[p, hpos, TP, ss, rd]).members.1 leaf)
          (compactProg (CRT[p, hpos, TP, ss, rd]).build PCW[p, S])
          (mergedOracle (compactProg (CRT[p, hpos, TP, ss, rd]).build PCW[p, S])
            (groupWordValue (CRT[p, hpos, TP, ss, rd]).members.1 leaf) (routeRail X)
            (compactTurns (CRT[p, hpos, TP, ss, rd]).build PCW[p, S].length) (routeMovedOrigins X p hpos S) off) =
        slotDataM hτ (groupWordValue (CRT[p, hpos, TP, ss, rd]).members.1 leaf)
          ((routeDeco X p).prog (respellState p))
          ((((decoFinalW (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X)
            (respellState p)).2.2.1.lookup off).getD (.lit [])).map (AccTerm.eval leaf (fun _ => 1))) := by
  intro off hrf
  have hT' := respellState_terminal TT p hT hprobes
  have hB := baseFacts_route X hT hprobes typed hlabels hLC
  have hSF := startsFacts_route X hT hprobes typed hlabels hLC
  have hkeys := keys_fst_route X hT hprobes typed hlabels hLC hpos
  have hseg : ∀ v < (respellState p).1.2.2.length, ∀ r, (vertexAt (respellState p) v).1 = .inr r →
      ∀ a ∈ r.addresses, ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) a)).length =
        ((respellState p).1.1.word a).length :=
    fun v hv r hr a ha => routeDeco_segs_length X hT hprobes typed hlabels (vertexAt_mem _ hv) hr ha
  rcases hk : (decoFinalW (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X)
      (respellState p)).2.2.1.lookup off with _ | σ
  · have hK := lookup_none_of_fst_eq hkeys off hk
    have hm : mergedOracle (compactProg (CRT[p, hpos, TP, ss, rd]).build PCW[p, S])
        (groupWordValue (CRT[p, hpos, TP, ss, rd]).members.1 leaf) (routeRail X)
        (compactTurns (CRT[p, hpos, TP, ss, rd]).build PCW[p, S].length) (routeMovedOrigins X p hpos S) off =
        .lit [] := by
      simp only [mergedOracle, mergeKey, hrf, Bool.false_eq_true, ↓reduceIte]
      rw [lookup_compactTurns, lookup_build_turns, lookup_keys_cutReadsOf X hpos TP ss rd off, hK]
      rfl
    rw [hm]
    rfl
  · exact mergedSlotData_railFree_moved (routeEx X) (routeTableSide X).NT TT _ _ (routeStripL X) hpos TLab CO
      (routeChartL TT) LO TS (routeRail X) (respellState p) hτ hB
      (cutGraphCorrect_route X hT hprobes typed hlabels hLC hpos) (partnersClosed_route X hT hprobes typed hlabels hLC)
      hSF.ports hSF.rails (portsOff_route X hT') hseg (routeCut_endLetter_rail X hT hprobes)
      (routeCut_endLetter_off X hT hprobes) hkeys TP hss hrd (Pc := PCW[p, S]) (ψ := phiOf PHI[p, S])
      (routeMovedOrigins_eq X p hpos S off) (routeKeys_movedFits X hT hprobes typed hlabels hLC hpos hS off) hk hrf
      leaf

/-- **Every value of the instrumented elimination of the route is typed at the lifts of the turn coordinates of the
expression of the walk** (Lemma 14.37; the premise `hWT` of `routeFam_typedMerged_route`): the closure typing
of the nodes of the decorated replay (`typedSelM_decoNodesFinal_moved`) at the start readers of the walk. -/
theorem routeFam_hWT_all {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hshp : routeShapes X p)
    (hcups : CupsOffAt (routeRail X) p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S) (TP : TablePieces LO TS)
    (ss : List CEnd) (rd : ℕ → ℕ → List (ℕ × ℕ))
    {A : Equiv.Perm (ClassVariant D DL DR C) → Matrix (routeTDatum X).Reg (routeTDatum X).Reg (routeLetters X).K.K}
    {act : Equiv.Perm (ClassVariant D DL DR C) → (routeTDatum X).Perms → (routeTDatum X).Perms}
    {hreaders : ∀ l a, (routeTDatum X).readerCount ((TLr).lo l a) = (routeRd X).readerCount a}
    {τ : Equiv.Perm (ClassVariant D DL DR C) → Equiv.Perm (Σ s, Fin ((routeTDatum X).slots s))}
    (hτ : SlotTwist TLr A act (routeRd X).readerCount hreaders τ)
    {d : ℕ} (code : (routeTDatum X).Perms ↪ Fin d) (y : List (Fin d)) :
    ∀ off,
      TypedSelM hτ (pairValue hτ.act hτ.mul (CRT[p, hpos, TP, ss, rd]).build.words
          (liftLeaf TLr code (EvenProg.outPC TLr (routeEx X) WSF[p, hpos, TP, ss, rd, S])
            (routeExpr WF[p, hpos] PHI[p, S]) y)) (routeEx X).letterOf ((routeDeco X p).prog (respellState p))
        (routeStart TLr (routeEx X) WSF[p, hpos, TP, ss, rd, S] (routeExpr WF[p, hpos] PHI[p, S])
          (routeFamMarks X p, []) (labelDefault (routeEx X) PF[p, hpos, TP, ss, rd, S]))
        ((((decoFinalW (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X)
          (respellState p)).2.2.1.lookup off).getD (.lit [])).map (AccTerm.eval (fun j =>
            (⟨(liftLeaf TLr code (EvenProg.outPC TLr (routeEx X) WSF[p, hpos, TP, ss, rd, S])
                (routeExpr WF[p, hpos] PHI[p, S]) y j).1,
              (liftLeaf TLr code (EvenProg.outPC TLr (routeEx X) WSF[p, hpos, TP, ss, rd, S])
                (routeExpr WF[p, hpos] PHI[p, S]) y j).2⟩ :
              (routeTDatum X).Perms ⋊[actHom hτ.act hτ.mul] Equiv.Perm (ClassVariant D DL DR C))) fun _ => 1))
        ((slotLiftsC TLr (routeEx X) WSF[p, hpos, TP, ss, rd, S]
          (turnCoords (routeEx X) (routeLetterCup X) WSF[p, hpos, TP, ss, rd, S])
          (EvenProg.outPC TLr (routeEx X) WSF[p, hpos, TP, ss, rd, S]) 1
          (routeExpr WF[p, hpos] PHI[p, S])).getD off []) := by
  intro off
  have hmate : ∀ x, (TLr).σ ((routeEx X).letterOf (dualLetter x)) = ((TLr).σ ((routeEx X).letterOf x))⁻¹ :=
    routeTL_mate X
  have hown := elimInv_routeOwners X hT hprobes typed hlabels hLC hshp hcups hpos TLr
    (routeStart TLr (routeEx X) (routeDecoWords X p) (routeDecoFinal X hpos p).1.1 (routeDecoFinal X hpos p).2
      (labelDefault (routeEx X) PF[p, hpos, TP, ss, rd, S]))
    (fun h => (PVR[hτ, p, hpos, TP, ss, rd, S, code, y] h).right) hmate (routeTL_dual X) (routeTL_rail X)
    (fun s b => routeTL_strand X s b)
    (fun M hM => routeLifted_σ_bankLetter X (routeTyping X) _ _ hM false)
  have hI := elimInv_routeNodes X hT hprobes typed hlabels hLC hshp hpos TLr (routeTurnCoords X p) _ _ hmate
    (routeTL_dual X) (routeDecoNodes_portsNodup X hT hprobes hpos) (routeDeco_slotsAt X hT hprobes TLr) hown
  exact typedSelM_decoNodesFinal_moved (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X)
    (routeDecoNodeMarks X p) (routeDecoFlags X p) TLr hτ PVR[hτ, p, hpos, TP, ss, rd, S, code, y] (routeTurnCoords X p)
    (labelDefault (routeEx X) PF[p, hpos, TP, ss, rd, S]) (respellState p) (respellState_terminal TT p hT hprobes)
    (routeDeco_laws X hT hprobes typed hlabels hLC).passage hmate (routeDeco_segLetters X p)
    (derivedDeco_empty _ _ _) (fun s hs => (hI s hs).1)
    (routeTypingMarks_fst_nodup X hT hprobes typed hlabels hLC hshp
      (nodePortsDeco (routeDeco X p).addrOf (routeDeco X p).segsAt (routeDeco X p).memOf (routeDecoFlags X p))
        (nodeTurnsOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
          (routeDeco X p).cutsAt (routeDeco X p).segsAt
          (cwDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
            (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf)
          (cvDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
            (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf)
          (routeTabVOf hpos (routeEx X) (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).segsAt TLab CO
            (stripLetterVal (routeDeco X p).segsAt)) (routeRail X))
        (nodeCarriedOf (routeEx X) (routeTableSide X).NT TT (routeDeco X p).progOf
          (routeDeco X p).addrOf (routeDeco X p).raOf (routeDeco X p).cutsAt (routeDeco X p).segsAt
          (cwDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
            (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf)
          (cvDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
            (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf)
          ((routeDeco X p).resetFlags (routeTableSide X).NT)))
    (routeDecoFinal_fst_decoFinalW X hT hprobes typed hlabels hLC hpos) (mk := (routeFamMarks X p, []))
    (routeTypingMarks_fst_eq X p hpos
      (nodePortsDeco (routeDeco X p).addrOf (routeDeco X p).segsAt (routeDeco X p).memOf (routeDecoFlags X p))
      (fun _ _ => [])
      (nodeTurnsOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
        (routeDeco X p).cutsAt (routeDeco X p).segsAt
        (cwDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
          (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf)
        (cvDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
          (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf)
        (routeTabVOf hpos (routeEx X) (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).segsAt TLab CO
          (stripLetterVal (routeDeco X p).segsAt)) (routeRail X)) (fun _ _ => [])
      (nodeCarriedOf (routeEx X) (routeTableSide X).NT TT (routeDeco X p).progOf
        (routeDeco X p).addrOf (routeDeco X p).raOf (routeDeco X p).cutsAt (routeDeco X p).segsAt
        (cwDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
          (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf)
        (cvDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
          (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf)
        ((routeDeco X p).resetFlags (routeTableSide X).NT)) (fun _ _ => []))
    (turnCoords (routeEx X) (routeLetterCup X) WSF[p, hpos, TP, ss, rd, S])
    (fun e he => turnCoords_mapAddr (routeEx X) (routeLetterCup X) e he)
    (routeFinal_portsMoved X hT hprobes typed hlabels hLC hpos hS (CRT[p, hpos, TP, ss, rd]).build)
    LFR[hτ, p, hpos, TP, ss, rd, S, code, y]
    (fun j => liftLeaf_snd TLr code _ _ y j) off

/-- **The premise `hWT` of `routeFam_typedMerged_route`**: `routeFam_hWT_all` at the keys with a rail. -/
theorem routeFam_hWT {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hshp : routeShapes X p)
    (hcups : CupsOffAt (routeRail X) p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S) (TP : TablePieces LO TS)
    (ss : List CEnd) (rd : ℕ → ℕ → List (ℕ × ℕ))
    {A : Equiv.Perm (ClassVariant D DL DR C) → Matrix (routeTDatum X).Reg (routeTDatum X).Reg (routeLetters X).K.K}
    {act : Equiv.Perm (ClassVariant D DL DR C) → (routeTDatum X).Perms → (routeTDatum X).Perms}
    {hreaders : ∀ l a, (routeTDatum X).readerCount ((TLr).lo l a) = (routeRd X).readerCount a}
    {τ : Equiv.Perm (ClassVariant D DL DR C) → Equiv.Perm (Σ s, Fin ((routeTDatum X).slots s))}
    (hτ : SlotTwist TLr A act (routeRd X).readerCount hreaders τ)
    {d : ℕ} (code : (routeTDatum X).Perms ↪ Fin d) (y : List (Fin d)) :
    ∀ off < nWord (routeExpr WF[p, hpos] PHI[p, S]),
      (routeMovedOrigins X p hpos S off).any (pieceHasRail PF[p, hpos, TP, ss, rd, S] (routeRail X)) = true →
      TypedSelM hτ (pairValue hτ.act hτ.mul (CRT[p, hpos, TP, ss, rd]).build.words
          (liftLeaf TLr code (EvenProg.outPC TLr (routeEx X) WSF[p, hpos, TP, ss, rd, S])
            (routeExpr WF[p, hpos] PHI[p, S]) y)) (routeEx X).letterOf ((routeDeco X p).prog (respellState p))
        (routeStart TLr (routeEx X) WSF[p, hpos, TP, ss, rd, S] (routeExpr WF[p, hpos] PHI[p, S])
          (routeFamMarks X p, []) (labelDefault (routeEx X) PF[p, hpos, TP, ss, rd, S]))
        ((((decoFinalW (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X)
          (respellState p)).2.2.1.lookup off).getD (.lit [])).map (AccTerm.eval (fun j =>
            (⟨(liftLeaf TLr code (EvenProg.outPC TLr (routeEx X) WSF[p, hpos, TP, ss, rd, S])
                (routeExpr WF[p, hpos] PHI[p, S]) y j).1,
              (liftLeaf TLr code (EvenProg.outPC TLr (routeEx X) WSF[p, hpos, TP, ss, rd, S])
                (routeExpr WF[p, hpos] PHI[p, S]) y j).2⟩ :
              (routeTDatum X).Perms ⋊[actHom hτ.act hτ.mul] Equiv.Perm (ClassVariant D DL DR C))) fun _ => 1))
        ((slotLiftsC TLr (routeEx X) WSF[p, hpos, TP, ss, rd, S]
          (turnCoords (routeEx X) (routeLetterCup X) WSF[p, hpos, TP, ss, rd, S])
          (EvenProg.outPC TLr (routeEx X) WSF[p, hpos, TP, ss, rd, S]) 1
          (routeExpr WF[p, hpos] PHI[p, S])).getD off []) :=
  fun off _ _ => routeFam_hWT_all X hT hprobes typed hlabels hLC hshp hcups hpos hS TP ss rd hτ code y off

/-- **At every key without rails the compact value of the walk of the route is typed** (Lemma 14.37; the
premise `hcompT` of `routeFam_typedMerged_route`): it has the slot data of the value of the elimination
(`routeFam_hslotsF`), both follow the lifts of the turn coordinates (`routeMergedFollow_railFree`,
`routeSelLiftsFollow_valueW`), and the value of the elimination is typed (`routeFam_hWT`). -/
theorem routeFam_hcompT {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hshp : routeShapes X p)
    (hcaps : PureCapsAt (routeRail X) p) (hcups : CupsOffAt (routeRail X) p)
    (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S) (TP : TablePieces LO TS)
    {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList (routeTableSide X).NT (routeDeco X p) (routeRail X) LO TS (respellState p) ss)
    (hrd : ReadsList (routeTableSide X).NT (routeDeco X p) (respellState p) rd)
    {A : Equiv.Perm (ClassVariant D DL DR C) → Matrix (routeTDatum X).Reg (routeTDatum X).Reg (routeLetters X).K.K}
    {act : Equiv.Perm (ClassVariant D DL DR C) → (routeTDatum X).Perms → (routeTDatum X).Perms}
    {hreaders : ∀ l a, (routeTDatum X).readerCount ((TLr).lo l a) = (routeRd X).readerCount a}
    {τ : Equiv.Perm (ClassVariant D DL DR C) → Equiv.Perm (Σ s, Fin ((routeTDatum X).slots s))}
    (hτ : SlotTwist TLr A act (routeRd X).readerCount hreaders τ)
    {tl : Letter → Equiv.Perm (ClassVariant D DL DR C) → Letter} {loT : Letter → Fin (routeTDatum X).letters}
    (hdual : ∀ x l, tl (dualLetter x) ((TLr).σ ((routeEx X).letterOf x) * l) = dualLetter (tl x l))
    (hlo : ∀ x l, loT (tl x l) = (TLr).lo l ((routeEx X).letterOf x))
    (hsd : ∀ y, (routeTDatum X).letterSort (loT (dualLetter y)) = (routeTDatum X).letterSort (loT y))
    {d : ℕ} (code : (routeTDatum X).Perms ↪ Fin d) (y : List (Fin d))
    {E : Σ u v, OExpr (routeRd X).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (routeEx X) WSF[p, hpos, TP, ss, rd, S] (routeExpr WF[p, hpos] PHI[p, S]) = some (E, ps)) :
    ∀ off < nWord (routeExpr WF[p, hpos] PHI[p, S]),
      (routeMovedOrigins X p hpos S off).any (pieceHasRail PF[p, hpos, TP, ss, rd, S] (routeRail X)) = false →
      TypedSelM hτ (pairValue hτ.act hτ.mul (CRT[p, hpos, TP, ss, rd]).build.words
          (liftLeaf TLr code (EvenProg.outPC TLr (routeEx X) WSF[p, hpos, TP, ss, rd, S])
            (routeExpr WF[p, hpos] PHI[p, S]) y)) (routeEx X).letterOf PF[p, hpos, TP, ss, rd, S]
        (routeStart TLr (routeEx X) WSF[p, hpos, TP, ss, rd, S] (routeExpr WF[p, hpos] PHI[p, S])
          (routeFamMarks X p, []) (labelDefault (routeEx X) PF[p, hpos, TP, ss, rd, S]))
        ((((compactTurns (CRT[p, hpos, TP, ss, rd]).build PCW[p, S].length).lookup off).getD (.lit [])).map
          (pairValue hτ.act hτ.mul (CRT[p, hpos, TP, ss, rd]).build.words
            (liftLeaf TLr code (EvenProg.outPC TLr (routeEx X) WSF[p, hpos, TP, ss, rd, S])
              (routeExpr WF[p, hpos] PHI[p, S]) y)))
        ((slotLiftsC TLr (routeEx X) WSF[p, hpos, TP, ss, rd, S]
          (turnCoords (routeEx X) (routeLetterCup X) WSF[p, hpos, TP, ss, rd, S])
          (EvenProg.outPC TLr (routeEx X) WSF[p, hpos, TP, ss, rd, S]) 1
          (routeExpr WF[p, hpos] PHI[p, S])).getD off []) := by
  intro off hoff hfree
  have hmate : ∀ x, (TLr).σ ((routeEx X).letterOf (dualLetter x)) = ((TLr).σ ((routeEx X).letterOf x))⁻¹ :=
    routeTL_mate X
  have hslF := routeFam_hslotsF X hT hprobes typed hlabels hLC hpos hS TP hss hrd hτ
    LFR[hτ, p, hpos, TP, ss, rd, S, code, y]
  have hm : mergedOracle PF[p, hpos, TP, ss, rd, S] PVR[hτ, p, hpos, TP, ss, rd, S, code, y] (routeRail X)
      (compactTurns (CRT[p, hpos, TP, ss, rd]).build PCW[p, S].length) (routeMovedOrigins X p hpos S) off =
      (((compactTurns (CRT[p, hpos, TP, ss, rd]).build PCW[p, S].length).lookup off).getD (.lit [])).map
        PVR[hτ, p, hpos, TP, ss, rd, S, code, y] := by
    simp [mergedOracle, mergeKey, hfree]
  have hfM := routeMergedFollow_railFree X hT hprobes typed hlabels hLC hpos hS TP ss rd hτ
    PVR[hτ, p, hpos, TP, ss, rd, S, code, y] (AccTerm.eval LFR[hτ, p, hpos, TP, ss, rd, S, code, y] fun _ => 1)
    (routeMovedOrigins X p hpos S) hE (fun o _ hf => hslF o hf) off hoff hfree
  have hsl :=
    (congrArg (slotDataM hτ PVR[hτ, p, hpos, TP, ss, rd, S, code, y] PF[p, hpos, TP, ss, rd, S]) hm).symm.trans
      (hslF off hfree)
  exact typedSelM_of_slotData_eq hτ PVR[hτ, p, hpos, TP, ss, rd, S, code, y] hpos hlo hmate hdual hsd _ hsl
    (by rw [← hm]; exact hfM)
    (routeSelLiftsFollow_valueW X hT hprobes typed hlabels hLC hpos hS (CRT[p, hpos, TP, ss, rd]).build _
      (routeTabOK_route X hT hprobes typed hlabels hLC hpos) hE TLr 1 off hoff)
    (routeFam_hWT_all X hT hprobes typed hlabels hLC hshp hcups hpos hS TP ss rd hτ code y off)

/-- **The merged values of the walk of the route are typed** (Lemmas 14.34 and 14.37):
`routeFam_typedMerged_route` with the typing of the values of the elimination (`routeFam_hWT`), of the compact values
at the keys without rails (`routeFam_hcompT`) and the tables of the elimination (`routeTabOK_route`). -/
theorem routeFam_typedMerged_full {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hshp : routeShapes X p)
    (hcaps : PureCapsAt (routeRail X) p) (hcups : CupsOffAt (routeRail X) p)
    (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S) (TP : TablePieces LO TS)
    {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList (routeTableSide X).NT (routeDeco X p) (routeRail X) LO TS (respellState p) ss)
    (hrd : ReadsList (routeTableSide X).NT (routeDeco X p) (respellState p) rd)
    {A : Equiv.Perm (ClassVariant D DL DR C) → Matrix (routeTDatum X).Reg (routeTDatum X).Reg (routeLetters X).K.K}
    {act : Equiv.Perm (ClassVariant D DL DR C) → (routeTDatum X).Perms → (routeTDatum X).Perms}
    {hreaders : ∀ l a, (routeTDatum X).readerCount ((TLr).lo l a) = (routeRd X).readerCount a}
    {τ : Equiv.Perm (ClassVariant D DL DR C) → Equiv.Perm (Σ s, Fin ((routeTDatum X).slots s))}
    (hτ : SlotTwist TLr A act (routeRd X).readerCount hreaders τ)
    {tl : Letter → Equiv.Perm (ClassVariant D DL DR C) → Letter} {loT : Letter → Fin (routeTDatum X).letters}
    (hdual : ∀ x l, tl (dualLetter x) ((TLr).σ ((routeEx X).letterOf x) * l) = dualLetter (tl x l))
    (hlo : ∀ x l, loT (tl x l) = (TLr).lo l ((routeEx X).letterOf x))
    (hsd : ∀ y, (routeTDatum X).letterSort (loT (dualLetter y)) = (routeTDatum X).letterSort (loT y))
    {d : ℕ} (code : (routeTDatum X).Perms ↪ Fin d) (y : List (Fin d))
    {E : Σ u v, OExpr (routeRd X).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (routeEx X) WSF[p, hpos, TP, ss, rd, S] (routeExpr WF[p, hpos] PHI[p, S]) = some (E, ps)) :
    RouteTypedMerged TLr hτ (pairValue hτ.act hτ.mul (CRT[p, hpos, TP, ss, rd]).build.words
        (liftLeaf TLr code (EvenProg.outPC TLr (routeEx X) WSF[p, hpos, TP, ss, rd, S])
          (routeExpr WF[p, hpos] PHI[p, S]) y))
      (routeEx X) WSF[p, hpos, TP, ss, rd, S] (routeExpr WF[p, hpos] PHI[p, S]) (routeFamMarks X p, [])
      (labelDefault (routeEx X) PF[p, hpos, TP, ss, rd, S]) (CRT[p, hpos, TP, ss, rd]).build PCW[p, S]
      (turnCoords (routeEx X) (routeLetterCup X) WSF[p, hpos, TP, ss, rd, S]) (routeRail X)
      (routeMovedOrigins X p hpos S) (routeMovedInputs X p hpos S) :=
  routeFam_typedMerged_route X hT hprobes typed hlabels hLC hshp hcaps hcups hpos hS TP hss hrd hτ hdual hlo hsd code y
    hE (routeFam_hcompT X hT hprobes typed hlabels hLC hshp hcaps hcups hpos hS TP hss hrd hτ hdual hlo hsd code y hE)
    (routeFam_hWT X hT hprobes typed hlabels hLC hshp hcups hpos hS TP ss rd hτ code y)
    (routeTabOK_route X hT hprobes typed hlabels hLC hpos)

end Route

end SymPlGH.Record.Direct
