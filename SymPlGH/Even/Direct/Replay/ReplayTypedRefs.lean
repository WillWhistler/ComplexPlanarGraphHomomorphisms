module

public import SymPlGH.Even.Direct.Route.RouteFamValues
public import SymPlGH.Even.Direct.TD.TDOracleSplit

/-!
# The oracle table of the replay of the route typed at the lifts of the replay

Lemmas 14.34 and 14.37, at the typed datum of
Lemmas 14.24 and 14.37. At the respelled terminal state of the route every node of the
decorated replay is in order for the typing (`elimInv_routeNodes`, the owners by `elimInv_routeOwners`), so every value
of the compiled state is typed at the lifts of the turn coordinates of its word node from the root lift, its members
read at leaves at the twists of their occurrences (`typedSelLM_decoNodesFinal`). An oracle table whose values, read at
the values of its members, are the oracle values of the compiled state is therefore typed at the lifts of the replay
(`routeReplay_typedRefs`, the hypothesis `hTyped` of `compatZ_routeTD` and its route forms).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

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
  pairValue hτ.act hτ.mul (CRT[p, hpos, TP, ss, rd]).build.words
    (liftLeaf TLr code (EvenProg.outPC TLr (routeEx X) WSF[p, hpos, TP, ss, rd, S]) (routeExpr WF[p, hpos] PHI[p, S]) y)

set_option quotPrecheck false in
local notation "LFR[" hτ ", " p ", " hpos ", " TP ", " ss ", " rd ", " S ", " code ", " y "]" =>
  fun j => (⟨(liftLeaf TLr code (EvenProg.outPC TLr (routeEx X) WSF[p, hpos, TP, ss, rd, S])
      (routeExpr WF[p, hpos] PHI[p, S]) y j).1,
    (liftLeaf TLr code (EvenProg.outPC TLr (routeEx X) WSF[p, hpos, TP, ss, rd, S])
      (routeExpr WF[p, hpos] PHI[p, S]) y j).2⟩ :
    (routeTDatum X).Perms ⋊[actHom hτ.act hτ.mul] Equiv.Perm (ClassVariant D DL DR C))

/-- **The oracle table of the replay of the route is typed at the lifts of the replay** (Lemmas 14.24 and 14.37; the
hypothesis `hTyped` of `compatZ_routeTD`): when the table `Tm` read at the values `pvO` of its members is the oracle of
the compiled state read at leaves whose twists are those of their occurrences from the root lift and at any frames,
every value of `Tm` with its members at `pvO` is typed, the decorations at `pv`, at the lifts of the turn coordinates
of its word node, at the start readers of the labels of the compiled state (`typedSelLM_decoNodesFinal`). -/
theorem routeReplay_typedRefs {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hshp : routeShapes X p)
    (hcups : CupsOffAt (routeRail X) p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {A : Equiv.Perm (ClassVariant D DL DR C) → Matrix (routeTDatum X).Reg (routeTDatum X).Reg (routeLetters X).K.K}
    {act : Equiv.Perm (ClassVariant D DL DR C) → (routeTDatum X).Perms → (routeTDatum X).Perms}
    {hreaders : ∀ l a, (routeTDatum X).readerCount ((TLr).lo l a) = (routeRd X).readerCount a}
    {τ : Equiv.Perm (ClassVariant D DL DR C) → Equiv.Perm (Σ s, Fin ((routeTDatum X).slots s))}
    (hτ : SlotTwist TLr A act (routeRd X).readerCount hreaders τ)
    (pv pvO : ℕ → (routeTDatum X).Perms ⋊[actHom hτ.act hτ.mul] Equiv.Perm (ClassVariant D DL DR C))
    (a₀ : ℕ × ℕ → Fin (routeRd X).letters) (Tm : List (ℕ × DecoSel (routeRd X) ℕ))
    (leaf fr : ℕ → (routeTDatum X).Perms ⋊[actHom hτ.act hτ.mul] Equiv.Perm (ClassVariant D DL DR C))
    (hTm : ∀ k, ((Tm.lookup k).getD (.lit [])).map pvO =
      nodeO leaf fr (decoFinalW (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X)
        (respellState p)) k)
    (hlt : ∀ j, (leaf j).right = liftLeafTwist TLr (EvenProg.outPC TLr (routeEx X) (routeDecoWords X p))
      (compressReplayC (routeEx X) (routeTableSide X).NT TT (routeDeco X p).progOf (routeDeco X p).addrOf
        (routeDeco X p).raOf (decoCapOf (routeTableSide X).NT (routeDeco X p)) (respellState p)) j) :
    TypedRefsLM TLr (routeEx X).letterOf hτ pv pvO ((routeDeco X p).prog (respellState p))
      (routeStart TLr (routeEx X) (routeDecoWords X p) (routeDecoFinal X hpos p).1.1 (routeDecoFinal X hpos p).2 a₀)
      Tm (slotLiftsC TLr (routeEx X) (routeDecoWords X p) (routeTurnCoords X p)
        (EvenProg.outPC TLr (routeEx X) (routeDecoWords X p)) 1
        (compressReplayC (routeEx X) (routeTableSide X).NT TT (routeDeco X p).progOf (routeDeco X p).addrOf
          (routeDeco X p).raOf (decoCapOf (routeTableSide X).NT (routeDeco X p)) (respellState p)))
      (compressReplayC (routeEx X) (routeTableSide X).NT TT (routeDeco X p).progOf (routeDeco X p).addrOf
        (routeDeco X p).raOf (decoCapOf (routeTableSide X).NT (routeDeco X p)) (respellState p)) := by
  have hfin := routeDecoFinal_fst_decoFinalW X hT hprobes typed hlabels hLC hpos
  have hcr : (routeDecoFinal X hpos p).1.1 =
      compressReplayC (routeEx X) (routeTableSide X).NT TT (routeDeco X p).progOf (routeDeco X p).addrOf
        (routeDeco X p).raOf (decoCapOf (routeTableSide X).NT (routeDeco X p)) (respellState p) := by
    rw [hfin]
    exact finalW_fst _ _ _ _ _ _ _ _ _ _ _ _ _
  have hmate : ∀ x, (TLr).σ ((routeEx X).letterOf (dualLetter x)) = ((TLr).σ ((routeEx X).letterOf x))⁻¹ :=
    routeTL_mate X
  have hown := elimInv_routeOwners X hT hprobes typed hlabels hLC hshp hcups hpos TLr
    (routeStart TLr (routeEx X) (routeDecoWords X p) (routeDecoFinal X hpos p).1.1 (routeDecoFinal X hpos p).2 a₀)
    (fun h => (pv h).right) hmate (routeTL_dual X) (routeTL_rail X)
    (fun s b => routeTL_strand X s b)
    (fun M hM => routeLifted_σ_bankLetter X (routeTyping X) _ _ hM false)
  have hI := elimInv_routeNodes X hT hprobes typed hlabels hLC hshp hpos TLr (routeTurnCoords X p) _ _ hmate
    (routeTL_dual X) (routeDecoNodes_portsNodup X hT hprobes hpos) (routeDeco_slotsAt X hT hprobes TLr) hown
  have hall := typedSelLM_decoNodesFinal (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO
    (routeRail X) (routeDecoNodeMarks X p) (routeDecoFlags X p) TLr hτ pv (routeTurnCoords X p) a₀ (respellState p)
    (respellState_terminal TT p hT hprobes) (routeDeco_laws X hT hprobes typed hlabels hLC).passage hmate
    (routeDeco_segLetters X p) (derivedDeco_empty _ _ _) (fun s hs => (hI s hs).1)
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
    (leafM := leaf) (frM := fr) fun j => by rw [hlt j, ← hcr]
  intro off _ σ hσ
  have hv := hTm off
  rw [hσ, Option.getD_some] at hv
  unfold nodeO at hv
  cases hk : ((decoFinalW (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X)
      (respellState p)).2.2.1.lookup off) with
  | none =>
      rw [hk, Option.getD_none] at hv
      rw [hv]
      trivial
  | some t =>
      rw [hk, Option.getD_some] at hv
      have hmem := CutGraph.mem_of_lookup_eq hk
      rw [← hfin] at hmem
      have h := hall (off, t) hmem
      rw [hv, ← hcr]
      exact h

end Route

end SymPlGH.Record.Direct
