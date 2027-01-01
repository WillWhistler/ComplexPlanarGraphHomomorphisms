module

public import SymPlGH.Even.Direct.Cut.CutGraphBaseFinal
public import SymPlGH.Even.Direct.RouteStrip.RouteStripPositions

/-!
# The final nodes of the route read the values

See Section 12.

At the respelled terminal state of the route the facts read by the starting nodes hold (`baseFacts_route`): the facts
of the terminal segments and of the coupons of the respelled state, its tables continuing every letter at most once,
the laws of the recipe datum of the route, and its island strips with the mirror table sources (`routeDeco_src`). So
the final nodes of the oracle and of the tracking elimination of the route have one list of keys and one list of
carried positions (`keys_fst_route`, `carried_snd_route`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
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

/-- **The coupons of the owners of a typed terminal state of the route** (Lemma 14.34): the occurrences
are those of the typing and carry no position, the island strips and leaves are of list `1`. -/
theorem couponFacts_route {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X)) :
    CouponFacts (routeTableSide X).NT.listOne
      ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table)
      (routeTableSide X).NT
      ((routeCouponsAt X (routeTyping X)).routeCarries (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K))
      (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
      (routeChartL (routeTable X (routeTyping X))) p := by
  obtain ⟨typedNT, labelsNT⟩ := (routeCouponsAt X (routeTyping X)).routeCoreTyped_of_routeTyped
    (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) hT.oldNodes typed rfl rfl
    (fun _ h => routeTyping_listOne X h) (routeKeyData_decoders X)
  exact
    { listOneEq := rfl
      fresh := (routeCouponsAt X (routeTyping X)).routeCoreNodeTables_freshFlags (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) _ _
      inFlagsEq := (routeCouponsAt X (routeTyping X)).routeCoreNodeTables_inFlags (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) _ _
      occ := occ_of_typed _ _ _ _ (fun l => l ∈ (routeTable X (routeTyping X)).oldLabels ∨
          l ∈ (routeKeyData X (routeTyping X)).extraLabels)
        typedNT labelsNT ((routeCouponsAt X (routeTyping X)).routeCarries_occOf (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K) (routeDatum_rangeSection X (routeTyping X))
          (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
          (routeTableSide X).table)
      heads := FreshPiecesAt.heads (freshPiecesAt_of_shaped _ typed.2.2.2) _
      lasts := lastPieces_of_shaped typed.2.2.2 }

/-- **The facts of the respelled terminal state of the route read by its starting nodes** (Lemma 14.34),
under the hypotheses of `routeDeco_laws`. -/
theorem baseFacts_route {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p) :
    BaseFacts ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) (routeTableSide X).NT
      ((routeCouponsAt X (routeTyping X)).routeCarries (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K))
      (chainTableSrc (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (respellState p))
      (routeStripL X) (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
      (routeChartL (routeTable X (routeTyping X))) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
      (routeRail X) (respellState p) := by
  have hT' := respellState_terminal (routeTable X (routeTyping X)) p hT hprobes
  have hOnce := tablesOnce_of_shaped (routeTable X (routeTyping X))
    (routeTypes (routeTable X (routeTyping X)) (routeKeyData X (routeTyping X)).couponType
      (routeKeyData X (routeTyping X)).extraTypes) (routeTableSide X).NT.listOne typed.2.2.2
    (routeCoreNodup X (routeTyping X))
  exact
    { segs := segFacts_respell _ _ (routeTable X (routeTyping X)) hT hprobes hlabels typed.2.2.1
        (tablesContinue_of_shaped (routeTable X (routeTyping X))
          (routeTypes (routeTable X (routeTyping X)) (routeKeyData X (routeTyping X)).couponType
            (routeKeyData X (routeTyping X)).extraTypes) _ typed.2.2.2 (routeCoreNodup X (routeTyping X)))
      opp := hT'.opposite
      coupons := couponFacts_respell _ _ _ _ hT.wellFormed.recipes (couponFacts_route X hT typed)
      once := respellState_tablesOnce _ _ p hT.wellFormed.recipes hOnce
      ports := ports_nodup_of_opposite _ hT'.wellFormed hT'.opposite
      laws := (routeRecipeDatum_laws X hT hprobes typed hlabels hLC).recipes
      stripKind := fun _ _ _ h => decide_eq_true h
      stripSrc := routeDeco_src X hT hprobes typed hlabels }

/-- **The oracle and the tracking elimination of the route have one list of keys** (Lemma 14.34), at the respelled
terminal state, under the hypotheses of `routeDeco_laws`. -/
theorem keys_fst_route {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hpos : ∀ a, 0 < ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).readerCount a) :
    (decoFinalW ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) (routeTableSide X).NT
        (routeTable X (routeTyping X)) (routeDeco X p) hpos (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
        (respellState p)).2.2.1.map Prod.fst =
      (finalKt ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) (routeTableSide X).NT
        (routeTable X (routeTyping X)) (routeDeco X p) hpos (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
        (respellState p)).2.2.1.map Prod.fst :=
  keys_fst_terminal _ _ _ _ _ _ hpos _ _ _ _ _ _ _ (baseFacts_route X hT hprobes typed hlabels hLC)
    (routeDeco_laws X hT hprobes typed hlabels hLC).passage

/-- **The oracle and the tracking elimination of the route have one list of carried positions**
(Lemmas 14.34 and 14.36), at the
respelled terminal state, under the hypotheses of `routeDeco_laws`. -/
theorem carried_snd_route {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hpos : ∀ a, 0 < ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).readerCount a) :
    (decoFinalW ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) (routeTableSide X).NT
        (routeTable X (routeTyping X)) (routeDeco X p) hpos (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
        (respellState p)).2.2.2.map Prod.snd =
      (finalKt ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) (routeTableSide X).NT
        (routeTable X (routeTyping X)) (routeDeco X p) hpos (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
        (respellState p)).2.2.2.1.map Prod.snd :=
  carried_snd_terminal _ _ _ _ _ _ hpos _ _ _ _ _ _ _ (baseFacts_route X hT hprobes typed hlabels hLC)
    (routeDeco_laws X hT hprobes typed hlabels hLC).passage

end Route

end CutGraph

end SymPlGH.Record.Direct
