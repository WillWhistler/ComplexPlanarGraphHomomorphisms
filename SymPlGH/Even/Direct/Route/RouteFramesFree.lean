module

public import SymPlGH.Even.Direct.TerminalMemFrames
public import SymPlGH.Even.Direct.Route.RouteDeco
public import SymPlGH.Even.Direct.NodesLiveRoute

/-!
# The compiled table of the route is free of frames

At the respelled terminal state of the route the members of the decorated replay carry only entering frames of their
node that are not reset runs (`memFramesEnter_route`, from `memFramesEnter_terminal` at the segment and coupon facts of
the respelled state). With the passage law of the decorated replay, the compiled table of the route is free of frames,
so its oracle does not depend on the values of the frames (`nodeO_routeFinal_frames`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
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

/-- **The members of the decorated replay of the route carry only entering frames of their node that are not reset
runs**, at the respelled terminal state. -/
theorem memFramesEnter_route {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p) :
    ∀ v ∈ (respellState p).1.2.2, MemFramesEnter (routeTableSide X).NT (routeDeco X p) (respellState p) v := by
  set Tb := routeTable X (routeTyping X)
  set H := routeCouponsAt X (routeTyping X)
  set f := rangeSection (routeLetters X).K
  set conj := starRingEnd (routeLetters X).K.K
  have wf := hT.wellFormed
  obtain ⟨typedNT, labelsNT⟩ := H.routeCoreTyped_of_routeTyped f conj hT.oldNodes typed rfl rfl
    (fun _ h => routeTyping_listOne X h) (routeKeyData_decoders X)
  have hC : CouponFacts (routeTableSide X).NT.listOne
      ((routeDatumAt X (routeTyping X)).routeExpansion f conj (routeRail X) (routeTableSide X).table)
      (routeTableSide X).NT (H.routeCarries f conj) Tb.transportLabel (routeCoreOf Tb Tb.islandLabel)
      (routeChartL Tb) p :=
    { listOneEq := rfl
      fresh := H.routeCoreNodeTables_freshFlags f conj _ _
      inFlagsEq := H.routeCoreNodeTables_inFlags f conj _ _
      occ := occ_of_typed _ _ _ _ (fun l => l ∈ Tb.oldLabels ∨ l ∈ (routeKeyData X (routeTyping X)).extraLabels)
        typedNT labelsNT (H.routeCarries_occOf f conj (routeDatum_rangeSection X (routeTyping X)) Tb.transportLabel
          (routeCoreOf Tb Tb.islandLabel) (routeRail X) (routeTableSide X).table)
      heads := FreshPiecesAt.heads (freshPiecesAt_of_shaped _ typed.2.2.2) _
      lasts := lastPieces_of_shaped typed.2.2.2 }
  have hF := segFacts_respell (routeTableSide X).NT.listOne _ Tb hT hprobes hlabels typed.2.2.1
    (tablesContinue_of_shaped Tb (routeTypes Tb (routeKeyData X (routeTyping X)).couponType
      (routeKeyData X (routeTyping X)).extraTypes) (routeTableSide X).NT.listOne typed.2.2.2
      (routeCoreNodup X (routeTyping X)))
  have hports : ((respellState p).1.2.2.flatMap Prod.snd).Nodup := by
    rw [respellState_ports p wf.recipes]
    exact ports_nodup_of_opposite p.1 wf hT.opposite
  exact memFramesEnter_terminal (rail := routeRail X) hF _ _
    (couponFacts_respell (routeTableSide X).NT.listOne _ (routeTableSide X).NT _ wf.recipes hC) hports

/-- **The oracle of the compiled state of the route does not depend on the values of the frames**, at the respelled
terminal state. -/
theorem nodeO_routeFinal_frames {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hpos : ∀ a, 0 < (routeRd X).readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind)
    {G : Type} [Group G] (leaf fr fr' : ℕ → G) (k : ℕ) :
    nodeO leaf fr (finalW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p).progOf
      (routeDeco X p).addrOf (routeDeco X p).raOf (decoCapOf (routeTableSide X).NT (routeDeco X p))
      (routeDeco X p).segsOf (routeDeco X p).entOf (decoNodePorts (routeTableSide X).NT (routeDeco X p))
      (decoNodeTurns (routeTableSide X).NT (routeDeco X p) (routeTabVOf hpos (routeEx X) (routeDeco X p).progOf
        (routeDeco X p).addrOf (routeDeco X p).segsAt transportLabel coreOf (stripLetterVal (routeDeco X p).segsAt))
        (routeRail X))
      (decoNodeCarried (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p))
      (respellState p)) k =
    nodeO leaf fr' (finalW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p).progOf
      (routeDeco X p).addrOf (routeDeco X p).raOf (decoCapOf (routeTableSide X).NT (routeDeco X p))
      (routeDeco X p).segsOf (routeDeco X p).entOf (decoNodePorts (routeTableSide X).NT (routeDeco X p))
      (decoNodeTurns (routeTableSide X).NT (routeDeco X p) (routeTabVOf hpos (routeEx X) (routeDeco X p).progOf
        (routeDeco X p).addrOf (routeDeco X p).segsAt transportLabel coreOf (stripLetterVal (routeDeco X p).segsAt))
        (routeRail X))
      (decoNodeCarried (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p))
      (respellState p)) k :=
  nodeO_decoFinal_frames (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
    transportLabel coreOf (routeRail X) (respellState p)
    (respellState_terminal (routeTable X (routeTyping X)) p hT hprobes)
    (routeDeco_laws X hT hprobes typed hlabels hLC).passage (memFramesEnter_route X hT hprobes typed hlabels)
    leaf fr fr' k

end Route

end SymPlGH.Record.Direct
