module

public import SymPlGH.Even.Direct.Elim.ElimTabOK
public import SymPlGH.Even.Direct.RouteStrip.RouteStripPositions
public import SymPlGH.Even.Direct.Route.RouteFarWords
public import SymPlGH.Even.Direct.NodesLiveRoute

/-!
# The values at the tables of the elimination of the route

Lemma 14.37.

At the respelled terminal state of the route the coupon nodes of the decorated replay are occurrences, so the keys of
every node are distinct word nodes (`stripsOK_nodes_of`). When the oracle values of every node have references of at
most one letter, so do the values at the tables of the instrumented elimination of the decorated replay
(`routeTabOK_decoFinalW`): the premise of the lifts followed by the values of the elimination
(`routeSelLiftsFollow_valueW`).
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

/-- **The values at the tables of the elimination of the route have references of at most one letter**
(Lemmas 14.34 and 14.37): at the respelled state of a terminal state of the route, when the oracle
values of every node of the
decorated replay do. -/
theorem routeTabOK_decoFinalW {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (hturns : ∀ v ∈ (respellState p).1.2.2,
      ∀ t ∈ nodeTurnsOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
        (routeDeco X p).cutsAt (routeDeco X p).segsAt
        (cwDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
          (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf)
        (cvDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
          (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf)
        (routeTabVOf hpos (routeEx X) (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).segsAt
          (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
          (stripLetterVal (routeDeco X p).segsAt)) (routeRail X) (respellState p) v,
        OneLetterRefs ((routeDeco X p).prog (respellState p)) t.2) :
    TabOK ((routeDeco X p).prog (respellState p))
      (decoFinalW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
        (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
        (respellState p)) := by
  unfold decoFinalW
  refine tabOK_finalW _ _ _ _ _ _ _ _ _ _ _ _ (respellState p) fun v hv => ⟨?_, fun t ht _ => hturns v hv t ht⟩
  exact (stripsOK_nodes_of (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
    (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
    (fun _ => false) (respellState p) (fun _ _ => True) (routeDeco_coupon X hT)
    (fun _ _ _ _ _ _ _ hs => absurd hs (by simp)) v hv).1

end Route

end SymPlGH.Record.Direct
