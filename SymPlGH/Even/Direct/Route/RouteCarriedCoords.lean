module

public import SymPlGH.Even.Direct.Route.RouteCutCarriedOff
public import SymPlGH.Even.Direct.Cut.CutGraphRouteBase
public import SymPlGH.Even.Direct.SharedCarriedLayout

/-!
# The carried positions with sharing of the route have the coordinates of the compiled state

Lemmas 14.34, 14.36 and 14.37. At the respelled terminal state of the route, every carried entry of
the oracle elimination is off the rails (`carriedOff_decoFinalW`, from `routeCut_carriedOffAt` and the one list of
carried positions of the two eliminations, `carried_snd_route`), so positions with sharing of the compiled state have
the coordinates of its carried entries, in order (`positions_carried_coords_route`, the fifth clause of
`PositionsSharedAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.TwoSorted FieldReaderCycle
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

variable {X}

section Facts

variable {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
  (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
  (hSeg : SegFacts (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (respellState p))
  (hF : PortFacts (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (respellState p))

variable (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X)) (hs : routeShapes X p)

include hT hprobes hSeg hF typed hs in
/-- **Every carried entry of the oracle elimination of the route is off the rails** (Lemmas 14.34 and 14.37): the
oracle and the tracking elimination have one list of carried positions (`carried_snd_route`), all off the rails
(`routeCut_carriedOffAt`). -/
theorem carriedOff_decoFinalW
    (hpos : ∀ a, 0 < ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).readerCount a)
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p) :
    ∀ e ∈ (decoFinalW ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) (routeTableSide X).NT
        (routeTable X (routeTyping X)) (routeDeco X p) hpos (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
        (respellState p)).2.2.2, carriedOffAt (routeRail X) ((routeDeco X p).prog (respellState p)) e.2 = true := by
  intro e he
  have hmem : e.2 ∈ (decoFinalW ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) (routeTableSide X).NT
      (routeTable X (routeTyping X)) (routeDeco X p) hpos (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
      (respellState p)).2.2.2.map Prod.snd := List.mem_map_of_mem he
  rw [carried_snd_route X hT hprobes typed hlabels hLC hpos] at hmem
  obtain ⟨c, hc, hce⟩ := List.mem_map.mp hmem
  rw [← hce]
  exact routeCut_carriedOffAt hT hprobes hSeg hF typed hs _ _ hpos _ _ c hc

end Facts

end Route

end CutGraph

end SymPlGH.Record.Direct
