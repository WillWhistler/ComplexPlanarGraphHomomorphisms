module

public import SymPlGH.Even.Direct.Route.RouteKeyLabels
public import SymPlGH.Even.Direct.Route.RouteTurnLetters

/-!
# The starts of the reference slots of the merged oracle of the route, at the route

Lemmas 14.34, 14.36 and 14.37, read at the typed datum (Lemma 14.24).

The merged oracle of the route is built from the positions with sharing read off the cut graph of the respelled
terminal state (`routeBuild`), the compressed program of the straight-line program of the keys (`routePc`) with its
address map (`routeTab`), and the table of origins of the keys (`routeOrigins`). There every reference slot off the
rails starts at its start variable with the start reader of its label (`routeStartFacts_route`): the hypotheses of
`routeStartFacts_merged` on the letters of the keys, the pieces of the origins and the names of the letters are
proved at the route (`routeKeyLabels`, `routeOrigins_movedW`, `routeOrigins_live`, `routeTurnLettersNamed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Record.Direct.KeyRuns SymPlGH.Record.Direct.CutGraph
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

/-- **The reads of the cut graph of the route** at its respelled state, for a starts list and read lists. -/
abbrev routeCutReads (p : MacroState) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (TP : TablePieces (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)))
    (ss : List CEnd) (rd : ℕ → ℕ → List (ℕ × ℕ)) : CutReads (routeRd X) :=
  cutReadsOf (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
    (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
    (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (respellState p) TP ss rd

/-- **The positions with sharing of the route**, built off its cut graph. -/
abbrev routeBuild (p : MacroState) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (TP : TablePieces (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)))
    (ss : List CEnd) (rd : ℕ → ℕ → List (ℕ × ℕ)) : SharedPositions (routeRd X) :=
  (routeCutReads X p hpos TP ss rd).build

/-- **The compressed program of the route**, written from the straight-line program of its keys. -/
abbrev routePc (p : MacroState) : DecoProgram :=
  compactDecoW (respellState p) (slpChains (respellState p) (routeKeyWord X p)) (routeRecipeDatum X p).cuts

/-- **The address map of the compressed program of the route.** -/
abbrev routeTab (p : MacroState) : List (ℕ × ℕ) :=
  phiTableW (fun _ => routeRecipeDatum X p) (respellState p) (slpChains (respellState p) (routeKeyWord X p))
    (routeRecipeDatum X p).cuts

/-- **The program of the merged oracle of the route**: the compressed program followed by the standalone nodes of the
positions with sharing. -/
abbrev routeProgR (p : MacroState) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (TP : TablePieces (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)))
    (ss : List CEnd) (rd : ℕ → ℕ → List (ℕ × ℕ)) : DecoProgram :=
  compactProg (routeBuild X p hpos TP ss rd) (routePc X p)

/-- **The positions with sharing of the route built off its cut graph hold the compact form of the instrumented
elimination of its decorated replay** (Lemmas 14.34 and 14.37): at the respelled terminal state of
the route with its shapes,
for a starts list and read lists agreeing with the state. -/
theorem routeBuild_shared {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hs : routeShapes X p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (TP : TablePieces (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)))
    {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList (routeTableSide X).NT (routeDeco X p) (routeRail X) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (respellState p) ss)
    (hrd : ReadsList (routeTableSide X).NT (routeDeco X p) (respellState p) rd) (sm : Fin (routeRd X).letters → Bool) :
    PositionsSharedAt (routeRail X) sm ((routeDeco X p).prog (respellState p))
      (decoFinalW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
        (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
        (respellState p)) (routeStripL X)
      (inputsOf (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
        (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
        (respellState p))
      (routeBuild X p hpos TP ss rd) := by
  have hB := baseFacts_route X hT hprobes typed hlabels hLC
  have hSF := startsFacts_route X hT hprobes typed hlabels hLC
  have hseg : ∀ v < (respellState p).1.2.2.length, ∀ r, (vertexAt (respellState p) v).1 = .inr r →
      ∀ a ∈ r.addresses, ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) a)).length =
        ((respellState p).1.1.word a).length :=
    fun _ _ _ hr _ ha => (recipeWords_route X hT hprobes typed hlabels hLC hr ha).1
  exact positionsSharedAt_cutOf hseg hss hrd (cutGraphCorrect_route X hT hprobes typed hlabels hLC hpos)
    (partnersClosed_route X hT hprobes typed hlabels hLC) hSF.ports hSF.rails hSF.off
    (routeCut_endLetter_rail X hT hprobes) (keys_fst_route X hT hprobes typed hlabels hLC hpos)
    (carried_snd_route X hT hprobes typed hlabels hLC hpos)
    (routeCut_carriedOff hT hprobes hB.segs hSF.ports hSF.rails typed hs (routeEx X) (routeTable X (routeTyping X))
      hpos (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
    (fun _ _ _ _ h => stripAt_origin_route X hT hprobes typed hlabels hLC hpos h) sm

end Route

end SymPlGH.Record.Direct
