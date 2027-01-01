module

public import SymPlGH.Even.Direct.Route.RouteStartsRoute

/-!
# The letters of the nodes of the runs of the merged oracle of the route

Section 14 (each segment of a word refers to an interval of a ribbon, forward or in reversed dual order; the
standalone nodes of the positions with sharing placed after the program), Lemma 14.37 (every island strip reads the
two runs of one node).

The program of the merged oracle of the route is the compressed program followed by the standalone nodes of the
positions with sharing, which read their own words there (`decoWordAt_append_shiftRefs`). So every letter of the node
of the slice of a run, placed after the compressed program, carries the name and the label of a letter node of the
decorated replay (`routeRunNode_named`, from `runNode_letterNodes`); in particular so does every letter of the node
read by an island strip (`routeRunEntry_named`).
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

/-- **Every letter of the node of the slice of a run in the program of the merged oracle of the route carries the
name and the label of a letter node of the decorated replay** (Lemma 14.34): the node is a standalone node of the
positions with sharing, placed after the compressed program, and every letter read there is a letter of a letter node
of the decorated replay with its label, up to the dual (`runNode_letterNodes`). -/
theorem routeRunNode_named {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (TP : TablePieces (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)))
    {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList (routeTableSide X).NT (routeDeco X p) (routeRail X) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (respellState p) ss)
    (hrd : ReadsList (routeTableSide X).NT (routeDeco X p) (respellState p) rd)
    {s n : ℕ} {rev dual : Bool} {g : AccTerm}
    (hg : ReadSeg.run s n rev dual g ∈ (routeCutReads X p hpos TP ss rd).segs) :
    ∀ d ∈ (routeProgR X p hpos TP ss rd).word (runNode ((routeCutReads X p hpos TP ss rd).runEntry (s, n)).1
        ((routeCutReads X p hpos TP ss rd).runEntry (s, n)).2.1 rev dual + (routePc X p).length),
      ∃ o, DecoNode.letter ((d.1.1, o), d.2.1) ∈ (routeDeco X p).prog (respellState p) := by
  have hB := baseFacts_route X hT hprobes typed hlabels hLC
  have hSF := startsFacts_route X hT hprobes typed hlabels hLC
  have hseg : ∀ v < (respellState p).1.2.2.length, ∀ r, (vertexAt (respellState p) v).1 = .inr r →
      ∀ a ∈ r.addresses, ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) a)).length =
        ((respellState p).1.1.word a).length :=
    fun _ _ _ hr _ ha => (recipeWords_route X hT hprobes typed hlabels hLC hr ha).1
  intro d hd
  have hd' : d ∈ decoWordAt ((routePc X p) ++ (routeBuild X p hpos TP ss rd).extra.shiftRefs (routePc X p).length)
      (runNode ((routeCutReads X p hpos TP ss rd).runEntry (s, n)).1
        ((routeCutReads X p hpos TP ss rd).runEntry (s, n)).2.1 rev dual + (routePc X p).length) true := hd
  rw [decoWordAt_append_shiftRefs] at hd'
  obtain ⟨⟨⟨a, o⟩, lab⟩, hq, h1, h2⟩ := runNode_letterNodes _ _ _ _ _ _ hpos _ _ _ _ _ _ _ hB
    (cutGraphCorrect_route X hT hprobes typed hlabels hLC hpos) (partnersClosed_route X hT hprobes typed hlabels hLC)
    hSF.ports hSF.rails hSF.off hseg TP hss hrd _ true ⟨s, n, rev, dual, g, hg, rfl⟩ d hd'
  have e1 : d.1.1 = a := by
    rcases h1 with h | h <;> rw [h]
  refine ⟨o, ?_⟩
  rw [e1, h2]
  exact hq

/-- **Every letter of the node read forward by a run carries the name and the label of a letter node of the decorated
replay** (Lemma 14.37): the node of an island strip, the entry of its run placed after the compressed program. -/
theorem routeRunEntry_named {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (TP : TablePieces (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)))
    {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList (routeTableSide X).NT (routeDeco X p) (routeRail X) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (respellState p) ss)
    (hrd : ReadsList (routeTableSide X).NT (routeDeco X p) (respellState p) rd)
    {s n : ℕ} {g : AccTerm} (hg : ReadSeg.run s n false false g ∈ (routeCutReads X p hpos TP ss rd).segs) :
    ∀ d ∈ (routeProgR X p hpos TP ss rd).word (((routeCutReads X p hpos TP ss rd).runEntry (s, n)).1 +
        (routePc X p).length),
      ∃ o, DecoNode.letter ((d.1.1, o), d.2.1) ∈ (routeDeco X p).prog (respellState p) := by
  have h := routeRunNode_named X hT hprobes typed hlabels hLC hpos TP hss hrd hg
  rwa [show ∀ a b : ℕ, runNode a b false false = a from fun _ _ => rfl] at h

end Route

end SymPlGH.Record.Direct
