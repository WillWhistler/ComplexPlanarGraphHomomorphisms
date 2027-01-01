module

public import SymPlGH.Even.Direct.Route.RouteLiveBase
public import SymPlGH.Even.Direct.Route.RouteLiveElim
public import SymPlGH.Even.Direct.Route.RouteStartCover

/-!
# The oracle values of the instrumented elimination of the route read live letters

Section 14 (each segment of a word refers to an interval of a ribbon, forward or in reversed dual order, or starts
a fresh letter).

At the respelled state of a terminal state of the route, in the decorated replay of the route, the segments of the
ports of the rows of the nodes spell the ribbons of the ports (`RibbonSegs`), so they carry letters with the labels of
the letters of the ribbons (`routeLiveRows`); the segments of the words of every owner spell its words (`WordsOK`), and
the oracle values of the owner read only segments of its words, the target of a transport having a segment
(`TransportSegs`), so they read letters with the labels of the letters of the words of the owners
(`routeLiveNodes`). These are the labels of live letters (`RouteLiveLabel`), and the elimination keeps them
(`turnsLabelled_decoFinalW`): every oracle value of the instrumented compiled expression of the decorated replay reads
letters with the labels of live letters (`routeDecoFinalW_live`).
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

/-- **The labels of the live letters of the respelled state of the route** (Lemma 14.34): the labels of the
letters of the ribbons of the ports of the nodes and of the words of the owner recipes (`RouteLiveLetter`). -/
def RouteLiveLabel (p : MacroState) (lab : ℕ × ℕ) : Prop := ∃ u : DecoLetter, u.2.1 = lab ∧ RouteLiveLetter X p u

/-- **The segments of the ports of the rows of the respelled state of the route carry live letters** (Lemma 14.34): they
spell the ribbons of the ports (`RibbonSegs`). -/
theorem routeLiveRows {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p) :
    RowLabelled ((routeDeco X p).prog (respellState p)) (RouteLiveLabel X p) ((routeDeco X p).segsOf (respellState p))
      ((respellState p).1.2.2.flatMap (·.2)) := by
  have hL := routeDeco_laws X hT hprobes typed hlabels hLC
  intro e he s hs b u hu
  obtain ⟨v, hv, hev⟩ := List.mem_flatMap.mp he
  rw [ReplayDeco.segsOf_eq] at hs
  obtain ⟨σ, hσ, hσs⟩ := List.mem_map.mp hs
  have hlab : SegsLabelled ((routeDeco X p).prog (respellState p)) (RouteLiveLabel X p)
      ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).addrOf (respellState p) e.1)) :=
    segsLabelled_of_word (hL.ribbons v hv e hev) fun u' hu' => ⟨u', rfl, Or.inl ⟨v, hv, e, hev, true, hu'⟩⟩
  rw [← hσs] at hu
  exact hlab σ hσ b u hu

/-- **The oracle values of the nodes of the respelled state of the route read live letters** (Section 12): a
coupon node has none; the oracle values of an owner read the segments of its words (`refsLabelled_passTurns`,
`refsLabelled_routeTabVOf`), which spell its words (`WordsOK`), the target of a transport having a segment
(`TransportSegs`). -/
theorem routeLiveNodes {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hpos : ∀ a, 0 < (routeRd X).readerCount a) :
    ∀ v ∈ (respellState p).1.2.2, ∀ t ∈ nodeTurnsOf (routeTableSide X).NT (routeDeco X p).progOf
        (routeDeco X p).addrOf (routeDeco X p).raOf (routeDeco X p).cutsAt (routeDeco X p).segsAt
        (cwDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
          (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf)
        (cvDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
          (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf)
        (routeTabVOf hpos (routeEx X) (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).segsAt
          (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
          (stripLetterVal (routeDeco X p).segsAt)) (routeRail X) (respellState p) v,
      RefsLabelled ((routeDeco X p).prog (respellState p)) (RouteLiveLabel X p) t.2 := by
  have hL := routeDeco_laws X hT hprobes typed hlabels hLC
  intro v hv t ht
  rcases hk : v.1 with l | r
  · simp only [nodeTurnsOf, hk] at ht
    exact absurd ht List.not_mem_nil
  · simp only [nodeTurnsOf, hk] at ht
    obtain ⟨vi, hvi, hvv⟩ := List.getElem_of_mem hv
    have hva : CutGraph.vertexAt (respellState p) vi = v := by
      rw [← hvv]
      unfold CutGraph.vertexAt
      rw [List.getD_eq_getElem _ _ hvi]
    have hr : (CutGraph.vertexAt (respellState p) vi).1 = .inr r := by rw [hva, hk]
    have hW := (hL.owners v hv r hk).1
    -- the segments of every word of the owner carry live letters
    have hseg : ∀ w ∈ r.addresses, SegsLabelled ((routeDeco X p).prog (respellState p)) (RouteLiveLabel X p)
        ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) w)) := fun w hw =>
      segsLabelled_of_word (segDecoWord_of_wordsOK _ _ _ _ _ _ _ _ r hW w hw) fun u hu =>
        ⟨u, rfl, Or.inr ⟨vi, r, hr, w, hw, true, hu⟩⟩
    refine refsLabelled_passTurns _ _ _ _ _ _ _ _ _ _ _ r 0 0 [] hseg (fun c hc hl msIn msOut V hV => ?_) t ht
    have hc2 : c.2.2 ∈ r.addresses := (recipeTriples_addresses r c hc).2
    refine refsLabelled_routeTabVOf hpos (routeEx X) (routeDeco X p).progOf (routeDeco X p).addrOf
      (routeDeco X p).segsAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) _ _ _ _ _ _ _ _ _ V hV
      (hseg c.2.2 hc2) fun htl => ?_
    obtain ⟨X', μ, ν, -, hν⟩ := hL.transports v hv r hk c hc htl
    rw [hν]
    exact List.cons_ne_nil _ _

/-- **Every oracle value of the instrumented compiled expression of the decorated replay of the route reads live
letters** (Section 12): the elimination keeps the live letters of the nodes and of the rows
(`turnsLabelled_decoFinalW`, `routeLiveRows`, `routeLiveNodes`). -/
theorem routeDecoFinalW_live {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hpos : ∀ a, 0 < (routeRd X).readerCount a) :
    TurnsLabelled ((routeDeco X p).prog (respellState p)) (RouteLiveLabel X p)
      (decoFinalW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
        (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
        (respellState p)) :=
  turnsLabelled_decoFinalW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
    (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
    (respellState p) (RouteLiveLabel X p) (routeLiveRows X hT hprobes typed hlabels hLC)
    (routeLiveNodes X hT hprobes typed hlabels hLC hpos)

end Route

end SymPlGH.Record.Direct
