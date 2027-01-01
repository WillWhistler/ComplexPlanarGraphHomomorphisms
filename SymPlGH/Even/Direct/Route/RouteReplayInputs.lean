module

public import SymPlGH.Even.Direct.Route.RouteCutRails
public import SymPlGH.Even.Direct.Replay.ReplayElimRows
public import SymPlGH.Even.Direct.TerminalPassages
public import SymPlGH.Even.Direct.PositionsFarSizes
public import SymPlGH.Even.Direct.DerivedWords
public import SymPlGH.Even.Direct.Route.RouteIslandLeaves

/-!
# The drawing facts of the anchoring at the respelled terminal state of the route

Section 14 (the elimination), Sections 12 and 14.

The anchoring of the compiled replay at the lifts asks facts of the drawing and of the program: the drawing is well
formed with opposite ends, its letters are old and labelled, its label components hold, the program of the decorated
replay holds the words of the ribbons at their addresses (`derived_ribbonWords`), and the elimination of as many steps
as ribbons empties every row. At the respelled terminal state of the route these hold (`routeReplay_drawingFacts`): the
respelled state is terminal (`respellState_terminal`) and has the facts of its segments (`route_seg_facts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-- **The program of the derived decorated replay holds the words of the ribbons at their addresses** (Lemma 14.34),
when the replay of the starts reproduces the ribbons. -/
theorem derived_ribbonWords (dd : MacroState → RecipeDatum) {p : MacroState} (h : p.StartsHistory) :
    ∀ e ∈ p.1.ribbonNames, wrapperAddr p e < (derivedProg dd p).length ∧
      (eraseDecorated (derivedProg dd p)).word (wrapperAddr p e) = macroWord p.1 e := fun e he =>
  ⟨wrapperAddr_lt_derivedProg dd p e, by
    rw [← compressWords_word (derivedProg dd) wrapperAddr p (fun s _ => wrapperAddr_lt_derivedProg dd p s.1)
      (wrapperAddr_lt_derivedProg dd p e)]
    exact words_wrapperAddr dd h he⟩

section Route

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The drawing facts of the anchoring at the respelled terminal state of the route** (Section 14): the respelled
drawing is well formed with opposite ends, the program of the decorated replay holds the words of its ribbons, its
label components hold, its letters are old and labelled, and the elimination of as many steps as ribbons empties every
row whatever the expressions of the nodes. -/
theorem routeReplay_drawingFacts {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p) :
    (respellState p).1.WellFormed ∧ (respellState p).1.OppositeEnds ∧
      (∀ e ∈ (respellState p).1.ribbonNames,
        (routeDeco X p).addrOf (respellState p) e < ((routeDeco X p).progOf (respellState p)).length ∧
          (eraseDecorated ((routeDeco X p).progOf (respellState p))).word
            ((routeDeco X p).addrOf (respellState p) e) = macroWord (respellState p).1 e) ∧
      LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
        (letterSrcAt (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (respellState p) ∧
      (∀ y ∈ drawingPositions (respellState p).1, OldPlace (routeTable X (routeTyping X)) (respellState p) y) ∧
      (∀ y ∈ drawingPositions (respellState p).1, (positionLabel (respellState p) y).isSome) ∧
      ∀ expr : MacroVertex → CExpr ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K)).signature,
        ∀ x ∈ eliminate ((routeDeco X p).progOf (respellState p)).length ((routeDeco X p).addrOf (respellState p))
          (respellState p).1.ribbonNames.length (drawingNodes (respellState p).1 expr), x.1 = [] := by
  have hT' := respellState_terminal (routeTable X (routeTyping X)) p hT hprobes
  have hF := route_seg_facts X hT hprobes typed hlabels
  exact ⟨hF.wf, hT'.opposite, derived_ribbonWords (fun _ => routeRecipeDatum X p) hF.history,
    respellState_labelComponents (routeTable X (routeTyping X)) _ _ p hT.wellFormed hLC,
    oldPlace_terminal (routeTable X (routeTyping X)) hT', positionLabel_isSome hF,
    fun expr => rows_eliminate_terminal (routeTable X (routeTyping X)) (respellState p) hT' _ _ expr⟩

end Route

end SymPlGH.Record.Direct
