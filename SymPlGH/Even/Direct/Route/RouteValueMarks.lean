module

public import SymPlGH.Even.Direct.Route.RouteStartFacts
public import SymPlGH.Even.Direct.MarksTrack

/-!
# The variable starts of the compiled state of the route

See Lemma 14.34.

No vertex of the decorated replay of the route starts a strand at a turn slot (`routeTypingNodeMarks_turns`). So the
variable starts of the compiled state with the typing starts are the typing starts of its vertices at their variable
offsets in the tracking elimination (`CutGraph.finalM_marks_finalKt`), whatever the members of the ports, the values
of the word nodes and the carried positions of the nodes (`routeTypingMarks_fst_eq`): the start readers of the labels
of the elimination are those of the walk of the route.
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

/-- **No vertex of the decorated replay of the route starts a strand at a turn slot**: its typing starts are at
variables. -/
theorem routeTypingNodeMarks_turns (p : MacroState) (v : MacroVertex) :
    (decoTypingNodeMarks (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) (respellState p) v).2 =
      [] := by
  unfold decoTypingNodeMarks typingMarks
  exact nodeMarksOfF_turns _ _ _ _ _ _ _ _ _ _

/-- **The variable starts of the compiled state of the route do not depend on the data of its
nodes** (Lemma 14.34): with the typing starts, whatever the members of the ports, the values of the
word nodes and the carried
positions of the nodes, they are the typing starts of the vertices at their variable offsets in the tracking
elimination. -/
theorem routeTypingMarks_fst_eq (p : MacroState) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (nodePorts nodePorts' : MacroState → MacroVertex → List (List AccTerm))
    (nodeTurns nodeTurns' : MacroState → MacroVertex → List (ℕ × DecoSel (routeRd X) AccTerm))
    (nodeCarried nodeCarried' : MacroState → MacroVertex → List (AccTerm × (ℕ × ℕ × Bool) × ℕ)) :
    (routeTypingMarks X p nodePorts nodeTurns nodeCarried).1 =
      (routeTypingMarks X p nodePorts' nodeTurns' nodeCarried').1 := by
  unfold routeTypingMarks
  rw [CutGraph.finalM_marks_finalKt (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p)
      hpos (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X) nodePorts
      nodeTurns nodeCarried _ (respellState p) fun v _ => routeTypingNodeMarks_turns X p v,
    CutGraph.finalM_marks_finalKt (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p)
      hpos (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
      nodePorts' nodeTurns' nodeCarried' _ (respellState p) fun v _ => routeTypingNodeMarks_turns X p v]

end Route

end SymPlGH.Record.Direct
