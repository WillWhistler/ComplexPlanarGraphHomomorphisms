module

public import SymPlGH.Even.Direct.TrackRunsProgram
public import SymPlGH.Even.Direct.Cut.CutGraphRouteBase

/-!
# The tables of the tracking elimination of the route as a program

See Lemmas 14.34 and 14.37. At the respelled terminal state of the route, with a bound
covering the cuts of the circles of the respelled state (the count of Lemma 14.23) and a program of the
representative starts whose labels no node starts (`resetLabelStarts`, Lemma 14.34), the program of the tables of the
tracking elimination computes the tables of the tracking elimination of the decorated replay of the route
(`tracksP_route`): the recipe datum of the route has the cuts of the circles of the respelled state as its cuts, and
these lie on the words of the owners.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (sSB)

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

/-- **The program of the tables of the tracking elimination at the route** (Lemmas 14.34 and 14.37):
at a terminal state of the
route under the hypotheses of `routeDeco_laws`, with a bound covering the cuts of the circles of the respelled state
and a program of the representative starts of the respelled state whose labels no node of the decorated replay of the
route starts, the program computes the tables of the tracking elimination of the decorated replay of the route at the
respelled state. -/
theorem tracksP_route {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    {I : OrbitIds (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (routeRail X)}
    (O : OrbitIdPrograms I)
    (stsP : Program (List Unit × MacroState) (List StrandStart) circleInB (listBitEncoding sSB))
    (B : List Unit)
    (hB : (circleCuts (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (routeRail X)
        (respellState p)).length ≤ B.length)
    (hS : stsP.run (B, respellState p) =
      resetLabelStarts (routeTableSide X).NT (fun _ => routeRecipeDatum X p) (respellState p)) :
    (tracksProgram O stsP).run (B, respellState p) = tracksOf (routeTableSide X).NT (routeDeco X p) (respellState p) := by
  have hB0 := baseFacts_route X hT hprobes typed hlabels hLC
  rw [tracksP_run O stsP (routeRail_dual X) (circleTyped_of_segFacts hB0.segs hB0.once) hB
    (fun _ => routeRecipeDatum X p) rfl, hS]
  unfold routeDeco
  rw [tracksOf_derived]

end Route

end CutGraph

end SymPlGH.Record.Direct
