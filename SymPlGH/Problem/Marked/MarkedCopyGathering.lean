module

public import SymPlGH.Problem.Ordered.OrderedCopyGathering
public import SymPlGH.Problem.Marked.MarkedBoundarySeamAssembly
public import SymPlGH.Problem.TwoSorted.TwoSortedOrderedDegrees
public import PlanarHom.RegularBipartiteMultiGraphMatching

/-!
# Gather an actual marked terminal interval

All selected ports have one shore. Identifying them transfers
their complete mark lists to the one retained port. Every old
private vertex and incident edge stays in the graph.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ResidueBoundaryGadget

open PlanarHom PlanarHom.MultiGraph
open SymPlGH.TwoSorted.TwinPhaseCompletionData (boundaryVertexDegree)
open scoped Classical BigOperators

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {u : Fin (a+(b+1)) → Bool} (G : ResidueBoundaryGadget R u)

/-- The colour word after gathering. -/
def copyGatherWord (u : Fin (a+(b+1)) → Bool) (side : Bool) : Fin (a+1) → Bool :=
  Fin.append (u ∘ Fin.castAdd (b+1)) (fun _ => side)

/-- The vertices before gathering. -/
abbrev CopyGatherInputVertex := Fin (a+(b+1)) ⊕ G.PrivateVertex

/-- The vertices after gathering. -/
abbrev CopyGatherVertex := Fin (a+1) ⊕ G.PrivateVertex

/-- The graph with ordered ports before gathering. -/
abbrev copyGatherInputGraph := graphWithOrderedPorts G.input.graph G.ports

/-- The gathered graph. -/
def markedCopyGatherGraph : MultiGraph G.CopyGatherVertex G.OldEdge :=
  copyGatherGraph G.copyGatherInputGraph

/-- The left rows of a vertex before gathering. -/
def copyGatherInputLeftRows (v : G.CopyGatherInputVertex) : List (Fin P.leftFields.length) :=
  Sum.elim G.input.leftMarks (fun _ => []) (orderedPortVertexEquiv G.ports v)

/-- The right rows of a vertex before gathering. -/
def copyGatherInputRightRows (v : G.CopyGatherInputVertex) : List (Fin P.rightFields.length) :=
  Sum.elim (fun _ => []) G.input.rightMarks (orderedPortVertexEquiv G.ports v)

def gatherWords {M : Type}
    (rows : G.CopyGatherInputVertex → List M) : G.CopyGatherVertex → List M
  | .inl i => Fin.addCases (fun j => rows (.inl (Fin.castAdd (b+1) j)))
      (fun _ => (List.ofFn (fun k : Fin (b+1) => rows (.inl (Fin.natAdd a k)))).flatten) i
  | .inr v => rows (.inr v)

/-- The left rows of a vertex after gathering. -/
def copyGatherLeftRows : G.CopyGatherVertex → List (Fin P.leftFields.length) :=
  G.gatherWords G.copyGatherInputLeftRows

/-- The right rows of a vertex after gathering. -/
def copyGatherRightRows : G.CopyGatherVertex → List (Fin P.rightFields.length) :=
  G.gatherWords G.copyGatherInputRightRows

/-- The gathered left and right rows at a position `i < a` are the input rows at `i`. -/
theorem copyGatherRows_kept (i : Fin a) :
    (G.copyGatherLeftRows (.inl (Fin.castAdd 1 i)),G.copyGatherRightRows (.inl (Fin.castAdd 1 i))) =
      (G.copyGatherInputLeftRows (.inl (Fin.castAdd (b+1) i)),
        G.copyGatherInputRightRows (.inl (Fin.castAdd (b+1) i))) := by
  simp only [copyGatherLeftRows,copyGatherRightRows,gatherWords,Fin.addCases_left]

/-- The gathered left and right rows at the last position are the concatenations of the input left
    and right rows at the last `b + 1` positions. -/
theorem copyGatherRows_atLast :
    (G.copyGatherLeftRows (.inl (Fin.last a)),G.copyGatherRightRows (.inl (Fin.last a))) =
      ((List.ofFn (fun j : Fin (b+1) => G.copyGatherInputLeftRows (.inl (Fin.natAdd a j)))).flatten,
        (List.ofFn (fun j : Fin (b+1) => G.copyGatherInputRightRows (.inl (Fin.natAdd a j)))).flatten) := by
  have last : Fin.last a = Fin.natAdd a (0 : Fin 1) := rfl
  simp only [last,copyGatherLeftRows,copyGatherRightRows,gatherWords,Fin.addCases_right]

/-- The shore of a vertex after gathering. -/
def copyGatherSide (side : Bool) : G.CopyGatherVertex → Bool :=
  Sum.elim (copyGatherWord u side) (fun v => shoreSide v.val)

/-- If the gathered tail is typed `side`, the copy-gather side of each input vertex is its shore in
    the ordered graph. -/
theorem copyGatherSide_compatible (side : Bool) (typedTail : ∀ j : Fin (b+1), u (Fin.natAdd a j) = side)
    (v : G.CopyGatherInputVertex) :
    G.copyGatherSide side (copyGatherVertex v) = orderedGraphShore G.input.graph G.ports v := by
  rcases v with i | v
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [copyGatherVertex_kept]
      simp only [copyGatherSide,Sum.elim_inl,copyGatherWord,orderedGraphShore,Fin.append_left,
        orderedPortVertexEquiv_inl,G.typed,Function.comp_apply]
    · rw [copyGatherVertex_merged]
      have last : Fin.last a = Fin.natAdd a (0 : Fin 1) := rfl
      simp only [copyGatherSide,Sum.elim_inl,copyGatherWord,orderedGraphShore,last,Fin.append_right,
        orderedPortVertexEquiv_inl,G.typed,typedTail]
  · rfl

/-- The occurrence chart of the gathered graph. -/
def copyGatherOccurrence (side : Bool) (typedTail : ∀ j : Fin (b+1), u (Fin.natAdd a j) = side) :
    ShoreOccurrenceGraph G.CopyGatherVertex G.OldEdge where
  graph := G.markedCopyGatherGraph
  side := G.copyGatherSide side
  sourceLeft e := by
    change G.copyGatherSide side (copyGatherVertex (G.copyGatherInputGraph.src e)) = false
    rw [G.copyGatherSide_compatible side typedTail]
    exact orderedGraphShore_source G.input.graph G.ports e
  targetRight e := by
    change G.copyGatherSide side (copyGatherVertex (G.copyGatherInputGraph.dst e)) = true
    rw [G.copyGatherSide_compatible side typedTail]
    exact orderedGraphShore_target G.input.graph G.ports e

/-- The ports of the gathered graph. -/
def copyGatherPorts : Fin (a+1) ↪ G.CopyGatherVertex := ⟨Sum.inl,Sum.inl_injective⟩

/-- The ordered drawing of the gathered graph. -/
def copyGatherDrawing : OrderedPortDrawing G.markedCopyGatherGraph G.copyGatherPorts := by
  let D := (Classical.choice (exists_graphWithOrderedPorts_drawing G.input.graph G.ports
    G.ordered)).gatherCopyTail
  refine ⟨D.drawing,?_,D.privateCurves,D.boundaryAxis,D.boundaryOrder⟩
  rintro (i | v)
  · exact (D.boundaryAxis i).ge
  · exact (D.privateVertices v).le

/-- The degree of a vertex in the copy-gathering input graph is the boundary degree of the
    corresponding port vertex of the input. -/
theorem copy_gather_input_degree (v : G.CopyGatherInputVertex) :
    G.copyGatherInputGraph.degree v =
      boundaryVertexDegree G.input.graph.val (orderedPortVertexEquiv G.ports v) :=
  (selectedDegree_univ_eq_degree _ _).symm.trans (graphWithOrderedPorts_degree G.input.graph G.ports v)

set_option backward.isDefEq.respectTransparency false in
/-- The actual ordered COPY contraction of the selected ports,
with its output still exposed at the end of the original prefix. -/
def gatherMarkedCopy (side : Bool) (typedTail : ∀ j : Fin (b+1), u (Fin.natAdd a j) = side) :
    ResidueBoundaryGadget R (copyGatherWord u side) := by
  let O := G.copyGatherOccurrence side typedTail
  let ports := O.portNumber G.copyGatherPorts
  let input : FieldedInput P := {
    graph := O.planeInput G.copyGatherDrawing.drawing
    leftMarks := fun i => G.copyGatherLeftRows (O.vertexNumber.symm (.inl i))
    rightMarks := fun i => G.copyGatherRightRows (O.vertexNumber.symm (.inr i)) }
  have oldPrivate (p : G.CopyGatherVertex) (off : O.vertexNumber p ∉ Set.range ports) :
      ∃ v : G.PrivateVertex, p = .inr v := by
    cases p with
    | inl i => exact (off ⟨i,rfl⟩).elim
    | inr v => exact ⟨v,rfl⟩
  refine ⟨input,ports,(fun i => O.vertexNumber_side (G.copyGatherPorts i)),O.planeInput_ordered G.copyGatherDrawing,?_⟩
  constructor
  · intro i off
    let p := O.vertexNumber.symm (.inl i)
    have index : O.vertexNumber p = .inl i := O.vertexNumber.apply_symm_apply _
    obtain ⟨v,place⟩ := oldPrivate p (by rw [index]; exact off)
    have sideRead := O.vertexNumber_side p
    rw [index,place] at sideRead
    have degree := O.vertexDegree_numbered p
    rw [index,place] at degree
    change input.graph.val.leftDegree i = G.markedCopyGatherGraph.degree (.inr v) at degree
    rw [show G.markedCopyGatherGraph.degree (.inr v) = G.copyGatherInputGraph.degree (.inr v) from
      copyGather_degree_private _ _,G.copy_gather_input_degree,orderedPortVertexEquiv_inr] at degree
    change ((G.copyGatherLeftRows p).map R.left_grade).sum % R.leftOrder = input.graph.val.leftDegree i % R.leftOrder
    rw [place,degree]
    rcases read : v.val with w | w
    · have off := v.property
      rw [read] at off
      simpa only [copyGatherLeftRows,gatherWords,copyGatherInputLeftRows,orderedPortVertexEquiv_inr,
        read,Sum.elim_inl,boundaryVertexDegree] using G.legal.1 w off
    · simp [O,copyGatherOccurrence,copyGatherSide,read,shoreSide] at sideRead
  · intro i off
    let p := O.vertexNumber.symm (.inr i)
    have index : O.vertexNumber p = .inr i := O.vertexNumber.apply_symm_apply _
    obtain ⟨v,place⟩ := oldPrivate p (by rw [index]; exact off)
    have sideRead := O.vertexNumber_side p
    rw [index,place] at sideRead
    have degree := O.vertexDegree_numbered p
    rw [index,place] at degree
    change input.graph.val.rightDegree i = G.markedCopyGatherGraph.degree (.inr v) at degree
    rw [show G.markedCopyGatherGraph.degree (.inr v) = G.copyGatherInputGraph.degree (.inr v) from
      copyGather_degree_private _ _,G.copy_gather_input_degree,orderedPortVertexEquiv_inr] at degree
    change ((G.copyGatherRightRows p).map R.right_grade).sum % R.rightOrder = input.graph.val.rightDegree i % R.rightOrder
    rw [place,degree]
    rcases read : v.val with w | w
    · simp [O,copyGatherOccurrence,copyGatherSide,read,shoreSide] at sideRead
    · have off := v.property
      rw [read] at off
      simpa only [copyGatherRightRows,gatherWords,copyGatherInputRightRows,orderedPortVertexEquiv_inr,
        read,Sum.elim_inr,boundaryVertexDegree] using G.legal.2 w off

end SymPlGH.TwoSorted.ResidueBoundaryGadget
