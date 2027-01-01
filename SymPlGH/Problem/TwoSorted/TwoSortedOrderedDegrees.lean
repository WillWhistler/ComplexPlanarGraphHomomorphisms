module

public import SymPlGH.Problem.TwoSorted.TwoSortedDegreeBoundaryMoments
public import SymPlGH.Problem.TwoSorted.TwoSortedBoundaryDrawingBridge
public import PlanarHom.FisherIncidenceOrdering

/-!
# Occurrence degrees at renumbered boundary vertices

The same edge occurrences give the numbered shore degrees and the
actual endpoint counts, including at exposed or isolated vertices.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH.TwoSorted.TwinPhaseCompletionData (boundaryVertexDegree)
open scoped Classical BigOperators

variable (input : PlaneInput) {n : ℕ} (ports : Fin n ↪ ShoreVertices input.val)

/-- Reordering the ports keeps each edge's source. -/
@[simp] theorem graphWithOrderedPorts_source (e : Fin input.val.edges.length) :
    orderedPortVertexEquiv ports ((graphWithOrderedPorts input ports).src e) =
      (input.val.toGraph (Classical.choose input.property)).src e :=
  (orderedPortVertexEquiv ports).apply_symm_apply _

/-- Reordering the ports keeps each edge's target. -/
@[simp] theorem graphWithOrderedPorts_target (e : Fin input.val.edges.length) :
    orderedPortVertexEquiv ports ((graphWithOrderedPorts input ports).dst e) =
      (input.val.toGraph (Classical.choose input.property)).dst e :=
  (orderedPortVertexEquiv ports).apply_symm_apply _

/-- The shore of a vertex of the graph renumbered with its ports first. -/
def orderedGraphShore
    (v : Fin n ⊕ {v : ShoreVertices input.val // v ∉ Set.range ports}) : Bool :=
  shoreSide (orderedPortVertexEquiv ports v)

/-- The source of every edge of the ordered graph lies on shore `false`. -/
theorem orderedGraphShore_source (e : Fin input.val.edges.length) :
    orderedGraphShore input ports ((graphWithOrderedPorts input ports).src e) = false := by
  rw [orderedGraphShore,graphWithOrderedPorts_source]
  rfl

/-- The target of every edge of the ordered graph lies on shore `true`. -/
theorem orderedGraphShore_target (e : Fin input.val.edges.length) :
    orderedGraphShore input ports ((graphWithOrderedPorts input ports).dst e) = true := by
  rw [orderedGraphShore,graphWithOrderedPorts_target]
  rfl

/-- The selected-degree sum on the ordered graph agrees with the
degree in the public two-shore code. -/
theorem graphWithOrderedPorts_degree
    (v : Fin n ⊕ {v : ShoreVertices input.val // v ∉ Set.range ports}) :
    (graphWithOrderedPorts input ports).selectedDegree Finset.univ v =
      boundaryVertexDegree input.val (orderedPortVertexEquiv ports v) := by
  let H := graphWithOrderedPorts input ports
  let renumber := orderedPortVertexEquiv ports
  have source (e : Fin input.val.edges.length) :
      H.src e = v ↔ (input.val.toGraph (Classical.choose input.property)).src e = renumber v := by
    rw [← renumber.injective.eq_iff]
    rw [show renumber (H.src e) = _ from graphWithOrderedPorts_source input ports e]
  have target (e : Fin input.val.edges.length) :
      H.dst e = v ↔ (input.val.toGraph (Classical.choose input.property)).dst e = renumber v := by
    rw [← renumber.injective.eq_iff]
    rw [show renumber (H.dst e) = _ from graphWithOrderedPorts_target input ports e]
  change H.selectedDegree Finset.univ v = boundaryVertexDegree input.val (renumber v)
  simp only [PlanarHom.MultiGraph.selectedDegree,source,target]
  rcases eq : renumber v with i | j
  · simp only [boundaryVertexDegree,Sum.elim_inl,GraphCode.leftDegree,Finset.card_filter]
    apply Finset.sum_congr rfl
    intro e _
    simp [GraphCode.toGraph,Fin.ext_iff]
  · simp only [boundaryVertexDegree,Sum.elim_inr,GraphCode.rightDegree,Finset.card_filter]
    apply Finset.sum_congr rfl
    intro e _
    simp [GraphCode.toGraph,Fin.ext_iff]

end SymPlGH.TwoSorted
