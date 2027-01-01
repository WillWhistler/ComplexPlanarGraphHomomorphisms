module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPCaiGorensteinNumberedPassageGraph

/-!
# Selected edges in the signed passage graph

The conversion to finite edge indices preserves every matching,
including edges of weight zero and every external deletion word.
The types here also distinguish passage segments from cell edges.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped BigOperators Classical

/-- A perfect graph matching has incidence one at every retained vertex
and zero at each deleted vertex. -/
theorem OrderedOpenWeightedGraph.isPerfectMatching_iff_degree {K : Type} [Field K] {n m e : ℕ}
    (graph : OrderedOpenWeightedGraph K n m e) (word : Fin n → Fin 2) (selected : Finset (Fin e)) :
    graph.IsPerfectMatching word selected ↔
      ∀ vertex, (selected.filter (fun edge => graph.source edge = vertex ∨ graph.target edge = vertex)).card =
        if graph.active word vertex then 1 else 0 := by
  constructor
  · intro perfect vertex
    by_cases keep : graph.active word vertex
    · simpa only [ite_eq_left keep] using perfect.2 vertex keep
    · rw [ite_eq_right keep, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro edge member incident
      have ends := perfect.1 edge member
      obtain h | h := incident
      · exact keep (h ▸ ends.1)
      · exact keep (h ▸ ends.2)
  · intro degree
    have empty (vertex : Fin n ⊕ Fin m) (drop : ¬ graph.active word vertex) :
        selected.filter (fun edge => graph.source edge = vertex ∨ graph.target edge = vertex) = ∅ :=
      Finset.card_eq_zero.mp (by simpa only [ite_eq_right drop] using degree vertex)
    constructor
    · intro edge member
      constructor
      · by_contra drop
        exact Finset.filter_eq_empty_iff.mp (empty _ drop) member (Or.inl rfl)
      · by_contra drop
        exact Finset.filter_eq_empty_iff.mp (empty _ drop) member (Or.inr rfl)
    · intro vertex keep
      simpa only [ite_eq_left keep] using degree vertex

namespace CaiGorenstein

open PlanarHom PlanarHom.MultiGraph

noncomputable section

variable {n : ℕ}

/-- An original port survives a zero bit, and every vertex of a
crossover cell survives. -/
def passageActive (word : Fin n → Fin 2) : PassageVertex n → Prop
  | .inl port => word port = 0
  | .inr _ => True

namespace ParabolicBoundary

variable (boundary : ParabolicBoundary n)

/-- The number of selected edges incident to the given passage vertex. -/
def passageDegree (selected : Finset (PassageEdge boundary)) (vertex : PassageVertex n) : ℕ :=
  (selected.filter fun edge =>
    boundary.passageGraph.src edge = vertex ∨ boundary.passageGraph.dst edge = vertex).card

/-- Retained vertices are covered once, deleted vertices never. -/
def PassagePerfect (word : Fin n → Fin 2) (selected : Finset (PassageEdge boundary)) : Prop :=
  ∀ vertex, boundary.passageDegree selected vertex = if passageActive word vertex then 1 else 0

private theorem numberedPassageGraph_isPerfectMatching_iff
    {K : Type} [Field K] (matrix : Matrix (Fin n) (Fin n) K)
    (word : Fin n → Fin 2) (selected : Finset (PassageEdge boundary)) :
    (boundary.numberedPassageGraph matrix).IsPerfectMatching word
      (selected.map boundary.passageEdgeNumber.toEmbedding) ↔ boundary.PassagePerfect word selected := by
  let graph := boundary.numberedPassageGraph matrix
  let edgeNumber := boundary.passageEdgeNumber
  let number := passageVertexNumber n
  have source (edge : PassageEdge boundary) :
      graph.source (edgeNumber edge) = number (boundary.passageGraph.src edge) := by
    change number (boundary.passageGraph.src (edgeNumber.symm (edgeNumber edge))) = _
    rw [edgeNumber.symm_apply_apply]
  have target (edge : PassageEdge boundary) :
      graph.target (edgeNumber edge) = number (boundary.passageGraph.dst edge) := by
    change number (boundary.passageGraph.dst (edgeNumber.symm (edgeNumber edge))) = _
    rw [edgeNumber.symm_apply_apply]
  have active (vertex : PassageVertex n) :
      graph.active word (number vertex) ↔ passageActive word vertex := by
    cases vertex <;> rfl
  have degree (vertex : PassageVertex n) :
      ((selected.map edgeNumber.toEmbedding).filter fun edge =>
        graph.source edge = number vertex ∨ graph.target edge = number vertex).card =
          boundary.passageDegree selected vertex := by
    rw [Finset.filter_map, Finset.card_map]
    apply congrArg Finset.card
    ext edge
    simp [source, target, number.injective.eq_iff]
  change graph.IsPerfectMatching word (selected.map edgeNumber.toEmbedding) ↔ _
  rw [graph.isPerfectMatching_iff_degree]
  constructor
  · intro perfect vertex
    rw [← degree, perfect, active]
  · intro perfect vertex
    obtain ⟨vertex, rfl⟩ := number.surjective vertex
    rw [degree, perfect, active]

/-- Reindex the numbered graph's signature over literal segment and
cell edge choices. -/
theorem numberedPassageGraph_signature_eq_passageSum
    {K : Type} [Field K] (matrix : Matrix (Fin n) (Fin n) K) (word : Fin n → Fin 2) :
    letI := Fintype.ofFinite (PassageEdge boundary)
    (boundary.numberedPassageGraph matrix).signature word =
      ∑ selected : Finset (PassageEdge boundary),
        if boundary.PassagePerfect word selected then
          ∏ edge ∈ selected, boundary.passageWeight matrix edge
        else 0 := by
  let := Fintype.ofFinite (PassageEdge boundary)
  let graph := boundary.numberedPassageGraph matrix
  let edgeNumber := boundary.passageEdgeNumber
  change graph.signature word = _
  rw [OrderedOpenWeightedGraph.signature, Finset.sum_filter]
  symm
  apply Fintype.sum_equiv edgeNumber.finsetCongr
  intro selected
  change _ = if graph.IsPerfectMatching word (selected.map edgeNumber.toEmbedding) then
    ∏ edge ∈ selected.map edgeNumber.toEmbedding, graph.weight edge else 0
  rw [boundary.numberedPassageGraph_isPerfectMatching_iff, Finset.prod_map]
  congr 1
  apply Finset.prod_congr rfl
  intro edge _
  change boundary.passageWeight matrix edge =
    boundary.passageWeight matrix (edgeNumber.symm (edgeNumber edge))
  rw [edgeNumber.symm_apply_apply]

end ParabolicBoundary
end
end CaiGorenstein
end SymPlGH.Bridge
