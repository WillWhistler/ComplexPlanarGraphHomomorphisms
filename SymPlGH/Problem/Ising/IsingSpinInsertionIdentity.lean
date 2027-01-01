module

public import SymPlGH.Problem.Ising.IsingZeroDiagonalAlgorithm
public import PlanarHom.IsingEvenSubgraph

/-!
# Spin insertions as signed Ising edge weights

Negating the off-diagonal weight on a selected edge multiplies that
edge's contribution by the product of its endpoint spins. The product
over selected edges is the spin insertion at their mod-two boundary.
The identity is exact over any fixed field and counts a selected loop
twice at its vertex.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open scoped BigOperators

/-- The multiplicative character of a two-state colour. -/
def isingSpin (field : ExactFieldPresentation) (colour : Fin 2) : field.K :=
  if colour = 0 then 1 else -1

/-- Selected edge occurrences, without deduplicating parallel edges. -/
def isingSelectedEdges (input : PlaneGraphInput)
    (selected : Fin input.val.edges.length → Bool) :
    Finset (Fin input.val.edges.length) :=
  Finset.univ.filter (fun edge => selected edge = true)

/-- Selected incidence count; a selected loop contributes two. -/
def isingSelectedDegree (input : PlaneGraphInput)
    (selected : Fin input.val.edges.length → Bool)
    (vertex : Fin input.val.vertices) : ℕ :=
  let graph := input.val.toGraph (Classical.choose input.property)
  ∑ edge ∈ isingSelectedEdges input selected,
    ((if graph.src edge = vertex then 1 else 0) +
      (if graph.dst edge = vertex then 1 else 0))

/-- Regroup endpoint spin factors by their incidence degrees over any
commutative multiplicative target. -/
theorem prod_spin_endpoints_any
    {V E K : Type*} [Fintype V] [DecidableEq V] [CommMonoid K]
    (src dst : E → V) (A : Finset E) (spin : V → K) :
    (∏ edge ∈ A, spin (src edge) * spin (dst edge)) =
      ∏ vertex, spin vertex ^
        (∑ edge ∈ A,
          ((if src edge = vertex then 1 else 0) +
            (if dst edge = vertex then 1 else 0))) := by
  classical
  have hsingle (u : V) :
      (∏ vertex, spin vertex ^ (if u = vertex then 1 else 0 : ℕ)) =
        spin u := by simp
  induction A using Finset.induction_on with
  | empty => simp
  | @insert edge A he ih =>
      simp only [Finset.prod_insert he, Finset.sum_insert he, pow_add,
        Finset.prod_mul_distrib, hsingle, ih]

/-- An Ising sum with one sign-flipped off-diagonal interaction on each
selected occurrence. -/
def signedEdgeIsingValue
    (field : ExactFieldPresentation) (weight : field.K)
    (input : PlaneGraphInput)
    (selected : Fin input.val.edges.length → Bool) : field.K := by
  classical
  let graph := input.val.toGraph (Classical.choose input.property)
  exact ∑ assignment : Fin input.val.vertices → Fin 2,
    ∏ edge : Fin input.val.edges.length,
      if assignment (graph.src edge) = assignment (graph.dst edge) then 1
      else if selected edge then -weight else weight

/-- The same sum written with an insertion at each vertex. A selected
loop contributes spin squared and therefore leaves the insertion
character unchanged. -/
def spinInsertedIsingValue
    (field : ExactFieldPresentation) (weight : field.K)
    (input : PlaneGraphInput)
    (selected : Fin input.val.edges.length → Bool) : field.K := by
  classical
  let graph := input.val.toGraph (Classical.choose input.property)
  exact ∑ assignment : Fin input.val.vertices → Fin 2,
    (∏ vertex : Fin input.val.vertices,
      isingSpin field (assignment vertex) ^
        isingSelectedDegree input selected vertex) *
    (∏ edge : Fin input.val.edges.length,
      if assignment (graph.src edge) = assignment (graph.dst edge)
      then 1 else weight)

private theorem isingSpin_pair
    (field : ExactFieldPresentation) (first second : Fin 2) :
    isingSpin field first * isingSpin field second =
      if first = second then 1 else -1 := by
  fin_cases first <;> fin_cases second <;>
    simp [isingSpin]

/-- Negating the selected edge weights is exactly the spin insertion
at their incidence boundary. This statement includes every algebraic
weight, including zero and singular values. -/
theorem signedEdgeIsingValue_eq_spinInserted
    (field : ExactFieldPresentation) (weight : field.K)
    (input : PlaneGraphInput)
    (selected : Fin input.val.edges.length → Bool) :
    signedEdgeIsingValue field weight input selected =
      spinInsertedIsingValue field weight input selected := by
  classical
  let graph := input.val.toGraph (Classical.choose input.property)
  unfold signedEdgeIsingValue spinInsertedIsingValue
  apply Finset.sum_congr rfl
  intro assignment _
  change (∏ edge : Fin input.val.edges.length,
      if assignment (graph.src edge) = assignment (graph.dst edge)
      then (1 : field.K) else if selected edge then -weight else weight) =
    (∏ vertex : Fin input.val.vertices,
      isingSpin field (assignment vertex) ^
        isingSelectedDegree input selected vertex) *
    (∏ edge : Fin input.val.edges.length,
      if assignment (graph.src edge) = assignment (graph.dst edge)
      then (1 : field.K) else weight)
  have hedge (edge : Fin input.val.edges.length) :
      (if assignment (graph.src edge) = assignment (graph.dst edge)
        then (1 : field.K)
        else if selected edge then -weight else weight) =
      (if edge ∈ isingSelectedEdges input selected then
        isingSpin field (assignment (graph.src edge)) *
          isingSpin field (assignment (graph.dst edge)) else 1) *
      (if assignment (graph.src edge) = assignment (graph.dst edge)
        then 1 else weight) := by
    cases hselected : selected edge with
    | false =>
        simp [isingSelectedEdges, hselected]
    | true =>
        simp only [isingSelectedEdges, Finset.mem_filter,
          Finset.mem_univ, true_and, hselected, ↓reduceIte]
        rw [isingSpin_pair]
        split_ifs <;> ring
  simp_rw [hedge]
  rw [Finset.prod_mul_distrib]
  congr 1
  have hfilter :
      (∏ edge : Fin input.val.edges.length,
        if edge ∈ isingSelectedEdges input selected then
          isingSpin field (assignment (graph.src edge)) *
            isingSpin field (assignment (graph.dst edge)) else 1) =
      ∏ edge ∈ isingSelectedEdges input selected,
        isingSpin field (assignment (graph.src edge)) *
          isingSpin field (assignment (graph.dst edge)) := by
    simp [isingSelectedEdges, Finset.prod_filter]
  rw [hfilter]
  exact prod_spin_endpoints_any graph.src graph.dst
    (isingSelectedEdges input selected)
    (fun vertex => isingSpin field (assignment vertex))

end SymPlGH.GHStatement
