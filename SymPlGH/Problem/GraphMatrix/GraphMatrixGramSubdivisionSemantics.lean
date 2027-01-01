module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixSeriesSquareSemantics

/-!
# One common target per graph edge occurrence

Both endpoints of an ordered edge point to a fresh center. Summing the
center colour replaces that edge by a row-Gram entry. Loops, repeated
occurrences and isolated vertices retain their ordinary semantics.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators

/-- Two edges for every source occurrence, in occurrence-major order. -/
def gramSubdivisionEdges {n : ℕ}
    (edges : List (Fin n × Fin n)) :
    List (Fin (n + edges.length) × Fin (n + edges.length)) :=
  (List.ofFn fun index : Fin edges.length =>
    let edge := edges[index]
    [(seriesSquareOld edge.1, seriesSquareCenter index),
     (seriesSquareOld edge.2, seriesSquareCenter index)]).flatten

/-- Checked public graph for one common center per edge occurrence. -/
def gramSubdivisionCode (source : Code) : Code :=
  ofEdges (source.val.variableCount + (edgesOfCode source).length)
    (gramSubdivisionEdges (edgesOfCode source))

/-- Subdividing every edge doubles the number of edges. -/
@[simp] theorem gramSubdivisionEdges_length {n : ℕ}
    (edges : List (Fin n × Fin n)) :
    (gramSubdivisionEdges edges).length = 2 * edges.length := by
  simp [gramSubdivisionEdges, List.length_flatten,
    List.map_ofFn, List.sum_ofFn, Nat.mul_comm]

/-- The row Gram entry represented by one free degree-two center. -/
def gramSubdivisionMatrix {R : Type*} [CommSemiring R] {d : ℕ}
    (M : Fin d → Fin d → R) (first second : Fin d) : R :=
  ∑ center : Fin d, M first center * M second center

/-- One subdivided assignment factors over the private centers. -/
theorem gram_subdivision_edge_weight {R : Type*} [CommMonoid R]
    {n d : ℕ} (M : Fin d → Fin d → R)
    (edges : List (Fin n × Fin n))
    (assignment : Fin (n + edges.length) → Fin d) :
    edgeWeight M (gramSubdivisionEdges edges) assignment =
      ∏ index : Fin edges.length,
        M ((seriesSquareAssignmentEquiv n edges.length d
              assignment).1 edges[index].1)
          ((seriesSquareAssignmentEquiv n edges.length d
              assignment).2 index) *
        M ((seriesSquareAssignmentEquiv n edges.length d
              assignment).1 edges[index].2)
          ((seriesSquareAssignmentEquiv n edges.length d
              assignment).2 index) := by
  classical
  simp only [edgeWeight, gramSubdivisionEdges,
    List.map_flatten, List.prod_flatten,
    List.map_ofFn, List.prod_ofFn]
  apply Finset.prod_congr rfl
  intro index _
  simp [seriesSquareOld, seriesSquareCenter]

/-- The exact row-Gram identity for every checked graph, including
empty graphs, loops, repeated edges, and isolated vertices. -/
theorem gramSubdivisionCode_value {R : Type*} [CommSemiring R]
    {d : ℕ} (M : Fin d → Fin d → R)
    (source : Code) :
    value M (gramSubdivisionCode source) =
      value (gramSubdivisionMatrix M) source := by
  classical
  unfold gramSubdivisionCode
  rw [value_ofEdges_eq_list]
  calc
    (∑ assignment : Fin
        (source.val.variableCount + (edgesOfCode source).length) →
          Fin d,
      edgeWeight M (gramSubdivisionEdges (edgesOfCode source))
        assignment) =
      ∑ pair : (Fin source.val.variableCount → Fin d) ×
          (Fin (edgesOfCode source).length → Fin d),
        ∏ index : Fin (edgesOfCode source).length,
          M (pair.1 (edgesOfCode source)[index].1)
            (pair.2 index) *
          M (pair.1 (edgesOfCode source)[index].2)
            (pair.2 index) := by
      apply Fintype.sum_equiv
        (seriesSquareAssignmentEquiv source.val.variableCount
          (edgesOfCode source).length d)
      intro assignment
      exact gram_subdivision_edge_weight M (edgesOfCode source)
        assignment
    _ = ∑ old : Fin source.val.variableCount → Fin d,
          ∑ centers : Fin (edgesOfCode source).length → Fin d,
            ∏ index : Fin (edgesOfCode source).length,
              M (old (edgesOfCode source)[index].1)
                (centers index) *
              M (old (edgesOfCode source)[index].2)
                (centers index) := by
      rw [Fintype.sum_prod_type]
    _ = ∑ old : Fin source.val.variableCount → Fin d,
          ∏ index : Fin (edgesOfCode source).length,
            gramSubdivisionMatrix M
              (old (edgesOfCode source)[index].1)
              (old (edgesOfCode source)[index].2) := by
      apply Finset.sum_congr rfl
      intro old _
      simpa only [gramSubdivisionMatrix] using
        (Fintype.prod_sum
          (fun index : Fin (edgesOfCode source).length =>
            fun center : Fin d =>
              M (old (edgesOfCode source)[index].1) center *
                M (old (edgesOfCode source)[index].2) center)).symm
    _ = value (gramSubdivisionMatrix M) source := by
      conv_rhs => rw [← ofEdges_edgesOfCode source]
      rw [value_ofEdges_eq_list]
      apply Finset.sum_congr rfl
      intro old _
      exact Fin.prod_univ_fun_getElem
        (edgesOfCode source)
        (fun edge => gramSubdivisionMatrix M
          (old edge.1) (old edge.2))

end SymPlGH.Problem.GraphMatrix
