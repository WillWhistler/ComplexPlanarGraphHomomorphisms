module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixNormalize
public import Mathlib.Algebra.BigOperators.Fin

/-!
# One degree-two center per graph edge occurrence

Every ordered edge occurrence gets its own fresh vertex and two ordered
edges. This includes loops and repeated occurrences. Summing the fresh
vertex colours replaces each matrix edge weight by its matrix square.
The checked graph retains every declared isolated source vertex.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators

/-- A source vertex in the first block of the subdivided graph. -/
def seriesSquareOld {n m : ℕ} (vertex : Fin n) : Fin (n + m) :=
  Fin.castAdd m vertex

/-- The private center attached to one ordered edge occurrence. -/
def seriesSquareCenter {n m : ℕ} (edge : Fin m) : Fin (n + m) :=
  Fin.natAdd n edge

/-- Two edges for every source occurrence, in occurrence-major order. -/
def seriesSquareEdges {n : ℕ}
    (edges : List (Fin n × Fin n)) :
    List (Fin (n + edges.length) × Fin (n + edges.length)) :=
  (List.ofFn fun index : Fin edges.length =>
    let edge := edges[index]
    [(seriesSquareOld edge.1, seriesSquareCenter index),
     (seriesSquareCenter index, seriesSquareOld edge.2)]).flatten

/-- Checked public graph for one series center per edge occurrence. -/
def seriesSquareCode (source : Code) : Code :=
  ofEdges (source.val.variableCount + (edgesOfCode source).length)
    (seriesSquareEdges (edgesOfCode source))

/-- Subdividing every edge doubles the number of edges. -/
@[simp] theorem seriesSquareEdges_length {n : ℕ}
    (edges : List (Fin n × Fin n)) :
    (seriesSquareEdges edges).length = 2 * edges.length := by
  simp [seriesSquareEdges, List.length_flatten,
    List.map_ofFn, List.sum_ofFn, Nat.mul_comm]

/-- Separate assignments on old vertices and private edge centers. -/
def seriesSquareAssignmentEquiv (n m d : ℕ) :
    (Fin (n + m) → Fin d) ≃
      (Fin n → Fin d) × (Fin m → Fin d) :=
  (Equiv.arrowCongr (finSumFinEquiv (m := n) (n := m)).symm
      (Equiv.refl _)).trans
    (Equiv.sumArrowEquivProdArrow (Fin n) (Fin m) (Fin d))

/-- The series square assignment equivalence reads old vertices from the assignment. -/
@[simp] theorem seriesSquareAssignmentEquiv_old
    {n m d : ℕ} (assignment : Fin (n + m) → Fin d)
    (vertex : Fin n) :
    (seriesSquareAssignmentEquiv n m d assignment).1 vertex =
      assignment (seriesSquareOld vertex) := rfl

/-- The series square assignment equivalence reads centres from the assignment. -/
@[simp] theorem seriesSquareAssignmentEquiv_center
    {n m d : ℕ} (assignment : Fin (n + m) → Fin d)
    (index : Fin m) :
    (seriesSquareAssignmentEquiv n m d assignment).2 index =
      assignment (seriesSquareCenter index) := rfl

/-- The matrix represented by one free degree-two center. -/
def seriesSquareMatrix {R : Type*} [CommSemiring R] {d : ℕ}
    (M : Fin d → Fin d → R) (first second : Fin d) : R :=
  ∑ center : Fin d, M first center * M center second

/-- One subdivided assignment factors over the private centers. -/
theorem series_square_edge_weight {R : Type*} [CommMonoid R]
    {n d : ℕ} (M : Fin d → Fin d → R)
    (edges : List (Fin n × Fin n))
    (assignment : Fin (n + edges.length) → Fin d) :
    edgeWeight M (seriesSquareEdges edges) assignment =
      ∏ index : Fin edges.length,
        M ((seriesSquareAssignmentEquiv n edges.length d
              assignment).1 edges[index].1)
          ((seriesSquareAssignmentEquiv n edges.length d
              assignment).2 index) *
        M ((seriesSquareAssignmentEquiv n edges.length d
              assignment).2 index)
          ((seriesSquareAssignmentEquiv n edges.length d
              assignment).1 edges[index].2) := by
  classical
  simp only [edgeWeight, seriesSquareEdges,
    List.map_flatten, List.prod_flatten,
    List.map_ofFn, List.prod_ofFn]
  apply Finset.prod_congr rfl
  intro index _
  simp [seriesSquareOld, seriesSquareCenter]

/-- The exact matrix-square identity for every checked graph, including
empty graphs, loops, repeated edges, and isolated vertices. -/
theorem seriesSquareCode_value {R : Type*} [CommSemiring R]
    {d : ℕ} (M : Fin d → Fin d → R)
    (source : Code) :
    value M (seriesSquareCode source) =
      value (seriesSquareMatrix M) source := by
  classical
  unfold seriesSquareCode
  rw [value_ofEdges_eq_list]
  calc
    (∑ assignment : Fin
        (source.val.variableCount + (edgesOfCode source).length) →
          Fin d,
      edgeWeight M (seriesSquareEdges (edgesOfCode source))
        assignment) =
      ∑ pair : (Fin source.val.variableCount → Fin d) ×
          (Fin (edgesOfCode source).length → Fin d),
        ∏ index : Fin (edgesOfCode source).length,
          M (pair.1 (edgesOfCode source)[index].1)
            (pair.2 index) *
          M (pair.2 index)
            (pair.1 (edgesOfCode source)[index].2) := by
      apply Fintype.sum_equiv
        (seriesSquareAssignmentEquiv source.val.variableCount
          (edgesOfCode source).length d)
      intro assignment
      exact series_square_edge_weight M (edgesOfCode source)
        assignment
    _ = ∑ old : Fin source.val.variableCount → Fin d,
          ∑ centers : Fin (edgesOfCode source).length → Fin d,
            ∏ index : Fin (edgesOfCode source).length,
              M (old (edgesOfCode source)[index].1)
                (centers index) *
              M (centers index)
                (old (edgesOfCode source)[index].2) := by
      rw [Fintype.sum_prod_type]
    _ = ∑ old : Fin source.val.variableCount → Fin d,
          ∏ index : Fin (edgesOfCode source).length,
            seriesSquareMatrix M
              (old (edgesOfCode source)[index].1)
              (old (edgesOfCode source)[index].2) := by
      apply Finset.sum_congr rfl
      intro old _
      simpa only [seriesSquareMatrix] using
        (Fintype.prod_sum
          (fun index : Fin (edgesOfCode source).length =>
            fun center : Fin d =>
              M (old (edgesOfCode source)[index].1) center *
                M center (old (edgesOfCode source)[index].2))).symm
    _ = value (seriesSquareMatrix M) source := by
      conv_rhs => rw [← ofEdges_edgesOfCode source]
      rw [value_ofEdges_eq_list]
      apply Finset.sum_congr rfl
      intro old _
      exact Fin.prod_univ_fun_getElem
        (edgesOfCode source)
        (fun edge => seriesSquareMatrix M
          (old edge.1) (old edge.2))

end SymPlGH.Problem.GraphMatrix
