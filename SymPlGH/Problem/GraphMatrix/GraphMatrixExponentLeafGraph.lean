module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixPowerCoefficientReduction
public import SymPlGH.Problem.GraphMatrixTwo.GraphMatrixTwoEquivPrintedAlignment
public import Mathlib.Algebra.BigOperators.Fin

/-!
# One private leaf per graph vertex with repeated incidences

Each original vertex has one new private leaf. Its edge to that leaf
is repeated `copies` times; original edges, including loops and
repeated occurrences, are retained in order. This is the graph
construction used by the 1-row/column filter.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators

/-- Old vertices occupy the first `n` positions. -/
def exponentLeafOldVertex {n : ℕ} (vertex : Fin n) : Fin (n + n) :=
  finSumFinEquiv (Sum.inl vertex)

/-- Private leaves occupy the final `n` positions. -/
def exponentLeafTip {n : ℕ} (vertex : Fin n) : Fin (n + n) :=
  finSumFinEquiv (Sum.inr vertex)

/-- Original edge occurrences followed by each vertex's repeated
private-leaf edge. -/
def exponentLeafEdges {n : ℕ}
    (edges : List (Fin n × Fin n)) (copies : ℕ) :
    List (Fin (n + n) × Fin (n + n)) :=
  (edges.map fun edge =>
    (exponentLeafOldVertex edge.1,
      exponentLeafOldVertex edge.2)) ++
  parallelEdgeCopies
    (List.ofFn fun vertex : Fin n =>
      (exponentLeafOldVertex vertex, exponentLeafTip vertex))
    copies

/-- The checked graph retaining all original and private vertices. -/
def exponentLeafCode {n : ℕ}
    (edges : List (Fin n × Fin n)) (copies : ℕ) : Code :=
  ofEdges (n + n) (exponentLeafEdges edges copies)

/-- The exponent leaf graph has the original edges plus `copies` leaf edges per vertex. -/
@[simp] theorem exponentLeafEdges_length {n : ℕ}
    (edges : List (Fin n × Fin n)) (copies : ℕ) :
    (exponentLeafEdges edges copies).length =
      edges.length + n * copies := by
  simp [exponentLeafEdges, parallelEdgeCopies_length]

/-- Split a complete state assignment into original-vertex and
private-leaf assignments. -/
def exponentLeafAssignmentEquiv {n d : ℕ} :
    (Fin (n + n) → Fin d) ≃
      (Fin n → Fin d) × (Fin n → Fin d) :=
  (Equiv.arrowCongr
      (finSumFinEquiv (m := n) (n := n)).symm
      (Equiv.refl _)).trans
    (Equiv.sumArrowEquivProdArrow (Fin n) (Fin n) (Fin d))

/-- The exponent leaf assignment equivalence reads old vertices from the assignment. -/
@[simp] theorem exponentLeafAssignmentEquiv_old
    {n d : ℕ} (assignment : Fin (n + n) → Fin d)
    (vertex : Fin n) :
    (exponentLeafAssignmentEquiv assignment).1 vertex =
      assignment (exponentLeafOldVertex vertex) := rfl

/-- The exponent leaf assignment equivalence reads leaf tips from the assignment. -/
@[simp] theorem exponentLeafAssignmentEquiv_tip
    {n d : ℕ} (assignment : Fin (n + n) → Fin d)
    (vertex : Fin n) :
    (exponentLeafAssignmentEquiv assignment).2 vertex =
      assignment (exponentLeafTip vertex) := rfl

end SymPlGH.Problem.GraphMatrix
