module

public import SymPlGH.Problem.GraphMatrixComponent.GraphMatrixComponentAssignments
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Edge weights of extracted graph components

The local code retains exactly the original edge occurrences whose
canonical root is the selected component. Evaluating its edge product
under a restricted global assignment equals the corresponding
conditional product over original occurrence indices.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

variable {n d : ℕ} {K : Type*} [CommMonoid K]

/-- Pull a global colouring back to the component's numbered local
vertices. -/
noncomputable def componentLocalAssignment
    (edges : List (Fin n × Fin n)) (root : Fin n)
    (assignment : Fin n → Fin d) :
    Fin (Fintype.card (ComponentVertex edges root)) → Fin d :=
  fun i => assignment ((componentVertexEquivFin edges root).symm i).val

private theorem componentWeight_indices
    (M : Fin d → Fin d → K)
    (edges : List (Fin n × Fin n)) (root : Fin n)
    (assignment : Fin n → Fin d)
    (indices : List (Fin edges.length)) :
    ((indices.filterMap (componentEdge? edges root)).map fun edge =>
      M (componentLocalAssignment edges root assignment edge.1)
        (componentLocalAssignment edges root assignment edge.2)).prod =
      (indices.map fun i =>
        if edgeComponentRoot edges (occurrenceSource edges i) = root then
          M (assignment (occurrenceSource edges i))
            (assignment (occurrenceTarget edges i)) else 1).prod := by
  induction indices with
  | nil => simp
  | cons i rest ih =>
      by_cases hroot : edgeComponentRoot edges
          (occurrenceSource edges i) = root
      · simpa [componentEdge?, hroot, componentLocalAssignment] using
          congrArg (fun x : K =>
            M (assignment (occurrenceSource edges i))
              (assignment (occurrenceTarget edges i)) * x) ih
      · simp [componentEdge?, hroot, ih]

/-- The local edge product is the product of precisely the original
occurrences in that component. Loops and repeated edges contribute
their separate factors. -/
theorem edgeWeight_componentEdges
    (M : Fin d → Fin d → K)
    (edges : List (Fin n × Fin n)) (root : Fin n)
    (assignment : Fin n → Fin d) :
    edgeWeight M (componentEdges edges root)
      (componentLocalAssignment edges root assignment) =
      ∏ i : Fin edges.length,
        if edgeComponentRoot edges (occurrenceSource edges i) = root then
          M (assignment (occurrenceSource edges i))
            (assignment (occurrenceTarget edges i)) else 1 := by
  rw [edgeWeight, componentEdges]
  have h := componentWeight_indices M edges root assignment
    (List.ofFn fun i : Fin edges.length => i)
  simpa [List.prod_ofFn] using h

end SymPlGH.Problem.GraphMatrix
