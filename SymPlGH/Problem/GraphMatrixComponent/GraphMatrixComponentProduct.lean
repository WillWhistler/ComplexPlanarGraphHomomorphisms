module

public import SymPlGH.Problem.GraphMatrixComponent.GraphMatrixComponentWeight
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Factorization of graph edge products by component roots

Every ordered edge occurrence belongs to exactly one canonical
component root. The product over all occurrences therefore splits
as the product of the local edge weights of all active components.
The statement includes isolated components, whose edge product is one.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped BigOperators

variable {n d : ℕ} {K : Type*} [CommMonoid K]

/-- Partition the edge product by the finite active-root set while
preserving all loop and parallel-edge factors. -/
theorem edgeWeight_eq_prod_components
    (M : Fin d → Fin d → K)
    (edges : List (Fin n × Fin n))
    (assignment : Fin n → Fin d) :
    edgeWeight M edges assignment =
      ∏ root : ActiveComponentRoot edges,
        edgeWeight M (componentEdges edges root.val)
          (componentLocalAssignment edges root.val assignment) := by
  classical
  let factor : Fin edges.length → K := fun i =>
    M (assignment (occurrenceSource edges i))
      (assignment (occurrenceTarget edges i))
  have hbase : edgeWeight M edges assignment =
      ∏ i : Fin edges.length, factor i := by
    unfold edgeWeight factor
    rw [← List.ofFn_getElem_eq_map edges
      (fun edge => M (assignment edge.1) (assignment edge.2))]
    simp [occurrenceSource, occurrenceTarget, List.prod_ofFn]
  have hsingle (i : Fin edges.length) :
      (∏ root : ActiveComponentRoot edges,
        if edgeComponentRoot edges (occurrenceSource edges i) = root.val
        then factor i else 1) = factor i := by
    let chosen : ActiveComponentRoot edges :=
      ⟨edgeComponentRoot edges (occurrenceSource edges i),
        edgeComponentRoot_active edges _⟩
    calc
      (∏ root : ActiveComponentRoot edges,
          if edgeComponentRoot edges (occurrenceSource edges i) = root.val
          then factor i else 1) =
        ∏ root : ActiveComponentRoot edges,
          if chosen = root then factor i else 1 := by
            apply Finset.prod_congr rfl
            intro root _
            congr 1
            exact propext ⟨fun h => Subtype.ext h,
              fun h => congrArg Subtype.val h⟩
      _ = factor i := by
        simpa using (Fintype.prod_ite_eq chosen
          (fun _ : ActiveComponentRoot edges => factor i))
  calc
    edgeWeight M edges assignment =
        ∏ i : Fin edges.length, factor i := hbase
    _ = ∏ i : Fin edges.length,
          ∏ root : ActiveComponentRoot edges,
            if edgeComponentRoot edges (occurrenceSource edges i) = root.val
            then factor i else 1 := by
              apply Finset.prod_congr rfl
              intro i _
              exact (hsingle i).symm
    _ = ∏ root : ActiveComponentRoot edges,
          ∏ i : Fin edges.length,
            if edgeComponentRoot edges (occurrenceSource edges i) = root.val
            then factor i else 1 := Finset.prod_comm
    _ = ∏ root : ActiveComponentRoot edges,
          edgeWeight M (componentEdges edges root.val)
            (componentLocalAssignment edges root.val assignment) := by
              apply Finset.prod_congr rfl
              intro root _
              exact (edgeWeight_componentEdges M edges root.val assignment).symm

end SymPlGH.Problem.GraphMatrix
