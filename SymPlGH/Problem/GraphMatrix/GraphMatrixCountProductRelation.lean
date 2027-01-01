module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixProductRelationFiberReadout
public import SymPlGH.Problem.GraphMatrixTwo.GraphMatrixTwoEquivAssignmentCandidates

/-!
# Entry-product relations on count rows

A count vector expands to a list of matrix positions with repetitions.
Consequently, preservation of all finite entry-product relations also
preserves relations between count-vector products in the fixed
matrix-entry order.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators

/-- Expand each fixed matrix position according to its occurrence
count, in the order used by `matrixEntryRow`. -/
def matrixCountPositions {d : ℕ}
    (counts : Fin (d * d) → ℕ) : List (Fin d × Fin d) :=
  (List.ofFn fun position : Fin (d * d) =>
    List.replicate (counts position)
      (finProdFinEquiv.symm position)).flatten

/-- The expanded position list has exactly the count-vector product. -/
theorem matrixCountPositions_product
    {d : ℕ} {K : Type*} [CommMonoid K]
    (M : Matrix (Fin d) (Fin d) K)
    (counts : Fin (d * d) → ℕ) :
    ((matrixCountPositions counts).map
      (fun position => M position.1 position.2)).prod =
    ∏ position : Fin (d * d),
      M (finProdFinEquiv.symm position).1
        (finProdFinEquiv.symm position).2 ^ counts position := by
  simp [matrixCountPositions, List.map_flatten, List.prod_flatten,
    List.map_replicate, List.prod_replicate, List.prod_ofFn]

end SymPlGH.Problem.GraphMatrix
