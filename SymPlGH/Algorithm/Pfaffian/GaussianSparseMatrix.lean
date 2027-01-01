module

public import SymPlGH.Core.GaussianFockPresentation
public import SymPlGH.Problem.Matching.MatchingNumericSkewMatrixProgram

/-!
Sparse skew matrices from lists of signed edge records: the off-diagonality condition on an edge
list, the skew matrix `sparseQuadraticMatrix` it represents, and its skew-symmetry.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian.Gaussian

open SymPlGH.Problem.Matching
open SymPlGH.Algorithm.Pfaffian
open scoped Classical

/-- No edge of the list is a loop. -/
def EdgeListOffDiagonal {K : Type}
    (edges : List (NumericWeightedEdge K)) : Prop :=
  ∀ edge ∈ edges, edge.1.1 ≠ edge.1.2

/-- An appended edge list is off-diagonal exactly when both parts are. -/
theorem edgeListOffDiagonal_append
    {K : Type}
    (localEdges wire : List (NumericWeightedEdge K)) :
    EdgeListOffDiagonal (localEdges ++ wire) ↔
      EdgeListOffDiagonal localEdges ∧
        EdgeListOffDiagonal wire := by
  constructor
  · intro h
    constructor
    · intro edge hedge
      exact h edge (List.mem_append.mpr (Or.inl hedge))
    · intro edge hedge
      exact h edge (List.mem_append.mpr (Or.inr hedge))
  · rintro ⟨hl, hr⟩ edge hedge
    rcases List.mem_append.mp hedge with h | h
    · exact hl edge h
    · exact hr edge h

/-- The skew term of an off-diagonal edge changes sign when the cell is transposed. -/
theorem numericSkewEdgeTerm_swap_of_offDiagonal
    {K : Type} [AddGroup K]
    (edge : NumericWeightedEdge K)
    (hne : edge.1.1 ≠ edge.1.2)
    (i j : ℕ) :
    numericSkewEdgeTerm (j, i) edge =
      -numericSkewEdgeTerm (i, j) edge := by
  by_cases hforward : i = edge.1.1 ∧ j = edge.1.2
  · rcases hforward with ⟨rfl, rfl⟩
    simp [numericSkewEdgeTerm, hne, hne.symm]
  · by_cases hreverse :
        i = edge.1.2 ∧ j = edge.1.1
    · rcases hreverse with ⟨rfl, rfl⟩
      simp [numericSkewEdgeTerm, hne, hne.symm]
    · have hforward' :
          ¬(j = edge.1.1 ∧ i = edge.1.2) := by
        rintro ⟨hj, hi⟩
        exact hreverse ⟨hi, hj⟩
      have hreverse' :
          ¬(j = edge.1.2 ∧ i = edge.1.1) := by
        rintro ⟨hj, hi⟩
        exact hforward ⟨hi, hj⟩
      simp [numericSkewEdgeTerm, hforward,
        hreverse, hforward', hreverse']

/-- For off-diagonal edge lists, swapping the cell negates the skew entry. -/
theorem numericSkewCell_swap_of_offDiagonal
    {K : Type} [AddCommGroup K]
    (edges : List (NumericWeightedEdge K))
    (hoff : EdgeListOffDiagonal edges)
    (i j : ℕ) :
    numericSkewCell (j, i) edges =
      -numericSkewCell (i, j) edges := by
  induction edges with
  | nil => simp [numericSkewCell]
  | cons edge rest ih =>
      have hedge := hoff edge (by simp)
      have hrest : EdgeListOffDiagonal rest := by
        intro item hitem
        exact hoff item (by simp [hitem])
      have htail := ih hrest
      change (List.map (numericSkewEdgeTerm (j, i)) rest).sum =
        -(List.map (numericSkewEdgeTerm (i, j)) rest).sum
          at htail
      simp only [numericSkewCell, List.map_cons,
        List.sum_cons]
      rw [numericSkewEdgeTerm_swap_of_offDiagonal
        edge hedge i j, htail]
      abel

/-- The skew matrix represented by physical signed edge records on a
canonical range of `2m` modes. -/
def sparseQuadraticMatrix
    {K : Type} [AddCommGroup K]
    (m : ℕ)
    (edges : List (NumericWeightedEdge K)) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) K :=
  fun i j => numericSkewCell (i.val, j.val) edges

/-- The sparse matrix of an off-diagonal edge list is skew-symmetric. -/
theorem sparseQuadraticMatrix_skew
    {K : Type} [AddCommGroup K]
    (m : ℕ)
    (edges : List (NumericWeightedEdge K))
    (hoff : EdgeListOffDiagonal edges)
    (i j : Fin (2 * m)) :
    sparseQuadraticMatrix m edges j i =
      -sparseQuadraticMatrix m edges i j :=
  numericSkewCell_swap_of_offDiagonal
    edges hoff i.val j.val

/-- The sparse matrix of an appended edge list is the sum of the matrices of the parts. -/
theorem sparseQuadraticMatrix_append
    {K : Type} [AddCommGroup K]
    (m : ℕ)
    (localEdges wire : List (NumericWeightedEdge K)) :
    sparseQuadraticMatrix m (localEdges ++ wire) =
      sparseQuadraticMatrix m localEdges +
        sparseQuadraticMatrix m wire := by
  ext i j
  simp [sparseQuadraticMatrix, numericSkewCell,
    List.map_append, List.sum_append, Matrix.add_apply]

/-- The skew rows over `0, …, 2m - 1` are the rows of the sparse quadratic matrix. -/
theorem numericSkewRows_range_eq_sparseQuadraticMatrix
    {K : Type} [AddCommGroup K]
    (m : ℕ)
    (edges : List (NumericWeightedEdge K)) :
    numericSkewRows (List.range (2 * m)) edges =
      SymPlGH.Problem.presentationMatrixRows
        (sparseQuadraticMatrix m edges) := by
  have hrange : List.range (2 * m) =
      List.ofFn (fun index : Fin (2 * m) => index.val) := by
    rw [List.ofFn_eq_map,
      List.map_coe_finRange_eq_range]
  rw [hrange]
  simp only [numericSkewRows, numericSkewRow,
    SymPlGH.Problem.presentationMatrixRows,
    List.map_ofFn]
  rfl

end SymPlGH.Algorithm.Pfaffian.Gaussian
