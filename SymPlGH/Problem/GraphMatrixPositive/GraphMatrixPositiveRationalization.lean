module

public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveLogWeightRelations

/-!
# Rational powers from integer log coordinates

A coordinate of the log lattice replaces each positive real entry by
a positive rational power of two. Equal products of original entries
remain equal after replacement. A coordinate detecting a nonzero log
minor gives a rational table of rank at least two.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical

/-- Rational table obtained by sending each integral log coordinate
to the corresponding power of two. -/
noncomputable def matrixCoordinateRationalWeight
    {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (coordinate : matrixLogLattice A →ₗ[ℤ] ℤ) :
    Matrix (Fin d) (Fin d) ℚ :=
  fun i j => (2 : ℚ) ^ matrixCoordinateWeight A coordinate i j

/-- Every coordinate rational weight is positive. -/
theorem matrixCoordinateRationalWeight_pos
    {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (coordinate : matrixLogLattice A →ₗ[ℤ] ℤ)
    (i j : Fin d) :
    0 < matrixCoordinateRationalWeight A coordinate i j := by
  exact zpow_pos (by norm_num : (0 : ℚ) < 2) _

/-- The coordinate rational weight is symmetric. -/
theorem matrixCoordinateRationalWeight_symm
    {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hsymm : ∀ i j, A i j = A j i)
    (coordinate : matrixLogLattice A →ₗ[ℤ] ℤ)
    (i j : Fin d) :
    matrixCoordinateRationalWeight A coordinate i j =
      matrixCoordinateRationalWeight A coordinate j i := by
  have hentry : matrixLogEntry A i j = matrixLogEntry A j i := by
    apply Subtype.ext
    simp only [matrixLogEntry_val, hsymm i j]
  simp only [matrixCoordinateRationalWeight, matrixCoordinateWeight,
    congrArg coordinate hentry]

private theorem list_prod_two_zpow (weights : List ℤ) :
    (weights.map (fun weight => (2 : ℚ) ^ weight)).prod =
      (2 : ℚ) ^ weights.sum := by
  induction weights with
  | nil => simp
  | cons weight rest ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, ih]
      exact (zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0) weight rest.sum).symm

/-- Every product equality of the original positive table survives
the rational replacement, for lists with repeated entries. -/
theorem matrixCoordinateRationalWeight_product_relation
    {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hpositive : ∀ i j, 0 < A i j)
    (coordinate : matrixLogLattice A →ₗ[ℤ] ℤ)
    (left right : List (Fin d × Fin d))
    (hproduct :
      (left.map (fun p => A p.1 p.2)).prod =
        (right.map (fun p => A p.1 p.2)).prod) :
    (left.map (fun p =>
      matrixCoordinateRationalWeight A coordinate p.1 p.2)).prod =
      (right.map (fun p =>
        matrixCoordinateRationalWeight A coordinate p.1 p.2)).prod := by
  have hsum := matrixCoordinateWeight_sum_eq_of_product_eq
    A hpositive coordinate left right hproduct
  have hrewrite (entries : List (Fin d × Fin d)) :
      (entries.map (fun p =>
        matrixCoordinateRationalWeight A coordinate p.1 p.2)).prod =
        (2 : ℚ) ^
          (entries.map (fun p =>
            matrixCoordinateWeight A coordinate p.1 p.2)).sum := by
    simpa only [matrixCoordinateRationalWeight, List.map_map,
      Function.comp_def] using
      list_prod_two_zpow
        (entries.map (fun p => matrixCoordinateWeight A coordinate p.1 p.2))
  rw [hrewrite left, hrewrite right, hsum]

/-- A nonzero additive minor of the integer weight table gives a
nonzero multiplicative minor in the rational table. -/
theorem matrixCoordinateRationalWeight_rank_two_of_minor
    {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (coordinate : matrixLogLattice A →ₗ[ℤ] ℤ)
    (i k j ell : Fin d)
    (hminor :
      matrixCoordinateWeight A coordinate i j +
        matrixCoordinateWeight A coordinate k ell ≠
      matrixCoordinateWeight A coordinate i ell +
        matrixCoordinateWeight A coordinate k j) :
    2 ≤ (matrixCoordinateRationalWeight A coordinate).rank := by
  apply rank_two_of_nonzero_rectangular_minor
    (matrixCoordinateRationalWeight A coordinate) i k j ell
  intro heq
  have hpow :
      (2 : ℚ) ^
          (matrixCoordinateWeight A coordinate i j +
            matrixCoordinateWeight A coordinate k ell) =
        (2 : ℚ) ^
          (matrixCoordinateWeight A coordinate i ell +
            matrixCoordinateWeight A coordinate k j) := by
    simpa only [matrixCoordinateRationalWeight,
      zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)] using heq
  exact hminor ((zpow_right_injective₀
    (by norm_num : (0 : ℚ) < 2)
    (by norm_num : (2 : ℚ) ≠ 1)) hpow)

/-- Any symmetric strictly positive rank-two real table admits a
symmetric strictly positive rational table of rank at least two whose
entry-product relations include all relations of the original table. -/
theorem exists_positive_rational_relation_table
    {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hsymm : ∀ i j, A i j = A j i)
    (hpositive : ∀ i j, 0 < A i j)
    (hrank : 2 ≤ A.rank) :
    ∃ coordinate : matrixLogLattice A →ₗ[ℤ] ℤ,
      let B := matrixCoordinateRationalWeight A coordinate
      (∀ i j, B i j = B j i) ∧
      (∀ i j, 0 < B i j) ∧
      2 ≤ B.rank ∧
      ∀ left right : List (Fin d × Fin d),
        (left.map (fun p => A p.1 p.2)).prod =
          (right.map (fun p => A p.1 p.2)).prod →
        (left.map (fun p => B p.1 p.2)).prod =
          (right.map (fun p => B p.1 p.2)).prod := by
  obtain ⟨coordinate, hsymmWeight, i, k, j, ell, hminor⟩ :=
    exists_symmetric_integer_weight_minor A hsymm hpositive hrank
  refine ⟨coordinate, ?_, ?_, ?_, ?_⟩
  · exact matrixCoordinateRationalWeight_symm A hsymm coordinate
  · exact matrixCoordinateRationalWeight_pos A coordinate
  · exact matrixCoordinateRationalWeight_rank_two_of_minor
      A coordinate i k j ell hminor
  · intro left right hproduct
    exact matrixCoordinateRationalWeight_product_relation
      A hpositive coordinate left right hproduct

end SymPlGH.Problem.GraphMatrix
