module

public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveRationalization
public import SymPlGH.Problem.GraphMatrix.GraphMatrixProductRelationFiberReadout

/-!
# Rational relation table for an exact positive matrix

An injective real realization transfers the logarithmic lattice
construction to a fixed exact coefficient field. The resulting
positive rational table retains rank at least two and respects all
entry-product equalities of the exact table.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical
open SymPlGH.Core

/-- A strictly positive symmetric exact table of rank at least two
has a positive rational rank-two table preserving all its finite
multiplicative relations. -/
theorem exists_positive_rational_relation_table_of_exact
    {d : ℕ} {K : Type*} [Field K]
    (M : Matrix (Fin d) (Fin d) K)
    (realize : K →+* ℝ) (hinjective : Function.Injective realize)
    (hsymm : ∀ i j, M i j = M j i)
    (hpositive : ∀ i j, 0 < realize (M i j))
    (hrank : 2 ≤ M.rank) :
    ∃ B : Matrix (Fin d) (Fin d) ℚ,
      (∀ i j, B i j = B j i) ∧
      (∀ i j, 0 < B i j) ∧
      2 ≤ B.rank ∧
      ∀ left right : List (Fin d × Fin d),
        (left.map (fun p => M p.1 p.2)).prod =
          (right.map (fun p => M p.1 p.2)).prod →
        (left.map (fun p => B p.1 p.2)).prod =
          (right.map (fun p => B p.1 p.2)).prod := by
  let A : Matrix (Fin d) (Fin d) ℝ := M.map realize
  have hsymmA : ∀ i j, A i j = A j i := by
    intro i j
    simp only [A, Matrix.map_apply, hsymm]
  have hpositiveA : ∀ i j, 0 < A i j := hpositive
  have hrankA : 2 ≤ A.rank := by
    obtain ⟨i, k, j, ell, hminor⟩ :=
      exists_nonzero_rectangular_minor_of_rank_two M hrank
    apply rank_two_of_nonzero_rectangular_minor A i k j ell
    intro hminorA
    apply hminor
    apply hinjective
    simpa only [map_mul, A, Matrix.map_apply] using hminorA
  obtain ⟨coordinate, hsymmB, hpositiveB, hrankB, hrelation⟩ :=
    exists_positive_rational_relation_table A
      hsymmA hpositiveA hrankA
  let B := matrixCoordinateRationalWeight A coordinate
  refine ⟨B, hsymmB, hpositiveB, hrankB, ?_⟩
  intro left right hproduct
  have hrealProduct :
      (left.map (fun p => A p.1 p.2)).prod =
        (right.map (fun p => A p.1 p.2)).prod := by
    have hmapped := congrArg realize hproduct
    simpa only [map_list_prod, List.map_map, Function.comp_def,
      A, Matrix.map_apply] using hmapped
  exact hrelation left right hrealProduct

end SymPlGH.Problem.GraphMatrix
