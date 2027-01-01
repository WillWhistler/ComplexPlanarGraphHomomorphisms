module

public import SymPlGH.Algorithm.Pfaffian.GaussianSkewMatrixEdgeFamily
public import SymPlGH.Algorithm.Pfaffian.RowOperations

/-!
# Exact linearity in one consecutive Pfaffian pair entry

Adding a scalar to the `(0,1)` and `(1,0)` entries of a skew matrix
adds that scalar times the Pfaffian of its two-row tail. This is the
local recurrence behind the canonical-cup minor expansion; it uses
the proved first-row linearity and isolated-pair formula.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian.Gaussian

open SymPlGH.Algorithm.Pfaffian
open scoped Classical

/-- Replacing the first row of a skew matrix by itself leaves the matrix unchanged. -/
theorem replaceFirst_originalSkew
    {K : Type} [Field K]
    {n : ℕ}
    (matrix : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (hskew : ∀ i j, matrix j i = -matrix i j) :
    replaceFirst matrix (matrix 0) = matrix := by
  ext i j
  by_cases hi : i = 0
  · subst i
    simp [replaceFirst]
  by_cases hj : j = 0
  · subst j
    simp [replaceFirst, hi, hskew 0 i]
  · simp [replaceFirst, hi, hj]

/-- The first canonical cup entry is linear, with exact coefficient
the Pfaffian of the complementary tail matrix. -/
theorem pfaffian_firstCanonicalPairEntry_add
    {K : Type} [Field K] [CharZero K]
    {m : ℕ}
    (matrix : Matrix
      (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (hskew : ∀ i j, matrix j i = -matrix i j)
    (weight : K) :
    pfaffian
      (replaceFirst matrix
        (fun j => matrix 0 j +
          if j = 1 then weight else 0)) =
      pfaffian matrix +
        weight * pfaffian
          (fun i j : Fin (2 * m) =>
            matrix i.succ.succ j.succ.succ) := by
  let wireRow : Fin (2 * (m + 1)) → K :=
    fun j => if j = 1 then weight else 0
  have hwireZero : wireRow 0 = 0 := by
    simp [wireRow]
  have hmatrixZero : matrix 0 0 = 0 :=
    skew_diagonal_zero matrix hskew 0
  change pfaffian
      (replaceFirst matrix (matrix 0 + wireRow)) = _
  rw [pfaffian_replaceFirst_add
    matrix hskew (matrix 0) wireRow
    hmatrixZero hwireZero,
    replaceFirst_originalSkew matrix hskew]
  have hzero (j : Fin (2 * (m + 1)))
      (hj : j ≠ 1) :
      replaceFirst matrix wireRow 0 j = 0 := by
    simp [wireRow, hj]
  rw [pfaffian_isolated
    (replaceFirst matrix wireRow)
    (replaceFirst_skew matrix hskew wireRow hwireZero)
    hzero]
  simp [wireRow, replaceFirst_rest]

end SymPlGH.Algorithm.Pfaffian.Gaussian
