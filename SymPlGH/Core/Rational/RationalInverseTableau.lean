module

public import SymPlGH.Core.Rational.RationalInverseRowOperationInvariant
public import Mathlib.Data.List.OfFn

/-!
# Rational two-block inverse tableau

An inverse tableau joins two square rational matrices along the
column axis. Simultaneous elementary row operations on its two
blocks agree entrywise with the corresponding operation on the
joined tableau.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical

variable {n : ℕ}

/-- Concatenate two square matrices by columns. -/
def rationalInverseTableau
    (left right : Matrix (Fin n) (Fin n) ℚ) :
    Matrix (Fin n) (Fin (n + n)) ℚ :=
  fun row => Fin.append (left row) (right row)

/-- Splitting any `2n`-column matrix into its two `n`-column blocks
and rejoining them returns the original matrix. -/
theorem rationalInverseTableau_split
    (A : Matrix (Fin n) (Fin (n + n)) ℚ) :
    rationalInverseTableau
        (A.submatrix id (Fin.castAdd n))
        (A.submatrix id (Fin.natAdd n)) = A := by
  ext row column
  induction column using Fin.addCases with
  | left column =>
      simp [rationalInverseTableau, Matrix.submatrix_apply]
  | right column =>
      simp only [rationalInverseTableau,
        Matrix.submatrix_apply, Fin.append_right,
        id_eq]

/-- Each row of the inverse tableau is the corresponding row of `left` followed by that of `right`. -/
theorem rationalInverseTableau_rowWord
    (left right : Matrix (Fin n) (Fin n) ℚ)
    (row : Fin n) :
    List.ofFn (rationalInverseTableau left right row) =
      List.ofFn (left row) ++ List.ofFn (right row) := by
  exact List.ofFn_fin_append (left row) (right row)

end SymPlGH.Core
