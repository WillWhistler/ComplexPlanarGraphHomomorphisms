module

public import SymPlGH.Algorithm.Pfaffian.BorderedSchurEntry

/-!
# Schur-complement entries as bordered minors

The bordered determinant formula also applies when the residual block has
many rows and columns: select one row and one column, then form the bordered
minor of the original block matrix. This is the entrywise form needed to
bound intermediate elimination values by minors of the initial matrix.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open scoped Matrix

/-- Choose the leading block together with one residual row of a block
matrix. -/
def borderedRowSelector {ι κ : Type*} (row : κ) :
    Sum ι Unit → Sum ι κ :=
  Sum.elim Sum.inl (fun _ => Sum.inr row)

/-- Choose the leading block together with one residual column. -/
def borderedColumnSelector {ι κ : Type*} (column : κ) :
    Sum ι Unit → Sum ι κ :=
  Sum.elim Sum.inl (fun _ => Sum.inr column)

/-- The block matrix bordered by one row and one column is a submatrix of the full block matrix. -/
theorem borderedBlock_eq_submatrix
    {ι κ K : Type*}
    (A : Matrix ι ι K) (B : Matrix ι κ K)
    (C : Matrix κ ι K) (D : Matrix κ κ K)
    (row column : κ) :
    Matrix.fromBlocks A
        (fun i (_ : Unit) => B i column)
        (fun (_ : Unit) i => C row i)
        (fun (_ _ : Unit) => D row column) =
      (Matrix.fromBlocks A B C D).submatrix
        (borderedRowSelector row)
        (borderedColumnSelector column) := by
  ext x y
  cases x <;> cases y <;>
    simp [borderedRowSelector, borderedColumnSelector,
      Matrix.fromBlocks, Matrix.submatrix_apply]

/-- An entry of the Schur complement is the bordered determinant divided by `det A`. -/
theorem schurComplementEntry_eq_borderedDet_div
    {ι κ K : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [Field K]
    (A : Matrix ι ι K) [Invertible A]
    (B : Matrix ι κ K) (C : Matrix κ ι K)
    (D : Matrix κ κ K) (row column : κ) :
    (D - C * ⅟A * B) row column =
      (Matrix.fromBlocks A
        (fun i (_ : Unit) => B i column)
        (fun (_ : Unit) i => C row i)
        (fun (_ _ : Unit) => D row column)).det / A.det := by
  have h := borderedSchurEntry_eq_det_div A
    (fun i (_ : Unit) => B i column)
    (fun (_ : Unit) i => C row i)
    (fun (_ _ : Unit) => D row column)
  convert h using 1
  change D row column - (C * ⅟A * B) row column =
    D row column -
      ((show Matrix Unit ι K from
          fun (_ : Unit) i => C row i) * ⅟A *
        (show Matrix ι Unit K from
          fun i (_ : Unit) => B i column)) () ()
  congr 1

/-- A Schur entry is the quotient of an original block-matrix bordered
minor and its leading principal minor. -/
theorem schurComplementEntry_eq_submatrixDet_div
    {ι κ K : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [Field K]
    (A : Matrix ι ι K) [Invertible A]
    (B : Matrix ι κ K) (C : Matrix κ ι K)
    (D : Matrix κ κ K) (row column : κ) :
    (D - C * ⅟A * B) row column =
      ((Matrix.fromBlocks A B C D).submatrix
        (borderedRowSelector row)
        (borderedColumnSelector column)).det / A.det := by
  rw [← borderedBlock_eq_submatrix A B C D row column]
  exact schurComplementEntry_eq_borderedDet_div
    A B C D row column

/-- Both numerator and denominator are selected determinants of the same
original block matrix. The selectors are explicit, so a later encoded-size
argument can bound them uniformly even when a pivot scan chooses indices. -/
theorem schurComplementEntry_eq_twoSubmatrixDets_div
    {ι κ K : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [Field K]
    (A : Matrix ι ι K) [Invertible A]
    (B : Matrix ι κ K) (C : Matrix κ ι K)
    (D : Matrix κ κ K) (row column : κ) :
    (D - C * ⅟A * B) row column =
      ((Matrix.fromBlocks A B C D).submatrix
        (borderedRowSelector row)
        (borderedColumnSelector column)).det /
      ((Matrix.fromBlocks A B C D).submatrix
        Sum.inl Sum.inl).det := by
  rw [schurComplementEntry_eq_submatrixDet_div]
  congr 1

end SymPlGH.Algorithm.Pfaffian
