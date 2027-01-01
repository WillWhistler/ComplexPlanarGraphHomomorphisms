module

public import SymPlGH.Problem.DeterminantMatrixEncoding
public import SymPlGH.Complexity.PolynomialBound

/-!
# Encoded size of a selected matrix subtable

Every selected entry already appears in the original framed matrix word.
Selecting at most its dimension many rows and columns therefore produces
a polynomial-size word, even when the selections repeat indices. The
injective minor case follows directly.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Statement
open SymPlGH.Complexity

/-- The encoded size of a selected subtable of a presented matrix is bounded by the subtable size
    polynomial in the size of the whole matrix. -/
theorem presentationMatrix_subtable_size_le
    {d : ℕ} (P : Presentation d) (n k : ℕ)
    (M : Matrix (Fin n) (Fin n) P.K)
    (rows columns : Fin k → Fin n) :
    (presentationDeterminantMatrixEncoding P k).size
      (fun i j => M (rows i) (columns j)) ≤
      let W := (presentationDeterminantMatrixEncoding P n).size M
      2 * (k * (2 * (k * (W + 1) + 1) + 1) + 1) := by
  let W := (presentationDeterminantMatrixEncoding P n).size M
  have hentry (i j : Fin k) :
      P.bitEncoding.size (M (rows i) (columns j)) ≤ W :=
    presentationDeterminant_matrixEntry_size_le_encodingSize
      P n M (rows i) (columns j)
  have hrow (i : Fin k) :
      (finitePiBitEncoding (fun _ : Fin k => P.bitEncoding)).size
        (fun j => M (rows i) (columns j)) ≤
      2 * (k * (W + 1) + 1) := by
    exact finitePiBitEncoding_size_le
      (fun _ : Fin k => P.bitEncoding)
      (fun j => M (rows i) (columns j)) W
      (fun j => hentry i j)
  exact finitePiBitEncoding_size_le
    (fun _ : Fin k =>
      finitePiBitEncoding (fun _ : Fin k => P.bitEncoding))
    (fun i j => M (rows i) (columns j))
    (2 * (k * (W + 1) + 1)) hrow

/-- A polynomial depending only on the complete original matrix word. -/
noncomputable def matrixSubtableSizePolynomial : Polynomial ℕ :=
  2 * (Polynomial.X *
    (2 * (Polynomial.X * (Polynomial.X + 1) + 1) + 1) + 1)

/-- The matrix subtable size polynomial at `W` is `2 * (W * (2 * (W * (W + 1) + 1) + 1) + 1)`. -/
theorem matrixSubtableSizePolynomial_eval (W : ℕ) :
    matrixSubtableSizePolynomial.eval W =
      2 * (W * (2 * (W * (W + 1) + 1) + 1) + 1) := by
  simp [matrixSubtableSizePolynomial]

/-- A polynomial bound on the size of a submatrix table. -/
theorem presentationMatrix_subtable_size_le_polynomial
    {d : ℕ} (P : Presentation d) (n k : ℕ)
    (hk : k ≤ n)
    (M : Matrix (Fin n) (Fin n) P.K)
    (rows columns : Fin k → Fin n) :
    (presentationDeterminantMatrixEncoding P k).size
      (fun i j => M (rows i) (columns j)) ≤
      matrixSubtableSizePolynomial.eval
        ((presentationDeterminantMatrixEncoding P n).size M) := by
  let W := (presentationDeterminantMatrixEncoding P n).size M
  have hn : n ≤ W :=
    presentationDeterminant_dimension_le_encodingSize P n M
  have hkW : k ≤ W := hk.trans hn
  have hsize := presentationMatrix_subtable_size_le P n k M rows columns
  rw [matrixSubtableSizePolynomial_eval]
  dsimp only at hsize
  exact hsize.trans (by gcongr)

end SymPlGH.Problem
