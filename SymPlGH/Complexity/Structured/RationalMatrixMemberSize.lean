module

public import SymPlGH.Complexity.Structured.RationalMatrixSuffixEliminationProgram
public import SymPlGH.Encoding.ListSizeMonotone

/-!
# Encoded size of a physical rational matrix member

Every row and cell physically present in a framed rational matrix
fits in the original matrix word. These inequalities are the basic
source-relative inputs for one-column elimination bit bounds.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- Each row of a rational matrix has encoded size at most that of the matrix. -/
theorem rationalMatrixRowSize_le
    (rows : List (List ℚ)) (row : ℕ)
    (hrow : row < rows.length) :
    (listBitEncoding ratBitEncoding).size rows[row] ≤
      (listBitEncoding
        (listBitEncoding ratBitEncoding)).size rows :=
  SymPlGH.bitEncoding_size_le_listBitEncoding_size_of_mem
    (listBitEncoding ratBitEncoding) rows rows[row]
      (List.getElem_mem hrow)

/-- Each entry of a rational matrix has encoded size at most that of the matrix. -/
theorem rationalMatrixCellSize_le
    (rows : List (List ℚ)) (row column : ℕ)
    (hrow : row < rows.length)
    (hcolumn : column < rows[row].length) :
    ratBitEncoding.size rows[row][column] ≤
      (listBitEncoding
        (listBitEncoding ratBitEncoding)).size rows := by
  have hcell :=
    SymPlGH.bitEncoding_size_le_listBitEncoding_size_of_mem
      ratBitEncoding rows[row] rows[row][column]
        (List.getElem_mem hcolumn)
  exact hcell.trans (rationalMatrixRowSize_le rows row hrow)

/-- The number of rows of a rational matrix is at most its encoded size. -/
theorem rationalMatrixRowCount_le_size
    (rows : List (List ℚ)) :
    rows.length ≤
      (listBitEncoding
        (listBitEncoding ratBitEncoding)).size rows :=
  SymPlGH.length_le_listBitEncodingSize
    (listBitEncoding ratBitEncoding) rows

/-- The negated elimination coefficient has one fixed polynomial bit
bound in the entire original matrix word. -/
theorem rational_matrix_neg_cell_source_bound :
    ∃ constant exponent : ℕ,
      ∀ (rows : List (List ℚ))
        (row column : ℕ)
        (hrow : row < rows.length)
        (hcolumn : column < rows[row].length),
      ratBitEncoding.size (-rows[row][column]) ≤
        constant *
          ((listBitEncoding
            (listBitEncoding ratBitEncoding)).size rows + 1) ^
              exponent := by
  obtain ⟨constant, exponent, hneg⟩ :=
    rationalNegation.outputSize
  refine ⟨constant, exponent, ?_⟩
  intro rows row column hrow hcolumn
  have hcell := rationalMatrixCellSize_le
    rows row column hrow hcolumn
  have hword := hneg rows[row][column]
  change ratBitEncoding.size
      (rationalNegation.run rows[row][column]) ≤
    constant *
      (ratBitEncoding.size rows[row][column] + 1) ^ exponent
    at hword
  rw [rationalNegation_run] at hword
  exact hword.trans
    (Nat.mul_le_mul_left constant
      (Nat.pow_le_pow_left
        (Nat.add_le_add_right hcell 1) exponent))

end SymPlGH.Complexity.Structured
