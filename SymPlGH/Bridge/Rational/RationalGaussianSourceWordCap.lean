module

public import SymPlGH.Complexity.Structured.RationalMatrixEntryBound
public import SymPlGH.Complexity.Structured.RationalMatrixGaussianSourceFold

/-!
# Gaussian matrix bounds in the complete public source word

The source-paid Gaussian fold reads an initial rank, a framed
matrix and a framed column schedule. The complete source encoding
dominates the matrix word, so a fixed monomial in matrix bits is
also paid by the physical source printer.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

/-- The matrix size is at most the source word size. -/
theorem rationalGaussianMatrixBits_le_sourceWord
    (rank : ℕ) (rows : List (List ℚ))
    (columns : List ℕ) :
    (listBitEncoding
      (listBitEncoding ratBitEncoding)).size rows ≤
      (inputEncoding
        (prodBitEncoding natBitEncoding
          (listBitEncoding
            (listBitEncoding ratBitEncoding)))
        natBitEncoding).size
          ((rank, rows), columns) := by
  simp only [inputEncoding, prodBitEncoding_size]
  omega

/-- The Gaussian matrix cap is at most the source cap. -/
theorem rationalGaussianMatrixCap_le_sourceCap
    (rank : ℕ) (rows : List (List ℚ))
    (columns : List ℕ)
    (current : ℕ × List (List ℚ))
    (hcurrent :
      (prodBitEncoding natBitEncoding
        (listBitEncoding
          (listBitEncoding ratBitEncoding))).size
            current ≤
        32768 *
          ((listBitEncoding
            (listBitEncoding ratBitEncoding)).size rows +
            1) ^ 4) :
    (prodBitEncoding natBitEncoding
      (listBitEncoding
        (listBitEncoding ratBitEncoding))).size
          current ≤
      32768 *
        ((inputEncoding
          (prodBitEncoding natBitEncoding
            (listBitEncoding
              (listBitEncoding ratBitEncoding)))
          natBitEncoding).size
            ((rank, rows), columns) + 1) ^ 4 := by
  have hmatrix :=
    rationalGaussianMatrixBits_le_sourceWord
      rank rows columns
  have hpow := Nat.pow_le_pow_left
    (Nat.add_le_add_right hmatrix 1) 4
  exact hcurrent.trans
    (Nat.mul_le_mul_left 32768 hpow)

end SymPlGH.Bridge
