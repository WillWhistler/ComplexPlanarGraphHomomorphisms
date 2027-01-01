module

public import SymPlGH.Complexity.TM2.BinaryCompressOne.Run

/-!
# Binary one-index compression: bit-complexity bounds

The exact machine count is bounded only by physical encoded lengths.  The
complete run fits `5X+2`, and the canonical output is no longer than the
original index word, hence no longer than the complete product input.
-/

@[expose] public section

namespace SymPlGH.Complexity.TM2BinaryCompressOne

open SymPlGH.Encoding.IndexRemoval

/-- Comparison still takes exactly two transitions per occupied padded
column. -/
theorem buildTime_eq_two_mul_length
    (borrow : Bool)
    (first second : List Bool) :
    buildTime first second =
      2 *
        (binaryDifferenceBits
          borrow first second).length :=
  TM2BinarySubtraction.buildTime_eq_two_mul_length
    borrow first second

/-- Either terminal route is bounded by three scans of the retained index
plus its fixed dispatch cost. -/
theorem finishTime_le
    (finalBorrow : Bool)
    (index : List Bool) :
    finishTime finalBorrow index ≤
      3 * index.length + 5 := by
  cases finalBorrow <;>
    simp [finishTime]
  omega

/-- The complete exact run fits `5X+2` in the public self-delimiting
product-input length. -/
theorem compressionTime_le
    (removed index : List Bool) :
    compressionTime removed index ≤
      5 *
          (prodBitEncoding
              bitstringEncoding bitstringEncoding).size
            (removed, index) +
        2 := by
  have build :=
    buildTime_eq_two_mul_length
      false removed index
  have digits :=
    binaryDifferenceBits_length_le
      false removed index
  have finish :=
    finishTime_le
      (binaryBorrowOut false removed index)
      index
  simp only [prodBitEncoding_size,
    bitstringEncoding_size]
  unfold compressionTime
  omega

/-- Displayed polynomial time majorant. -/
noncomputable def compressionTimePolynomial :
    Polynomial ℕ :=
  5 * Polynomial.X + 2

/-- The compression time polynomial evaluates to `5 n + 2`. -/
@[simp]
theorem compressionTimePolynomial_eval
    (inputLength : ℕ) :
    compressionTimePolynomial.eval inputLength =
      5 * inputLength + 2 := by
  simp [compressionTimePolynomial]

end SymPlGH.Complexity.TM2BinaryCompressOne
