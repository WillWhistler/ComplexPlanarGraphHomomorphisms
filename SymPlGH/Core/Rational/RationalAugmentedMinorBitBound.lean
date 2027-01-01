module

public import SymPlGH.Core.IntegerMatrixDeterminantBitBound
public import SymPlGH.Core.Rational.RationalAugmentedGlobalDenominator
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Source-relative bit bound for cleared augmented minors

Every selected square minor of the integer-cleared augmented matrix
has a binary length bounded by its order times the complete original
framed matrix length, plus the factorial term. Row and column
indexing maps need not be injective for the bound.
-/

@[expose] public section

namespace SymPlGH.Core

open SymPlGH

/-- The cleared minor is the minor times a power of the denominator. -/
theorem rationalAugmentedClearedMinor_cast
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (k : ℕ)
    (rows : Fin k → Fin m)
    (columns : Fin k → Fin (n + 1)) :
    ((Matrix.det
      (fun i j : Fin k =>
        rationalAugmentedClearedEntry A b
          (rows i) (columns j)) : ℤ) : ℚ) =
      (rationalAugmentedGlobalDenominator A b : ℚ) ^ k *
        Matrix.det
          (fun i j : Fin k =>
            rationalAugmentedMatrix A b
              (rows i) (columns j)) := by
  let B : Matrix (Fin k) (Fin k) ℤ :=
    fun i j =>
      rationalAugmentedClearedEntry A b
        (rows i) (columns j)
  let R : Matrix (Fin k) (Fin k) ℚ :=
    fun i j =>
      rationalAugmentedMatrix A b
        (rows i) (columns j)
  have hmatrix :
      B.map (fun z : ℤ => (z : ℚ)) =
        (rationalAugmentedGlobalDenominator A b : ℚ) • R := by
    ext i j
    change (rationalAugmentedClearedEntry A b
        (rows i) (columns j) : ℚ) =
      (rationalAugmentedGlobalDenominator A b : ℚ) *
        rationalAugmentedMatrix A b
          (rows i) (columns j)
    exact rationalAugmentedClearedEntry_cast
      A b (rows i) (columns j)
  change (B.det : ℚ) =
    (rationalAugmentedGlobalDenominator A b : ℚ) ^ k *
      R.det
  rw [Int.cast_det, hmatrix, Matrix.det_smul]
  simp

/-- If the base minor of the augmented matrix is nonzero, the ratio of the extended to the base
    minor equals the ratio of the corresponding cleared integer minors divided by the global
    denominator. -/
theorem rationalAugmentedMinor_ratio
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (k : ℕ)
    (baseRows : Fin k → Fin m)
    (baseColumns : Fin k → Fin (n + 1))
    (extendedRows : Fin (k + 1) → Fin m)
    (extendedColumns : Fin (k + 1) → Fin (n + 1))
    (hbase : Matrix.det
      (fun i j : Fin k =>
        rationalAugmentedMatrix A b
          (baseRows i) (baseColumns j)) ≠ 0) :
    Matrix.det
        (fun i j : Fin (k + 1) =>
          rationalAugmentedMatrix A b
            (extendedRows i) (extendedColumns j)) /
      Matrix.det
        (fun i j : Fin k =>
          rationalAugmentedMatrix A b
            (baseRows i) (baseColumns j)) =
      ((Matrix.det
        (fun i j : Fin (k + 1) =>
          rationalAugmentedClearedEntry A b
            (extendedRows i) (extendedColumns j)) : ℤ) : ℚ) /
        ((rationalAugmentedGlobalDenominator A b : ℚ) *
          ((Matrix.det
            (fun i j : Fin k =>
              rationalAugmentedClearedEntry A b
                (baseRows i) (baseColumns j)) : ℤ) : ℚ)) := by
  have hD : (rationalAugmentedGlobalDenominator A b : ℚ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt
      (rationalAugmentedGlobalDenominator_pos A b)
  rw [rationalAugmentedClearedMinor_cast A b (k + 1)
      extendedRows extendedColumns,
    rationalAugmentedClearedMinor_cast A b k
      baseRows baseColumns]
  field_simp
  ring

/-- The bit size of a cleared minor is bounded by the square of the source size. -/
theorem rationalAugmentedClearedMinor_bitSize_le_sourceSquare
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (k : ℕ) (horder : k ≤ m)
    (rows : Fin k → Fin m)
    (columns : Fin k → Fin (n + 1)) :
    natBitEncoding.size
      (Matrix.det
        (fun i j : Fin k =>
          rationalAugmentedClearedEntry A b
            (rows i) (columns j))).natAbs ≤
      8 *
        ((listBitEncoding
          (listBitEncoding ratBitEncoding)).size
            (List.ofFn fun row : Fin m =>
              List.ofFn (rationalAugmentedMatrix A b row)) +
          1) ^ 2 := by
  let sourceBits :=
    (listBitEncoding
      (listBitEncoding ratBitEncoding)).size
        (List.ofFn fun row : Fin m =>
          List.ofFn (rationalAugmentedMatrix A b row))
  have hm : m ≤ sourceBits := by
    have h :=
      length_le_listBitEncodingSize
        (listBitEncoding ratBitEncoding)
        (List.ofFn fun row : Fin m =>
          List.ofFn (rationalAugmentedMatrix A b row))
    simpa only [List.length_ofFn] using h
  have hentry : ∀ i j : Fin k,
      intBitEncoding.size
        (rationalAugmentedClearedEntry A b
          (rows i) (columns j)) ≤
        2 + 2 * sourceBits := by
    intro i j
    exact rationalAugmentedClearedEntry_bitSize_le_source
      A b (rows i) (columns j)
  exact integerMatrix_det_bitSize_le_square k sourceBits
    (fun i j : Fin k =>
      rationalAugmentedClearedEntry A b
        (rows i) (columns j))
    (horder.trans hm) hentry

end SymPlGH.Core
