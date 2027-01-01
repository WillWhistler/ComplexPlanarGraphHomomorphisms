module

public import SymPlGH.Core.Rational.RationalAugmentedMinorBitBound
public import SymPlGH.Complexity.Structured.RationalDivisionSize
public import Mathlib.Tactic.Linarith

/-!
# Source-relative bit bound for a Gaussian minor ratio

Any consecutive rational minors of the initial augmented matrix have
a quotient of polynomial canonical bit length, provided the base
minor is nonzero. This concerns the mathematical ratio. Identifying
every physical Gaussian entry with such a ratio is a separate
pivot-history theorem.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity.Structured

/-- The ratio of a minor of an augmented matrix to a nonzero minor of one less order has size at
    most `512` times the square of one more than the encoded matrix size. -/
theorem rationalAugmentedMinor_ratio_bitSize_le
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (k : ℕ) (horder : k + 1 ≤ m)
    (baseRows : Fin k → Fin m)
    (baseColumns : Fin k → Fin (n + 1))
    (extendedRows : Fin (k + 1) → Fin m)
    (extendedColumns : Fin (k + 1) → Fin (n + 1))
    (hbase : Matrix.det
      (fun i j : Fin k =>
        rationalAugmentedMatrix A b
          (baseRows i) (baseColumns j)) ≠ 0) :
    ratBitEncoding.size
      (Matrix.det
          (fun i j : Fin (k + 1) =>
            rationalAugmentedMatrix A b
              (extendedRows i) (extendedColumns j)) /
        Matrix.det
          (fun i j : Fin k =>
            rationalAugmentedMatrix A b
              (baseRows i) (baseColumns j))) ≤
      512 *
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
  let D := rationalAugmentedGlobalDenominator A b
  let numerator : ℤ :=
    Matrix.det
      (fun i j : Fin (k + 1) =>
        rationalAugmentedClearedEntry A b
          (extendedRows i) (extendedColumns j))
  let denominator : ℤ :=
    Matrix.det
      (fun i j : Fin k =>
        rationalAugmentedClearedEntry A b
          (baseRows i) (baseColumns j))
  have hnum :=
    rationalAugmentedClearedMinor_bitSize_le_sourceSquare
      A b (k + 1) horder
        extendedRows extendedColumns
  have hden :=
    rationalAugmentedClearedMinor_bitSize_le_sourceSquare
      A b k (Nat.le_trans (Nat.le_succ k) horder)
        baseRows baseColumns
  have hD :=
    rationalAugmentedGlobalDenominator_bitSize_le_encoding
      A b
  have hnumSize :=
    intBitEncoding_size_le_natAbs_add_one numerator
  have hdenSize :=
    intBitEncoding_size_le_natAbs_add_one denominator
  have hratio :=
    ratBitEncoding_size_int_div_nat_mul_int
      numerator denominator D
  change natBitEncoding.size numerator.natAbs ≤
    8 * (sourceBits + 1) ^ 2 at hnum
  change natBitEncoding.size denominator.natAbs ≤
    8 * (sourceBits + 1) ^ 2 at hden
  change natBitEncoding.size D ≤ 1 + sourceBits at hD
  rw [rationalAugmentedMinor_ratio A b k
    baseRows baseColumns extendedRows extendedColumns hbase]
  change ratBitEncoding.size
      ((numerator : ℚ) / ((D : ℚ) *
        (denominator : ℚ))) ≤
      512 * (sourceBits + 1) ^ 2
  nlinarith

end SymPlGH.Bridge
