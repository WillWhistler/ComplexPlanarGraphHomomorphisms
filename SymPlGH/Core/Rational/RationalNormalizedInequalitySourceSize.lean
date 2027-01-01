module

public import SymPlGH.Core.Rational.RationalNormalizedInequalityReal
public import SymPlGH.Core.Rational.RationalNormalizedPhaseISourceSize

/-!
# Input bounds for normalized LP inequality coefficients

The integer coefficients and right-hand sides of every named
inequality have polynomial binary size in the complete unit-augmented
rational source word. The bound includes zero-row systems because the
explicit unit row pays for the column count.
-/

@[expose] public section

namespace SymPlGH.Core

open SymPlGH.Complexity.Structured
open scoped Classical BigOperators

/-- Each original row's clearing denominator has quadratic encoded
size in the complete unit-augmented input word. -/
theorem rationalNormalized_rowDenominator_size_le
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (row : Fin m) :
    natBitEncoding.size
      (rationalRowDenominator Finset.univ (A row) (b row)) ≤
        2 * (rationalNormalizedUnitSourceBits A b + 1) ^ 2 := by
  let S := rationalNormalizedUnitSourceBits A b
  have hcolumns : n ≤ S :=
    rationalNormalizedUnitSourceBits_columns_le A b
  have hsum :
      (∑ j : Fin n, ratBitEncoding.size (A row j)) ≤
        n * S := by
    calc
      _ ≤ ∑ _j : Fin n, S := by
        apply Finset.sum_le_sum
        intro j _
        exact rationalNormalizedUnitSourceBits_coefficient_le
          A b row j
      _ = n * S := by simp
  have hD :
      natBitEncoding.size
        (rationalRowDenominator Finset.univ (A row) (b row)) ≤
          ratBitEncoding.size (b row) + 1 +
            ∑ j : Fin n, ratBitEncoding.size (A row j) := by
    simpa using
      (rationalRowDenominator_bitSize_le_input
        Finset.univ (A row) (b row))
  have hrhs := rationalNormalizedUnitSourceBits_rhs_le A b row
  have hproduct : n * S ≤ S * S :=
    Nat.mul_le_mul_right S hcolumns
  have hmajor :
      S + 1 + S * S ≤ 2 * (S + 1) ^ 2 := by
    nlinarith
  dsimp only [S] at *
  omega

/-- One cleared row coefficient has quadratic encoded size. -/
theorem rationalNormalized_clearedCoefficient_size_le
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (row : Fin m) (j : Fin n) :
    intBitEncoding.size
      (rationalMatrixClearedCoefficients A b row j) ≤
        4 * (rationalNormalizedUnitSourceBits A b + 1) ^ 2 := by
  let S := rationalNormalizedUnitSourceBits A b
  let D := rationalRowDenominator Finset.univ (A row) (b row)
  have hentry :=
    rationalClearedCoefficient_bitSize_le_input D (A row j)
  have hD := rationalNormalized_rowDenominator_size_le A b row
  have hA := rationalNormalizedUnitSourceBits_coefficient_le
    A b row j
  change intBitEncoding.size
    (rationalMatrixClearedCoefficients A b row j) ≤
      4 * (S + 1) ^ 2
  change intBitEncoding.size
    (rationalMatrixClearedCoefficients A b row j) ≤
      natBitEncoding.size D +
        ratBitEncoding.size (A row j) + 1 at hentry
  have hmajor :
      2 * (S + 1) ^ 2 + S + 1 ≤
        4 * (S + 1) ^ 2 := by nlinarith
  dsimp only [S, D] at *
  omega

/-- One cleared right-hand-side entry has the same bound. -/
theorem rationalNormalized_clearedRHS_size_le
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (row : Fin m) :
    intBitEncoding.size
      (rationalMatrixClearedRHS A b row) ≤
        4 * (rationalNormalizedUnitSourceBits A b + 1) ^ 2 := by
  let S := rationalNormalizedUnitSourceBits A b
  let D := rationalRowDenominator Finset.univ (A row) (b row)
  have hentry :=
    rationalClearedCoefficient_bitSize_le_input D (b row)
  have hD := rationalNormalized_rowDenominator_size_le A b row
  have hb := rationalNormalizedUnitSourceBits_rhs_le A b row
  change intBitEncoding.size
    (rationalMatrixClearedRHS A b row) ≤
      4 * (S + 1) ^ 2
  change intBitEncoding.size
    (rationalMatrixClearedRHS A b row) ≤
      natBitEncoding.size D +
        ratBitEncoding.size (b row) + 1 at hentry
  have hmajor :
      2 * (S + 1) ^ 2 + S + 1 ≤
        4 * (S + 1) ^ 2 := by nlinarith
  dsimp only [S, D] at *
  omega

/-- Negation changes the signed binary length by at most one bit. -/
theorem intBitEncoding_size_neg_le (value : ℤ) :
    intBitEncoding.size (-value) ≤
      intBitEncoding.size value + 1 := by
  have hneg := intBitEncoding_size_le_natAbs_add_one (-value)
  have hvalue := natAbs_size_le_intBitEncoding value
  rw [Int.natAbs_neg] at hneg
  omega

/-- Every named inequality coefficient has polynomial source size. -/
theorem normalizedInequalityCoefficients_size_le
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (c : NormalizedInequality m n)
    (j : Fin n) :
    intBitEncoding.size
      (normalizedInequalityCoefficients A b c j) ≤
        8 * (rationalNormalizedUnitSourceBits A b + 1) ^ 2 := by
  let S := rationalNormalizedUnitSourceBits A b
  have hpositive : 1 ≤ (S + 1) ^ 2 :=
    Nat.one_le_pow 2 (S + 1) (by omega)
  change intBitEncoding.size
    (normalizedInequalityCoefficients A b c j) ≤
      8 * (S + 1) ^ 2
  have hzero : intBitEncoding.size (0 : ℤ) = 1 := by decide
  have hone : intBitEncoding.size (1 : ℤ) = 2 := by decide
  have hnegone : intBitEncoding.size (-1 : ℤ) = 1 := by decide
  cases c with
  | coordinate k =>
      simp only [normalizedInequalityCoefficients]
      split_ifs <;> simp only [hzero, hnegone] <;> omega
  | rowUpper row =>
      have hentry := rationalNormalized_clearedCoefficient_size_le
        A b row j
      change intBitEncoding.size
        (rationalMatrixClearedCoefficients A b row j) ≤
          4 * (S + 1) ^ 2 at hentry
      exact hentry.trans (by omega)
  | rowLower row =>
      have hneg := intBitEncoding_size_neg_le
        (rationalMatrixClearedCoefficients A b row j)
      have hentry := rationalNormalized_clearedCoefficient_size_le
        A b row j
      change intBitEncoding.size
        (rationalMatrixClearedCoefficients A b row j) ≤
          4 * (S + 1) ^ 2 at hentry
      change intBitEncoding.size
        (-rationalMatrixClearedCoefficients A b row j) ≤
          8 * (S + 1) ^ 2
      omega
  | massUpper =>
      simp only [normalizedInequalityCoefficients, hone]
      omega
  | massLower =>
      simp only [normalizedInequalityCoefficients, hnegone]
      omega

/-- Every named inequality right-hand side has polynomial source
size, including its negative orientation. -/
theorem normalizedInequalityRHS_size_le
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (c : NormalizedInequality m n) :
    intBitEncoding.size
      (normalizedInequalityRHS A b c) ≤
        8 * (rationalNormalizedUnitSourceBits A b + 1) ^ 2 := by
  let S := rationalNormalizedUnitSourceBits A b
  have hpositive : 1 ≤ (S + 1) ^ 2 :=
    Nat.one_le_pow 2 (S + 1) (by omega)
  change intBitEncoding.size
    (normalizedInequalityRHS A b c) ≤
      8 * (S + 1) ^ 2
  have hzero : intBitEncoding.size (0 : ℤ) = 1 := by decide
  have hone : intBitEncoding.size (1 : ℤ) = 2 := by decide
  have hnegone : intBitEncoding.size (-1 : ℤ) = 1 := by decide
  cases c with
  | coordinate j =>
      simp only [normalizedInequalityRHS, hzero]
      omega
  | rowUpper row =>
      have hentry := rationalNormalized_clearedRHS_size_le
        A b row
      change intBitEncoding.size
        (rationalMatrixClearedRHS A b row) ≤
          4 * (S + 1) ^ 2 at hentry
      exact hentry.trans (by omega)
  | rowLower row =>
      have hneg := intBitEncoding_size_neg_le
        (rationalMatrixClearedRHS A b row)
      have hentry := rationalNormalized_clearedRHS_size_le
        A b row
      change intBitEncoding.size
        (rationalMatrixClearedRHS A b row) ≤
          4 * (S + 1) ^ 2 at hentry
      change intBitEncoding.size
        (-rationalMatrixClearedRHS A b row) ≤
          8 * (S + 1) ^ 2
      omega
  | massUpper =>
      simp only [normalizedInequalityRHS, hone]
      omega
  | massLower =>
      simp only [normalizedInequalityRHS, hnegone]
      omega

/-- The rational absolute-coefficient scale of one cleared row has
cubic source size. -/
theorem rationalNormalized_clearedRowScale_size_le
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (row : Fin m) :
    ratBitEncoding.size
      (∑ j : Fin n,
        |(rationalMatrixClearedCoefficients A b row j : ℚ)|) ≤
          256 * (rationalNormalizedUnitSourceBits A b + 1) ^ 3 := by
  let S := rationalNormalizedUnitSourceBits A b
  let T := S + 1
  have hcolumns : n ≤ T := by
    have h := rationalNormalizedUnitSourceBits_columns_le A b
    omega
  have hcell (j : Fin n) :
      ratBitEncoding.size
        |(rationalMatrixClearedCoefficients A b row j : ℚ)| ≤
          24 * T ^ 2 + 9 := by
    have habs := ratBitEncoding_size_abs_le
      (rationalMatrixClearedCoefficients A b row j : ℚ)
    have hcast := ratBitEncoding_size_intCast
      (rationalMatrixClearedCoefficients A b row j)
    have hentry := rationalNormalized_clearedCoefficient_size_le
      A b row j
    change intBitEncoding.size
      (rationalMatrixClearedCoefficients A b row j) ≤
        4 * T ^ 2 at hentry
    omega
  have hsum :
      (∑ j : Fin n,
        ratBitEncoding.size
          |(rationalMatrixClearedCoefficients A b row j : ℚ)|) ≤
            n * (24 * T ^ 2 + 9) := by
    calc
      _ ≤ ∑ _j : Fin n, (24 * T ^ 2 + 9) := by
        apply Finset.sum_le_sum
        intro j _
        exact hcell j
      _ = n * (24 * T ^ 2 + 9) := by simp
  have hsumSize :=
    ratBitEncoding_size_finset_sum_le
      (Finset.univ : Finset (Fin n))
      (fun j =>
        |(rationalMatrixClearedCoefficients A b row j : ℚ)|)
  have hsumSize' :
      ratBitEncoding.size
        (∑ j : Fin n,
          |(rationalMatrixClearedCoefficients A b row j : ℚ)|) ≤
      3 *
        ((∑ j : Fin n,
          ratBitEncoding.size
            |(rationalMatrixClearedCoefficients A b row j : ℚ)|) +
            2 * n + 1) + 3 := by
    simpa using hsumSize
  have hproduct :
      n * (24 * T ^ 2 + 9) ≤
        T * (24 * T ^ 2 + 9) :=
    Nat.mul_le_mul_right _ hcolumns
  have hT : 1 ≤ T := by dsimp [T]; omega
  have hcube : T ≤ T ^ 3 := by
    have hsq : 1 ≤ T ^ 2 :=
      Nat.one_le_pow 2 T hT
    calc
      T = T * 1 := by omega
      _ ≤ T * T ^ 2 := Nat.mul_le_mul_left T hsq
      _ = T ^ 3 := by ring
  have hone : 1 ≤ T ^ 3 :=
    Nat.one_le_pow 3 T hT
  have hmajor :
      3 * (T * (24 * T ^ 2 + 9) + 2 * T + 1) + 3 ≤
        256 * T ^ 3 := by
    calc
      _ = 72 * T ^ 3 + 33 * T + 6 := by ring
      _ ≤ 111 * T ^ 3 := by omega
      _ ≤ 256 * T ^ 3 := by omega
  change ratBitEncoding.size
      (∑ j : Fin n,
        |(rationalMatrixClearedCoefficients A b row j : ℚ)|) ≤
      256 * T ^ 3
  omega

/-- Every named inequality's rational relaxation scale has cubic
source size. -/
theorem normalizedInequalityScale_size_le
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (c : NormalizedInequality m n) :
    ratBitEncoding.size (normalizedInequalityScale A b c) ≤
      256 * (rationalNormalizedUnitSourceBits A b + 1) ^ 3 := by
  let S := rationalNormalizedUnitSourceBits A b
  let T := S + 1
  have hT : 1 ≤ T := by dsimp [T]; omega
  have hcube : T ≤ T ^ 3 := by
    have hsq : 1 ≤ T ^ 2 := Nat.one_le_pow 2 T hT
    calc
      T = T * 1 := by omega
      _ ≤ T * T ^ 2 := Nat.mul_le_mul_left T hsq
      _ = T ^ 3 := by ring
  have hone : 1 ≤ T ^ 3 := Nat.one_le_pow 3 T hT
  change ratBitEncoding.size
    (normalizedInequalityScale A b c) ≤ 256 * T ^ 3
  cases c with
  | coordinate j =>
      change ratBitEncoding.size (1 : ℚ) ≤ 256 * T ^ 3
      have hsize : ratBitEncoding.size (1 : ℚ) = 6 := by decide
      omega
  | rowUpper row =>
      exact rationalNormalized_clearedRowScale_size_le
        A b row
  | rowLower row =>
      exact rationalNormalized_clearedRowScale_size_le
        A b row
  | massUpper =>
      change ratBitEncoding.size (n : ℚ) ≤ 256 * T ^ 3
      rw [ratBitEncoding_size_natCast]
      have hn : n ≤ T := by
        have h := rationalNormalizedUnitSourceBits_columns_le A b
        omega
      have hsize := natSize_le_self n
      rw [natBitEncoding_size_eq_natSize]
      omega
  | massLower =>
      change ratBitEncoding.size (n : ℚ) ≤ 256 * T ^ 3
      rw [ratBitEncoding_size_natCast]
      have hn : n ≤ T := by
        have h := rationalNormalizedUnitSourceBits_columns_le A b
        omega
      have hsize := natSize_le_self n
      rw [natBitEncoding_size_eq_natSize]
      omega

end SymPlGH.Core
