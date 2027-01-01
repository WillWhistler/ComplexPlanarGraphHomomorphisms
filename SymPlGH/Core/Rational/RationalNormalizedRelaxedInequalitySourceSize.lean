module

public import SymPlGH.Core.Rational.RationalNormalizedInequalitySourceSize

/-!
# Source size of the half-gap inequality right-hand sides

Every relaxed inequality has an integer coefficient row and a rational
right-hand side. At half the input-relative gap, the complete scalar
data of each row have polynomial binary size in the unit-augmented
original source word.
-/

@[expose] public section

namespace SymPlGH.Core

open SymPlGH.Complexity.Structured
open Matrix

/-- The rational right-hand side of a named inequality at the
input-relative half-gap tolerance. -/
def normalizedInequalityHalfGapRHS
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (c : NormalizedInequality m n) : ℚ :=
  (normalizedInequalityRHS A b c : ℚ) +
    (rationalNormalizedInputGap A b / 2) *
      normalizedInequalityScale A b c

/-- The real row scale is exactly the cast of the canonical rational
row scale. -/
theorem normalizedInequalityScaleReal_eq_cast
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (c : NormalizedInequality m n) :
    normalizedInequalityScaleReal A b c =
      (normalizedInequalityScale A b c : ℝ) := by
  cases c <;>
    simp [normalizedInequalityScaleReal,
      normalizedInequalityScale, Rat.cast_sum,
      Rat.cast_abs, Rat.cast_intCast]

/-- The source-sized rational right-hand side casts to precisely the
real right-hand side used by the finite inequality semantics. -/
theorem normalizedInequalityHalfGapRHS_real_cast
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (c : NormalizedInequality m n) :
    (normalizedInequalityHalfGapRHS A b c : ℝ) =
      (normalizedInequalityRHS A b c : ℝ) +
        ((rationalNormalizedInputGap A b / 2 : ℚ) : ℝ) *
          normalizedInequalityScaleReal A b c := by
  rw [normalizedInequalityScaleReal_eq_cast]
  simp only [normalizedInequalityHalfGapRHS,
    Rat.cast_add, Rat.cast_mul, Rat.cast_intCast]

/-- The half-gap tolerance itself has a polynomial canonical rational
encoding. -/
theorem rationalNormalizedHalfInputGap_size_le
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    ratBitEncoding.size (rationalNormalizedInputGap A b / 2) ≤
      1024 *
        ((16777216 *
          (rationalNormalizedUnitSourceBits A b + 1) ^ 5 + 1) ^ 2 + 1) := by
  let S := rationalNormalizedUnitSourceBits A b
  let P := 16777216 * (S + 1) ^ 5 + 1
  have hdiv := ratBitEncoding_size_div_le
    (rationalNormalizedInputGap A b) (2 : ℚ)
  have htwo : ratBitEncoding.size (2 : ℚ) = 8 := by decide
  rw [htwo] at hdiv
  have hgap := rationalNormalizedInputGap_size_le A b
  change ratBitEncoding.size (rationalNormalizedInputGap A b) ≤
    256 * P ^ 2 at hgap
  change ratBitEncoding.size
    (rationalNormalizedInputGap A b / 2) ≤
      1024 * (P ^ 2 + 1)
  omega

/-- The complete rational right-hand side of any named half-gap
inequality has polynomial canonical encoding size. -/
theorem normalizedInequalityHalfGapRHS_size_le
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (c : NormalizedInequality m n) :
    ratBitEncoding.size
      (normalizedInequalityHalfGapRHS A b c) ≤
      32768 *
        ((16777216 *
          (rationalNormalizedUnitSourceBits A b + 1) ^ 5 + 1) ^ 2 +
          (rationalNormalizedUnitSourceBits A b + 1) ^ 3 +
          (rationalNormalizedUnitSourceBits A b + 1) ^ 2 + 1) := by
  let S := rationalNormalizedUnitSourceBits A b
  let T := S + 1
  let P := 16777216 * T ^ 5 + 1
  let rhs := normalizedInequalityRHS A b c
  let scale := normalizedInequalityScale A b c
  let half := rationalNormalizedInputGap A b / 2
  have hhalf := rationalNormalizedHalfInputGap_size_le A b
  change ratBitEncoding.size half ≤
    1024 * (P ^ 2 + 1) at hhalf
  have hscale := normalizedInequalityScale_size_le A b c
  change ratBitEncoding.size scale ≤ 256 * T ^ 3 at hscale
  have hrhs := normalizedInequalityRHS_size_le A b c
  change intBitEncoding.size rhs ≤ 8 * T ^ 2 at hrhs
  have hcast := ratBitEncoding_size_intCast rhs
  have hmul := ratBitEncoding_size_mul_le half scale
  have hadd := ratBitEncoding_size_add_le
    (rhs : ℚ) (half * scale)
  change ratBitEncoding.size ((rhs : ℚ) + half * scale) ≤
    32768 * (P ^ 2 + T ^ 3 + T ^ 2 + 1)
  omega

/-- The real half-gap predicate is one ordinary linear inequality
with a source-sized rational right-hand side. -/
theorem normalizedInequalityRelaxedHoldsReal_halfGap_iff
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (y : Fin n → ℝ)
    (c : NormalizedInequality m n) :
    normalizedInequalityRelaxedHoldsReal A b
        ((rationalNormalizedInputGap A b / 2 : ℚ) : ℝ)
        y c ↔
      (∑ j : Fin n,
        (normalizedInequalityCoefficients A b c j : ℝ) * y j) ≤
          (normalizedInequalityHalfGapRHS A b c : ℝ) := by
  rw [normalizedInequalityHalfGapRHS_real_cast]
  rfl

/-- Exact rational normalized feasibility is equivalent to real
feasibility of the finite source-sized linear inequality rows. -/
theorem rationalNormalizedFeasible_iff_realHalfGapSourceRows
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    (∃ x : Fin n → ℚ,
      (∀ j, 0 ≤ x j) ∧ A *ᵥ x = b ∧
        (∑ j : Fin n, x j) = 1) ↔
      ∃ y : Fin n → ℝ,
        ∀ c : NormalizedInequality m n,
          (∑ j : Fin n,
            (normalizedInequalityCoefficients A b c j : ℝ) * y j) ≤
              (normalizedInequalityHalfGapRHS A b c : ℝ) := by
  rw [rationalNormalizedFeasible_iff_realInequalitiesHalfGap]
  simp only [normalizedInequalityRelaxedHoldsReal_halfGap_iff]

end SymPlGH.Core
