module

public import SymPlGH.Complexity.Structured.RationalNormalizedClearedRowInequalitiesProgram
public import SymPlGH.Core.Rational.RationalNormalizedRelaxedInequalitySourceSize

/-!
# Typed readout of the two cleared row inequalities

The physical row constructor prints the two named inequality rows and
their exact rational bounds for every finite rational equality row.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity.Structured
open scoped Classical BigOperators

/-- The upper and lower physical rows agree with the semantic named
inequalities at every rational tolerance. -/
theorem rationalNormalizedClearedRowInequalitiesProgram_finite
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (row : Fin m) (epsilon : ℚ) :
    rationalNormalizedClearedRowInequalitiesProgram.run
        ((List.ofFn
            (rationalMatrixClearedCoefficients A b row),
          rationalMatrixClearedRHS A b row), epsilon) =
      ((List.ofFn
          (normalizedInequalityCoefficients A b
            (.rowUpper row)),
          (normalizedInequalityRHS A b (.rowUpper row) : ℚ) +
            epsilon * normalizedInequalityScale A b
              (.rowUpper row)),
        (List.ofFn
          (normalizedInequalityCoefficients A b
            (.rowLower row)),
          (normalizedInequalityRHS A b (.rowLower row) : ℚ) +
            epsilon * normalizedInequalityScale A b
              (.rowLower row))) := by
  rw [rationalNormalizedClearedRowInequalitiesProgram_run]
  have hsum :
      ((List.ofFn
        (rationalMatrixClearedCoefficients A b row)).map
          fun value : ℤ => |(value : ℚ)|).sum =
        ∑ j : Fin n,
          |(rationalMatrixClearedCoefficients A b row j : ℚ)| := by
    simp only [List.map_ofFn, List.sum_ofFn, Function.comp_def]
  rw [hsum]
  simp only [
    normalizedInequalityCoefficients,
    normalizedInequalityRHS,
    normalizedInequalityScale,
    List.map_ofFn]
  rfl

/-- At the input-relative half-gap, the physical row bounds are the
source-sized rational right-hand sides of the real feasibility system. -/
theorem rationalNormalizedClearedRowInequalitiesProgram_halfGap
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (row : Fin m) :
    rationalNormalizedClearedRowInequalitiesProgram.run
        ((List.ofFn
            (rationalMatrixClearedCoefficients A b row),
          rationalMatrixClearedRHS A b row),
          rationalNormalizedInputGap A b / 2) =
      ((List.ofFn
          (normalizedInequalityCoefficients A b
            (.rowUpper row)),
          normalizedInequalityHalfGapRHS A b
            (.rowUpper row)),
        (List.ofFn
          (normalizedInequalityCoefficients A b
            (.rowLower row)),
          normalizedInequalityHalfGapRHS A b
            (.rowLower row))) := by
  simpa only [normalizedInequalityHalfGapRHS] using
    rationalNormalizedClearedRowInequalitiesProgram_finite
      A b row (rationalNormalizedInputGap A b / 2)

end SymPlGH.Bridge
