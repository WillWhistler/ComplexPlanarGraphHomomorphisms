module

public import SymPlGH.Complexity.Structured.RationalNormalizedEqualityInequalitiesProgram
public import SymPlGH.Bridge.Rational.RationalNormalizedClearedRowInequalitiesFinite

/-!
# Typed readout of all relaxed equality inequalities

The physical list printer emits upper then lower inequalities for each
typed rational equality row, in the order of the input row frame.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity.Structured
open scoped Classical

/-- The complete physical equality-row list prints the corresponding
named half-gap inequalities in source-row order. -/
theorem rationalNormalizedEqualityInequalitiesProgram_halfGap
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    rationalNormalizedEqualityInequalitiesProgram.run
        (List.ofFn
            (fun row : Fin m => (List.ofFn (A row), b row)),
          rationalNormalizedInputGap A b / 2) =
      (List.ofFn fun row : Fin m =>
        [(List.ofFn
            (normalizedInequalityCoefficients A b
              (.rowUpper row)),
            normalizedInequalityHalfGapRHS A b
              (.rowUpper row)),
         (List.ofFn
            (normalizedInequalityCoefficients A b
              (.rowLower row)),
            normalizedInequalityHalfGapRHS A b
              (.rowLower row))]).flatten := by
  rw [rationalNormalizedEqualityInequalitiesProgram_run,
    rationalMatrixClearingProgram_fin,
    rationalNormalizedClearedRowsInequalitiesProgram_run]
  rw [List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg (fun f : Fin m → List (List ℤ × ℚ) => List.ofFn f)
  funext row
  exact congrArg (fun pair :
      (List ℤ × ℚ) × (List ℤ × ℚ) => [pair.1, pair.2])
    (rationalNormalizedClearedRowInequalitiesProgram_halfGap
      A b row)

end SymPlGH.Bridge
