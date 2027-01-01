module

public import SymPlGH.Complexity.Structured.RationalNormalizedInputGapProgram
public import SymPlGH.Core.Rational.RationalNormalizedPhaseISourceSize

/-!
# Typed readout of the printed normalized LP gap

The physical printer reads the exact canonical unit-augmented matrix
word used by the source-size proof. Its outputs are the semantic gap
and half-gap for every finite rational system.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity.Structured

/-- The source word of the normalized linear program with a unit row. -/
def rationalNormalizedUnitSourceWord
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) : List (List ℚ) :=
  List.ofFn fun row : Fin (m + 1) =>
    List.ofFn (rationalAugmentedMatrix
      (rationalWithUnitRow A)
      (rationalWithUnitRHS b) row)

/-- The standard-TM2 gap printer returns the typed input-relative
gap on the canonical unit-augmented source word. -/
theorem rationalNormalizedInputGapProgram_unitSource
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    rationalNormalizedInputGapProgram.run
        (rationalNormalizedUnitSourceWord A b) =
      rationalNormalizedInputGap A b := by
  rw [rationalNormalizedInputGapProgram_run]
  rfl

/-- The printed half-gap is the exact tolerance of the real finite
inequality system. -/
theorem rationalNormalizedHalfInputGapProgram_unitSource
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    rationalNormalizedHalfInputGapProgram.run
        (rationalNormalizedUnitSourceWord A b) =
      rationalNormalizedInputGap A b / 2 := by
  rw [rationalNormalizedHalfInputGapProgram_run]
  rfl

end SymPlGH.Bridge
