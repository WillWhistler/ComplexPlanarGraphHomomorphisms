module

public import SymPlGH.Complexity.Structured.RationalNormalizedJoinedInputGapProgram
public import SymPlGH.Bridge.Rational.RationalNormalizedInputGapFinite
public import SymPlGH.Bridge.Rational.RationalAugmentedRowsFinite

/-!
# Input gap from the physical normalized row constructor

On typed base rows with no extra equality rows, the joined source
constructor and the input-gap printer emit the exact semantic gap.
The column markers pay for the normalization row even when there are
no original equality rows.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity.Structured
open scoped Classical

private theorem rationalNormalizedJoinedSourceProgram_unit
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    rationalNormalizedJoinedSourceProgram.run
        ((List.ofFn fun row : Fin m => List.ofFn (A row),
          List.ofFn b),
          ([], List.replicate n ())) =
      (List.ofFn fun row : Fin (m + 1) =>
          List.ofFn (rationalWithUnitRow A row),
        List.ofFn (rationalWithUnitRHS b)) := by
  rw [rationalNormalizedJoinedSourceProgram_run]
  simp only [List.append_nil, List.length_nil,
    List.replicate_zero,
    List.length_replicate]
  rw [rationalWithUnitRow_word,
    rationalWithUnitRHS_word]

/-- The complete physically joined augmented source is exactly the
canonical unit-augmented matrix word. -/
theorem rationalNormalizedJoinedAugmentedSourceProgram_unit
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    rationalNormalizedJoinedAugmentedSourceProgram.run
        ((List.ofFn fun row : Fin m => List.ofFn (A row),
          List.ofFn b),
          ([], List.replicate n ())) =
      rationalNormalizedUnitSourceWord A b := by
  rw [rationalNormalizedJoinedAugmentedSourceProgram_run,
    rationalNormalizedJoinedSourceProgram_unit]
  exact rationalAugmentedRowsProgram_finite
    (rationalWithUnitRow A) (rationalWithUnitRHS b)

/-- The composed standard-TM2 prints the typed input gap from base
rows, right-hand sides and physical variable markers. -/
theorem rationalNormalizedJoinedInputGapProgram_unit
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    rationalNormalizedJoinedInputGapProgram.run
        ((List.ofFn fun row : Fin m => List.ofFn (A row),
          List.ofFn b),
          ([], List.replicate n ())) =
      rationalNormalizedInputGap A b := by
  rw [rationalNormalizedJoinedInputGapProgram_run,
    rationalNormalizedJoinedAugmentedSourceProgram_unit]
  exact rationalNormalizedInputGapProgram_unitSource A b

/-- The same physical input prints the half-gap tolerance used by
the real inequality system. -/
theorem rationalNormalizedJoinedHalfInputGapProgram_unit
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    rationalNormalizedJoinedHalfInputGapProgram.run
        ((List.ofFn fun row : Fin m => List.ofFn (A row),
          List.ofFn b),
          ([], List.replicate n ())) =
      rationalNormalizedInputGap A b / 2 := by
  rw [rationalNormalizedJoinedHalfInputGapProgram_run,
    rationalNormalizedJoinedAugmentedSourceProgram_unit]
  exact rationalNormalizedHalfInputGapProgram_unitSource A b

end SymPlGH.Bridge
