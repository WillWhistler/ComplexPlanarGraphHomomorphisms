module

public import SymPlGH.Bridge.Rational.RationalColumnEliminateFiniteZero
public import SymPlGH.Bridge.Rational.RationalColumnEliminateFiniteFold
public import SymPlGH.Complexity.Structured.RationalMatrixColumnSourceProgram
public import SymPlGH.Bridge.Rational.RationalColumnPivotFinite
public import SymPlGH.Complexity.Structured.RationalMatrixPivotColumnProgram
/-!
# Echelon data of a found rational pivot column

The source-paid physical pivot-and-column program has the exact
aligned finite-system value. Its normalized source entry is one and
every selected later entry is zero. These are the local invariants
needed before iterating columns.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity.Structured

variable {m n : ℕ}

/-- After normalization the pivot entry is one. -/
theorem rationalColumnPivotNormalize_finite_unit
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (column : Fin n) (start pivot : Fin m)
    (hpivot : rationalColumnPivotProgram.run
      ((column.val, start.val),
        List.ofFn fun row : Fin m =>
          List.ofFn (rationalAugmentedMatrix A b row)) =
        pivot.val) :
    (rationalScaleRowMatrix
      (rationalSwapRowsMatrix A pivot start)
      start (A pivot column)⁻¹) start column = 1 := by
  have hnonzero := rationalColumnPivotProgram_finite_entry_nonzero
    A b column start pivot hpivot
  simp [rationalScaleRowMatrix, rationalSwapRowsMatrix,
    inv_mul_cancel₀ hnonzero]

end SymPlGH.Bridge
