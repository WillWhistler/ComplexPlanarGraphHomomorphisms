module

public import SymPlGH.Bridge.Rational.RationalDyadicFloorFinite
public import SymPlGH.Complexity.Structured.RationalDyadicMatrixFloorProgram

/-!
# Finite readout and real error for dyadic matrix rounding
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured

/-- Each rounded finite vector coordinate is the corresponding scalar
dyadic floor on the same physical grid. -/
theorem rationalDyadicRowFloorProgram_finite
    {n : ℕ} (row : Fin n → ℚ)
    (precision : List ℕ) :
    rationalDyadicRowFloorProgram.run
        (List.ofFn row, precision) =
      List.ofFn fun index : Fin n =>
        rationalDyadicFloorProgram.run
          (row index, precision) := by
  simp [rationalDyadicRowFloorProgram_run,
    List.map_ofFn, Function.comp_def]

/-- Each rounded finite matrix entry is the corresponding scalar
dyadic floor, with both dimensions preserved. -/
theorem rationalDyadicMatrixFloorProgram_finite
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (precision : List ℕ) :
    rationalDyadicMatrixFloorProgram.run
        (List.ofFn fun row : Fin m =>
          List.ofFn (A row), precision) =
      List.ofFn fun row : Fin m =>
        List.ofFn fun column : Fin n =>
          rationalDyadicFloorProgram.run
            (A row column, precision) := by
  rw [rationalDyadicMatrixFloorProgram_run,
    List.map_ofFn]
  apply List.ofFn_inj.mpr
  funext row
  simp [Function.comp_def]

/-- Every printed matrix entry lies below its real source entry and
differs from it by less than one dyadic grid step. -/
theorem rationalDyadicMatrixFloorProgram_error_real
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (precision : List ℕ) (row : Fin m)
    (column : Fin n) :
    let printed :=
      ((rationalDyadicMatrixFloorProgram.run
        (List.ofFn fun i : Fin m =>
          List.ofFn (A i), precision))[row.val]!)[column.val]!
    0 ≤ (A row column : ℝ) -
        (printed : ℝ) ∧
      (A row column : ℝ) -
          (printed : ℝ) <
        1 / (2 : ℝ) ^ precision.length := by
  rw [rationalDyadicMatrixFloorProgram_finite]
  simpa using
    (rationalDyadicFloorProgram_error_real
      (A row column) precision)

end SymPlGH.Bridge
