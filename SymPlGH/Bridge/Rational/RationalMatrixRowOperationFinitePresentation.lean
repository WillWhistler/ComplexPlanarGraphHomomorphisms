module

public import SymPlGH.Complexity.Structured.RationalMatrixAddRowProgram
public import SymPlGH.Complexity.Structured.RationalMatrixScaleRowProgram
public import SymPlGH.Complexity.Structured.RationalMatrixSwapRowsProgram
public import SymPlGH.Core.Finite.FiniteRationalRowOperations

/-!
# Finite rational row addition and its printed matrix

For an aligned finite rational matrix, the source-paid physical
row editor prints exactly the elementary row addition used in the
solution-set theorem.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity.Structured

variable {m n : ℕ}

/-- On the list form of a finite matrix, the row addition program returns the list form of the
    matrix with `scalar` times row `source` added to row `target`. -/
theorem rationalMatrixAddRowProgram_finite
    (A : Matrix (Fin m) (Fin n) ℚ)
    (target source : Fin m) (scalar : ℚ) :
    rationalMatrixAddRowProgram.run
        (((scalar, source.val), target.val),
          List.ofFn fun row : Fin m => List.ofFn (A row)) =
      List.ofFn fun row : Fin m =>
        List.ofFn fun column : Fin n =>
          rationalAddRowMatrix A target source scalar row column := by
  rw [rationalMatrixAddRowProgram_run,
    List.mapIdx_eq_ofFn]
  simp only [List.length_ofFn]
  congr 1
  funext row
  by_cases hrow : row = target
  · subst row
    simpa [rationalAddRowMatrix, Fin.val_inj,
      add_comm] using
        rationalListAxpyProgram_ofFn
          scalar (A source) (A target)
  · simp [rationalAddRowMatrix, Fin.val_inj, hrow]

/-- The physical scale pass prints the semantic finite row scale. -/
theorem rationalMatrixScaleRowProgram_finite
    (A : Matrix (Fin m) (Fin n) ℚ)
    (target : Fin m) (scalar : ℚ) :
    rationalMatrixScaleRowProgram.run
        ((scalar, target.val),
          List.ofFn fun row : Fin m => List.ofFn (A row)) =
      List.ofFn fun row : Fin m =>
        List.ofFn fun column : Fin n =>
          rationalScaleRowMatrix A target scalar row column := by
  rw [rationalMatrixScaleRowProgram_run,
    List.mapIdx_eq_ofFn]
  simp only [List.length_ofFn]
  congr 1
  funext row
  by_cases hrow : row = target
  · subst row
    simp [rationalScaleRowMatrix, List.map_ofFn,
      Function.comp_def]
  · simp [rationalScaleRowMatrix, Fin.val_inj, hrow]

/-- The physical two-row substitution prints the semantic finite
row transposition, including the coincident-index case. -/
theorem rationalMatrixSwapRowsProgram_finite
    (A : Matrix (Fin m) (Fin n) ℚ)
    (first second : Fin m) :
    rationalMatrixSwapRowsProgram.run
        ((first.val, second.val),
          List.ofFn fun row : Fin m => List.ofFn (A row)) =
      List.ofFn fun row : Fin m =>
        List.ofFn fun column : Fin n =>
          rationalSwapRowsMatrix A first second row column := by
  rw [rationalMatrixSwapRowsProgram_run,
    List.mapIdx_eq_ofFn]
  simp only [List.length_ofFn]
  congr 1
  funext row
  simp [rationalSwapRowsMatrix, Equiv.swap_apply_def,
    Fin.val_inj]
  split_ifs <;> rfl

end SymPlGH.Bridge
