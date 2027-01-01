module

public import SymPlGH.Complexity.Structured.RationalIdentityAugmentedRowsProgram
public import SymPlGH.Core.Rational.RationalInverseTableau

/-!
# Finite identity augmentation

The source-paid identity printer emits the finite rational identity
matrix, and its augmentation printer appends that identity to each
row of a supplied square matrix.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured
open SymPlGH.Core
open scoped Classical

variable {n : ℕ}

/-- The physical marker frame prints the exact rational identity. -/
theorem rationalIdentityRowsProgram_finite :
    rationalIdentityRowsProgram.run
        (List.ofFn fun _ : Fin n => ()) =
      List.ofFn fun row : Fin n =>
        List.ofFn fun column : Fin n =>
          if row = column then (1 : ℚ) else 0 := by
  rw [rationalIdentityRowsProgram_run]
  simp only [List.length_ofFn]
  rw [← List.map_coe_finRange_eq_range, List.map_map]
  conv_rhs => rw [List.ofFn_eq_map]
  apply List.map_congr_left
  intro row _
  simp only [Function.comp_apply, List.map_map]
  conv_rhs => rw [List.ofFn_eq_map]
  apply List.map_congr_left
  intro column _
  simp only [Function.comp_apply, Fin.ext_iff]

private theorem zip_ofFn {α β : Type} {m : ℕ}
    (first : Fin m → α) (second : Fin m → β) :
    (List.ofFn first).zip (List.ofFn second) =
      List.ofFn fun row : Fin m => (first row, second row) := by
  apply List.ext_getElem
  · simp
  · intro index hleft hright
    simp [List.getElem_zip]

/-- Appending the physically printed identity yields the canonical
square system with all unit right-hand sides. -/
theorem rationalIdentityAugmentedRowsProgram_finite
    (M : Matrix (Fin n) (Fin n) ℚ) :
    rationalIdentityAugmentedRowsProgram.run
        (List.ofFn fun row : Fin n => List.ofFn (M row),
          List.ofFn fun _ : Fin n => ()) =
      List.ofFn fun row : Fin n =>
        List.ofFn (M row) ++
          List.ofFn (fun column : Fin n =>
            if row = column then (1 : ℚ) else 0) := by
  rw [rationalIdentityAugmentedRowsProgram_run_eq_zip]
  · rw [rationalIdentityRowsProgram_finite, zip_ofFn,
      List.map_ofFn]
    rfl
  · simp

/-- The printed square augmentation is the initial two-block
inverse tableau `[M | I]`. -/
theorem rationalIdentityAugmentedRowsProgram_tableau_finite
    (M : Matrix (Fin n) (Fin n) ℚ) :
    rationalIdentityAugmentedRowsProgram.run
        (List.ofFn fun row : Fin n => List.ofFn (M row),
          List.ofFn fun _ : Fin n => ()) =
      List.ofFn fun row : Fin n =>
        List.ofFn (rationalInverseTableau M 1 row) := by
  rw [rationalIdentityAugmentedRowsProgram_finite]
  apply List.ofFn_inj.mpr
  funext row
  rw [rationalInverseTableau_rowWord]
  congr 1

end SymPlGH.Bridge
