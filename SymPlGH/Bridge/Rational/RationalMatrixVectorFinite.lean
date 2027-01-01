module

public import SymPlGH.Complexity.Structured.RationalMatrixVectorProgram
public import Mathlib.Data.Matrix.Mul

/-!
# Exact finite rational matrix-vector multiplication

The source-paid framed rational matrix-vector printer agrees with
the finite `Matrix.mulVec` operation on canonically ordered rows.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured
open Matrix
open scoped Classical BigOperators

private theorem zip_ofFn {α β : Type} {n : ℕ}
    (first : Fin n → α) (second : Fin n → β) :
    (List.ofFn first).zip (List.ofFn second) =
      List.ofFn fun i : Fin n => (first i, second i) := by
  apply List.ext_getElem
  · simp
  · intro index hleft hright
    simp [List.getElem_zip]

/-- The costed dot-product printer agrees with finite rational
dot product. -/
theorem rationalDotProductProgram_finite
    {n : ℕ} (first second : Fin n → ℚ) :
    rationalDotProductProgram.run
        (List.ofFn first, List.ofFn second) =
      ∑ index : Fin n, first index * second index := by
  rw [rationalDotProductProgram_run_eq_zip]
  · rw [zip_ofFn, List.map_ofFn]
    simp [List.sum_ofFn]
  · simp

/-- The standard TM2 prints the exact finite matrix-vector product. -/
theorem rationalMatrixVectorProgram_finite
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (vector : Fin n → ℚ) :
    rationalMatrixVectorProgram.run
        (List.ofFn fun row : Fin m => List.ofFn (A row),
          List.ofFn vector) =
      List.ofFn (A.mulVec vector) := by
  rw [rationalMatrixVectorProgram_run, List.map_ofFn]
  apply List.ofFn_inj.mpr
  funext row
  simp only [Function.comp_apply]
  rw [rationalDotProductProgram_finite]
  rfl

end SymPlGH.Bridge
