module

public import SymPlGH.Complexity.Structured.RationalColumnPivotSwapProgram

/-!
# Row labels across a physical Gaussian pivot swap

The framed matrix has one physical position per `Fin m`. This theorem
shows that a source-paid swap composes the row-label map with the
transposition of those positions. The rows may have different lengths.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured

/-- A selected physical row after a swap is the row at the
transposed original physical position. -/
theorem rationalMatrixSwapRowsProgram_getD
    {m : ℕ} (rows : List (List ℚ))
    (hrows : rows.length = m)
    (first second row : Fin m) :
    (rationalMatrixSwapRowsProgram.run
      ((first.val, second.val), rows))[row.val]?.getD [] =
      rows[(Equiv.swap first second row).val]?.getD [] := by
  have hrow : row.val < rows.length := by
    rw [hrows]
    exact row.isLt
  rw [rationalMatrixSwapRowsProgram_run,
    List.getElem?_mapIdx,
    List.getElem?_eq_getElem hrow]
  simp [Equiv.swap_apply_def, Fin.val_inj]
  split_ifs <;> simp [List.getElem?_eq_getElem hrow]

end SymPlGH.Bridge
