module

public import SymPlGH.Encoding.FinRemoval

/-!
# Numeric positions under one-vertex deletion

The canonical removal equivalence uses `Fin.succAbove`. These formulas
record its action on each side of the deleted position, so ordered
vertex blocks can be compared with literal list insertion.
-/

@[expose] public section

namespace SymPlGH.Encoding.FinRemoval

/-- Expand a compressed survivor index: positions before the hole are
unchanged; positions at or after it move forward by one. -/
theorem removeOneEquivOfIndex_symm_val_formula
    {size : ℕ} (removed : Fin size) (index : Fin (size - 1)) :
    ((removeOneEquivOfIndex removed).symm index).val =
      if index.val < removed.val then index.val else index.val + 1 := by
  simp [removeOneEquivOfIndex, normaliseForOne,
    finSuccAboveEquiv_apply, Fin.succAbove, Fin.lt_def]
  split_ifs <;> simp

end SymPlGH.Encoding.FinRemoval
