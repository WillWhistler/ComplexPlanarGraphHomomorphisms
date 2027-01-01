module

public import SymPlGH.Complexity.Structured.NatFramedListSwap
public import SymPlGH.Bridge.Rational.RationalPivotMinorHistory

/-!
# Physical source-row labels under a framed-list swap

For a complete list of original row labels, the costed natural-list
swap implements precomposition by the transposition of the two
physical positions. This is the label update used by pivot search.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured

/-- Swapping two rows of a framed list swaps their labels. -/
theorem swapNatFramedList_rowLabels
    {m : ℕ}
    (label : Fin m ≃ Fin m)
    (first second : Fin m) :
    swapNatFramedList.run
        ((first.val, second.val),
          List.ofFn fun row : Fin m => (label row).val) =
      List.ofFn fun row : Fin m =>
        (label (Equiv.swap first second row)).val := by
  rw [swapNatFramedList_run]
  rw [List.mapIdx_eq_ofFn]
  simp only [List.length_ofFn]
  congr 1
  funext row
  simp [Equiv.swap_apply_def, Fin.val_inj]
  split_ifs <;> rfl

end SymPlGH.Bridge
