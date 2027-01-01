module

public import SymPlGH.Encoding.FinRemoval

/-!
# Numeric order under a single finite-index deletion

The canonical vertex-deletion equivalence preserves positions below
the removed index and shifts positions above it down by one. These
equations support literal index certificates for repeated clause
substitution.
-/

@[expose] public section

namespace SymPlGH.Encoding.FinRemoval

/-- The expansion of a compressed index has the numeric value of
`succAbove` at the removed position. -/
theorem removeOneEquivOfIndex_symm_val {size : ℕ}
    (removed : Fin size) (index : Fin (size - 1)) :
    ((removeOneEquivOfIndex removed).symm index).val =
      ((normaliseForOne removed removed).succAbove index).val := by
  rfl

/-- A surviving index below the removed index keeps its number. -/
theorem removeOneEquivOfIndex_below {size : ℕ}
    (removed old : Fin size) (hbelow : old < removed) :
    (removeOneEquivOfIndex removed
      ⟨old, ne_of_lt hbelow⟩).val = old.val := by
  let index : Fin (size - 1) := ⟨old.val, by omega⟩
  have hsymm : ((removeOneEquivOfIndex removed).symm index).val =
      old.val := by
    rw [removeOneEquivOfIndex_symm_val]
    have hlt : Fin.castSucc index < normaliseForOne removed removed := by
      exact hbelow
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
    rfl
  have hsub : (removeOneEquivOfIndex removed).symm index =
      ⟨old, ne_of_lt hbelow⟩ := by
    apply Subtype.ext
    exact Fin.ext hsymm
  have h := (removeOneEquivOfIndex removed).apply_symm_apply index
  rw [hsub] at h
  exact congrArg Fin.val h

/-- A surviving index above the removed index shifts down by one. -/
theorem removeOneEquivOfIndex_above {size : ℕ}
    (removed old : Fin size) (habove : removed < old) :
    (removeOneEquivOfIndex removed
      ⟨old, ne_of_gt habove⟩).val + 1 = old.val := by
  let index : Fin (size - 1) := ⟨old.val - 1, by omega⟩
  have hsymm : ((removeOneEquivOfIndex removed).symm index).val =
      old.val := by
    rw [removeOneEquivOfIndex_symm_val]
    have hlt : normaliseForOne removed removed < Fin.succ index := by
      apply Fin.lt_def.mpr
      change removed.val < index.val + 1
      simp only [index]
      omega
    rw [Fin.succAbove_of_lt_succ _ _ hlt]
    change old.val - 1 + 1 = old.val
    omega
  have hsub : (removeOneEquivOfIndex removed).symm index =
      ⟨old, ne_of_gt habove⟩ := by
    apply Subtype.ext
    exact Fin.ext hsymm
  have h := (removeOneEquivOfIndex removed).apply_symm_apply index
  rw [hsub] at h
  have hval := congrArg Fin.val h
  change (removeOneEquivOfIndex removed
    ⟨old, ne_of_gt habove⟩).val = old.val - 1 at hval
  omega

end SymPlGH.Encoding.FinRemoval
