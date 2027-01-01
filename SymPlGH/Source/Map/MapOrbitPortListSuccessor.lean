module

public import SymPlGH.Source.Map.MapOrbitPortList
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Cyclic index successor in an exact numeric orbit row

The orbit row includes fixed points as singletons. Looking up its
next cyclic index is exactly applying the underlying permutation,
including the wraparound position. This is the index form needed for
source-face sector lists.
-/

@[expose] public section

namespace SymPlGH.Source.MapCode

/-- The rotation sends each entry of the orbit list to the next, cyclically. -/
theorem orbitPortList_get_rotate
    {n : ℕ} (step : Equiv.Perm (Fin n)) (seed : Fin n)
    (index : Fin (orbitPortList step seed).length) :
    let row := orbitPortList step seed
    row.get ((finRotate row.length) index) =
      step (row.get index) := by
  let row := orbitPortList step seed
  have hnext := orbitPortList_next_eq_rotation step seed
    (row.get index) (List.get_mem row index)
  have hnextGet := List.next_getElem row
    (orbitPortList_nodup step seed)
    index.val index.isLt
  have hindex : (index.val + 1) % row.length =
      ((finRotate row.length) index).val := by
    rw [finRotate_apply]
    simp [Fin.val_add]
  calc
    row.get ((finRotate row.length) index) =
        row.next (row.get index) (List.get_mem row index) := by
          simpa only [List.get_eq_getElem, hindex] using hnextGet.symm
    _ = step (row.get index) := hnext

end SymPlGH.Source.MapCode
