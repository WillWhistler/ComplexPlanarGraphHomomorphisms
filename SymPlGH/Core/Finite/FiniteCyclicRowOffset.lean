module

public import Mathlib.Data.List.Rotate
public import Mathlib.Data.List.Nodup
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Linter.Misc
public import Batteries.Tactic.Alias
public import Batteries.Tactic.SeqFocus
public import Mathlib.Data.List.TakeDrop
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Rotation offset of a duplicate-free finite row

If a rotated row starts at a specified element, its rotation offset
is that element's index in the original row, modulo the row length.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical

/-- The first element of a rotated duplicate-free row determines its
entire cyclic rotation. -/
theorem nodup_rotate_idxOf_head
    {α : Type} [DecidableEq α]
    (row : List α) (hnodup : row.Nodup)
    (hnonempty : row ≠ [])
    (offset : ℕ) (start : α)
    (hhead : (row.rotate offset).head? = some start) :
    row.rotate (row.idxOf start) = row.rotate offset := by
  have hpositive : 0 < row.length :=
    List.length_pos_of_ne_nil hnonempty
  have hmod : offset % row.length < row.length :=
    Nat.mod_lt _ hpositive
  have hhead' : row[offset % row.length]? = some start := by
    rw [← List.head?_rotate hmod]
    simpa only [List.rotate_mod] using hhead
  have hget : row[offset % row.length] = start := by
    simpa only [List.getElem?_eq_getElem hmod,
      Option.some.injEq] using hhead'
  have hindex : row.idxOf start = offset % row.length := by
    rw [← hget]
    exact hnodup.idxOf_getElem _ hmod
  rw [hindex, List.rotate_mod]

end SymPlGH.Core
