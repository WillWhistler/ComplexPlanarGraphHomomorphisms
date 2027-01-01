module

public import Mathlib.Data.List.Basic
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Tactic.Alias
public import Batteries.Tactic.SeqFocus
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.CrossRefAttribute

/-!
# A list in three parts

A list is its first `lo` entries, the next `len` entries and the rest (`take_append_take_drop`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Core

/-- A list is the concatenation of its three parts at an interval. -/
theorem take_append_take_drop {α : Type*} (l : List α) (lo len : ℕ) :
    l.take lo ++ (l.drop lo).take len ++ l.drop (lo + len) = l := by
  rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]

end SymPlGH.Core
