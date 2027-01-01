module

public import Mathlib.Data.Nat.Size
public import Mathlib.Tactic.Ring
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# The binary size of a sum of naturals

The binary size of `a + b` exceeds the larger of the sizes of `a` and `b` by at most one (`natSize_add_le_max`): both
are below `2 ^ max (size a) (size b)`, so their sum is below `2 ^ (max (size a) (size b) + 1)`. The bit lengths of
the counters and the bounds of the programs of the record and of the even evaluator grow by this law.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH

/-- The binary size of `a + b` is at most one more than the larger binary size. -/
theorem natSize_add_le_max (a b : ℕ) : Nat.size (a + b) ≤ max (Nat.size a) (Nat.size b) + 1 := by
  apply Nat.size_le.mpr
  have ha : a < 2 ^ max (Nat.size a) (Nat.size b) :=
    (Nat.lt_size_self a).trans_le (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
  have hb : b < 2 ^ max (Nat.size a) (Nat.size b) :=
    (Nat.lt_size_self b).trans_le (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
  rw [pow_succ]
  omega

end SymPlGH
