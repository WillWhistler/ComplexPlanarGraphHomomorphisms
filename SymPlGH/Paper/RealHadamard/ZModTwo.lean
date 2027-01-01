module

public import Mathlib.Data.ZMod.Basic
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
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Order.Interval.Finset.SuccPred
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.PNat.Basic
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# Arithmetic in `ZMod 2`

Case analysis and the identities `1 + 1 = 0`, `x + x = 0`, `-x = x` and `x - y = x + y` of the
field with two elements.
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

theorem zmod_two_cases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide

theorem zmod_two_one_add_one : (1 + 1 : ZMod 2) = 0 := rfl

theorem zmod_two_two : (2 : ZMod 2) = 0 := rfl

theorem zmod_two_add_self' (x : ZMod 2) : x + x = 0 := by
  rcases zmod_two_cases x with rfl | rfl <;> decide

theorem zmod_two_neg (z : ZMod 2) : -z = z := by
  rcases zmod_two_cases z with rfl | rfl <;> rfl

theorem zmod_two_sub_eq_add (x y : ZMod 2) : x - y = x + y := by
  rcases zmod_two_cases x with rfl | rfl <;> rcases zmod_two_cases y with rfl | rfl <;> decide

theorem zmod_two_eq_one_of_ne_zero : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide

end SymPlGH.Paper.RealHadamard
