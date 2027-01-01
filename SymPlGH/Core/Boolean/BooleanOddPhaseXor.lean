module

public import Mathlib.Data.ZMod.Basic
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
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# Odd mod-four phases under Boolean coordinate changes

An XOR of Boolean coordinates is not their integer sum modulo four.
For a supplied fourth-root phase, the difference is twice a quadratic
pair sum. This is the exact correction needed when an odd unary
`ℤ/4ℤ` coefficient is moved through a Boolean linear basis change.
The list here is the physically explicit finite collection of bits;
this module makes no algorithmic cost claim.
-/

@[expose] public section

namespace SymPlGH.Core

/-- A Boolean bit viewed as an integer modulo four. -/
def boolToZ4 (bit : Bool) : ZMod 4 :=
  if bit then 1 else 0

/-- `false` maps to `0`. -/
@[simp] theorem boolToZ4_false : boolToZ4 false = 0 := rfl
/-- `true` maps to `1`. -/
@[simp] theorem boolToZ4_true : boolToZ4 true = 1 := rfl

end SymPlGH.Core
