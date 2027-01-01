module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.Complex.Basic
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.WithTopology

/-!
# The sign `(-1)^e` of a parity

`sgn e = (-1)^e` for `e ∈ ℤ/2`, with its multiplicativity `sgn (a + b) = sgn a sgn b`, the values
at `0` and `1`, `sgn e² = 1`, and `star (sgn e) = sgn e`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra.Super

/-- `(-1)^e`. -/
def sgn (e : ZMod 2) : ℂ := if e = 0 then 1 else -1

/-- Every element of `ℤ/2` is `0` or `1`. -/
theorem zmod2_cases (e : ZMod 2) : e = 0 ∨ e = 1 := by
  have : ∀ e : ZMod 2, e = 0 ∨ e = 1 := by decide
  exact this e

/-- The parity sign is multiplicative: `sgn (a + b) = sgn a * sgn b`. -/
theorem sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> simp [sgn, h11, h10]

/-- The parity sign of `0` is `1`. -/
theorem sgn_zero : sgn 0 = 1 := by simp [sgn]

/-- The parity sign of `1` is `-1`. -/
theorem sgn_one : sgn 1 = -1 := by simp [sgn, show (1 : ZMod 2) ≠ 0 by decide]

/-- Every parity sign squares to one. -/
theorem sgn_mul_self (e : ZMod 2) : sgn e * sgn e = 1 := by
  rw [← sgn_add, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul, sgn_zero]

/-- Every parity sign is real. -/
theorem star_sgn (e : ZMod 2) : star (sgn e) = sgn e := by
  unfold sgn; split_ifs <;> simp

end SymPlGH.Algebra.Super
