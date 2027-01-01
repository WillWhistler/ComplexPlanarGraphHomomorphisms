module

public import Mathlib.NumberTheory.Real.Irrational
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Count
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
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.ConditionallyCompleteLattice.Group
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.WithTopology

/-!
# Dimension decides the type of a graded-simple block

Section 15 (a graded-simple special dagger Frobenius
superalgebra with the standard trace is of matrix type `M(p|q)`, of dimension `n^2`, or of queer type
`Q(n)`, of dimension `2 n^2`, so the dimension decides the type, `n^2 = 2 n'^2` being impossible), used
in Lemma 15.21 (`X` and `Y` have one type).

`sq_ne_two_mul_sq`: `a² ≠ 2 b²` for `b > 0`, from the irrationality of `√2`.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Matching

/-- **(for Lemma 15.16), the type of a block.** No dimension `a²` of a matrix block equals the dimension
`2 b²` of a queer block. -/
theorem sq_ne_two_mul_sq {a b : ℕ} (hb : 0 < b) : a ^ 2 ≠ 2 * b ^ 2 := by
  intro h
  apply irrational_sqrt_two
  refine ⟨(a : ℚ) / b, ?_⟩
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have sq : ((a : ℝ) / b) ^ 2 = 2 := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hb')]; exact_mod_cast h
  push_cast
  rw [← sq, Real.sqrt_sq (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]

end SymPlGH.Evaluation.Odd.Matching
