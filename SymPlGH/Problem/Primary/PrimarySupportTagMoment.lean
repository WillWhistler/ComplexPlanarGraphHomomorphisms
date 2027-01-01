module

public import SymPlGH.Problem.TwoSorted.TwoSortedSideGaugeMoments
public import SymPlGH.Problem.TwoSorted.TwoSortedEdgeGaugeValue
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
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
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.TypeStar
/-!
# Degree filters for a projected primary support

Keep the old physical colour within its projected class. Add a
uniform fibre of one phase for a supported colour and a full
root fibre for an unsupported colour. Its moment keeps the old
moment at the CRT-multiplied degree and applies the support
indicator at the active degrees of the fibre.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical BigOperators

variable {K : Type} [Field K] {u q m n tag : ℕ}

/-- Phase on one of the extra colours of an original physical colour. -/
def supportTagPhase {X : Type*} (supported : X → Prop) (root : K) (x : X) (t : Fin tag) : K :=
  if supported x then 1 else root ^ t.val

/-- Every phase in the added physical fibre has order dividing its size. -/
theorem supportTagPhase_pow_period {X : Type*} (supported : X → Prop) (root : K)
    (primitive : IsPrimitiveRoot root tag) (x : X) (t : Fin tag) :
    supportTagPhase supported root x t ^ tag = 1 := by
  unfold supportTagPhase
  by_cases live : supported x
  · simp [live]
  · rw [ite_eq_right live,← pow_mul,mul_comm,pow_mul,primitive.pow_eq_one,one_pow]

end SymPlGH.TwoSorted
