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
# Phase orders at exposed twin boundaries

A degree increment divisible by the common phase order preserves the
class moment and removes the exposed phase factor from a class kernel.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

/-- A fixed exposed twin phase disappears when its actual finite order
    divides the number of incident edges added at that terminal. -/
private theorem boundaryPhase_eq_one {K : Type*} [Monoid K]
    (phase : K) (order degree : ℕ)
    (horder : phase ^ order = 1) (hdegree : order ∣ degree) :
    phase ^ degree = 1 := by
  obtain ⟨k, rfl⟩ := hdegree
  rw [pow_mul, horder, one_pow]

/-- Adding a multiple of the common phase order preserves the class moment. -/
theorem classMoment_degree_add_of_order_dvd
    {K : Type*} [CommSemiring K] {colours classes : ℕ}
    (classOf : Fin colours → Fin classes) (phase : Fin colours → K)
    (order degree added : ℕ)
    (hphase : ∀ colour, phase colour ^ order = 1)
    (hadded : order ∣ added) (i : Fin classes) :
    classMoment classOf phase i (degree + added) =
      classMoment classOf phase i degree := by
  classical
  unfold classMoment
  apply Finset.sum_congr rfl
  intro colour _
  by_cases hc : classOf colour = i
  · simp [hc, pow_add, boundaryPhase_eq_one (phase colour) order added
      (hphase colour) hadded]
  · simp [hc]

end SymPlGH.TwoSorted
