module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Tactic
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
# Maximal-order pairing in a mixed-order primary presentation

A nondegenerate bicharacter on a finite p-primary group cannot pair
a maximal-order generator only through lower-order values. The
argument uses the printed generator list directly: if every pairing
were killed by `p^(a-1)`, the nonzero element `p^(a-1) • x` would be
orthogonal to every generator. This is the source of a full-order
cross entry before restricting to a homogeneous `p^a` pivot layer.
-/

@[expose] public section

namespace SymPlGH.Core

/-- A maximal-order element has a pairing of full `p^a` order with
some printed generator, provided the generator list detects the
radical and the left polarization is additive. -/
theorem exists_maximal_order_pairing_generator
    {A C : Type*} [AddCommGroup A] [CommMonoid C]
    {n : ℕ}
    (p a : ℕ) (_ha : 0 < a)
    (x : A) (generators : Fin n → A)
    (pairing : A → A → C)
    (hleft : ∀ k : ℕ, ∀ u v,
      pairing (k • u) v = pairing u v ^ k)
    (hdetect : ∀ z : A,
      (∀ i, pairing z (generators i) = 1) →
        z = 0)
    (hmax : p ^ (a - 1) • x ≠ 0) :
    ∃ i : Fin n,
      pairing x (generators i) ^
        (p ^ (a - 1)) ≠ 1 := by
  by_contra hnone
  push Not at hnone
  have hzero : p ^ (a - 1) • x = 0 := by
    apply hdetect
    intro i
    rw [hleft]
    exact hnone i
  exact hmax hzero

/-- A fixed root-power pairing that survives `p^(a-1)` has a unit
numeric residue modulo `p^a`. Primitivity of the chosen root is not
needed for this implication; its `p^a`-torsion equation suffices. -/
theorem isUnit_primePower_residue_of_rootPower_full_order
    {C : Type*} [CommMonoid C]
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : C) (hroot : root ^ (p ^ a) = 1)
    (residue : ℕ)
    (hfull : (root ^ residue) ^
      (p ^ (a - 1)) ≠ 1) :
    IsUnit (residue : ZMod (p ^ a)) := by
  apply (ZMod.isUnit_natCast_iff_not_dvd_pow hp ha).2
  intro hdiv
  obtain ⟨factor, rfl⟩ := hdiv
  apply hfull
  rw [← pow_mul]
  have hexponent : p * factor * p ^ (a - 1) =
      p ^ a * factor := by
    have hpow : p ^ a = p ^ (a - 1) * p := by
      conv_lhs => rw [← Nat.sub_add_cancel ha, pow_succ]
    rw [hpow]
    ring
  rw [hexponent, pow_mul, hroot, one_pow]

end SymPlGH.Core
