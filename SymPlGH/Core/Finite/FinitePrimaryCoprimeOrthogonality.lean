module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Torsion
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Fintype.BigOperators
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
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# Coprime-torsion orthogonality of bicharacters

For elements killed by coprime integers, a bicharacter value is
killed by both integers and therefore equals one. In particular,
distinct primary components are orthogonal; this is the algebraic
step behind exact factorization of the primary Gauss sums.
-/

@[expose] public section

namespace SymPlGH.Core

/-- A bicharacter pairs elements of coprime torsion trivially. -/
theorem pairing_one_of_coprime_torsion
    {A K : Type*} [AddCommGroup A] [Monoid K]
    (pairing : A → A → K)
    (hzeroLeft : ∀ v, pairing 0 v = 1)
    (hzeroRight : ∀ u, pairing u 0 = 1)
    (hleft : ∀ k u v,
      pairing (k • u) v = pairing u v ^ k)
    (hright : ∀ k u v,
      pairing u (k • v) = pairing u v ^ k)
    (m n : ℕ) (hmn : m.Coprime n)
    (x y : A) (hx : m • x = 0) (hy : n • y = 0) :
    pairing x y = 1 := by
  have hpowM : pairing x y ^ m = 1 := by
    rw [← hleft, hx, hzeroLeft]
  have hpowN : pairing x y ^ n = 1 := by
    rw [← hright, hy, hzeroRight]
  apply orderOf_eq_one_iff.mp
  exact Nat.eq_one_of_dvd_coprimes hmn
    (orderOf_dvd_of_pow_eq_one hpowM)
    (orderOf_dvd_of_pow_eq_one hpowN)

/-- Distinct prime-primary torsion elements pair trivially. The
individual exponents can differ. -/
theorem pairing_one_of_distinct_primary_torsion
    {A K : Type*} [AddCommGroup A] [Monoid K]
    (pairing : A → A → K)
    (hzeroLeft : ∀ v, pairing 0 v = 1)
    (hzeroRight : ∀ u, pairing u 0 = 1)
    (hleft : ∀ k u v,
      pairing (k • u) v = pairing u v ^ k)
    (hright : ∀ k u v,
      pairing u (k • v) = pairing u v ^ k)
    (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q)
    (x y : A) (hx : p ^ a • x = 0)
    (hy : q ^ b • y = 0) :
    pairing x y = 1 := by
  have hcoprime : (p ^ a).Coprime (q ^ b) :=
    ((Nat.coprime_primes hp hq).2 hpq).pow a b
  exact pairing_one_of_coprime_torsion pairing
    hzeroLeft hzeroRight hleft hright
    (p ^ a) (q ^ b) hcoprime x y hx hy

/-- The canonical primary components of an additive group are
pairwise orthogonal under a bicharacter. No uniform exponent has to
be chosen for the two elements. -/
theorem pairing_one_on_distinct_primary_components
    {A K : Type*} [AddCommGroup A] [Monoid K]
    (pairing : A → A → K)
    (hzeroLeft : ∀ v, pairing 0 v = 1)
    (hzeroRight : ∀ u, pairing u 0 = 1)
    (hleft : ∀ k u v,
      pairing (k • u) v = pairing u v ^ k)
    (hright : ∀ k u v,
      pairing u (k • v) = pairing u v ^ k)
    (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q)
    (x : AddCommGroup.primaryComponent A p)
    (y : AddCommGroup.primaryComponent A q) :
    pairing x.val y.val = 1 := by
  obtain ⟨a, ha⟩ :=
    AddCommGroup.mem_primaryComponent.mp x.property
  obtain ⟨b, hb⟩ :=
    AddCommGroup.mem_primaryComponent.mp y.property
  exact pairing_one_of_distinct_primary_torsion pairing
    hzeroLeft hzeroRight hleft hright
    p q a b hp hq hpq x.val y.val ha hb

end SymPlGH.Core
