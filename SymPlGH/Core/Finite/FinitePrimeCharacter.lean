module

public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Analysis.Complex.Basic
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
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Hom.TypeTags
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
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Interval.Set.Monotone
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.PrincipalIdealDomain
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
# A prime-valued character on a finite-rank free abelian group

Assign a distinct rational prime to each coordinate of a finite-rank
free abelian group and evaluate an integer vector as the corresponding
product of prime powers in complex units. This is the arithmetic free
factor of the Cai–Chen purification character.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped BigOperators

variable (J : Type*) [Fintype J]

/-- A distinct rational prime for each finite coordinate. -/
noncomputable def primeForFiniteIndex (j : J) : ℕ :=
  Nat.nth Nat.Prime ((Fintype.equivFin J) j).val

/-- The prime attached to each index is prime. -/
theorem primeForFiniteIndex_prime (j : J) :
    Nat.Prime (primeForFiniteIndex J j) :=
  Nat.prime_nth_prime _

/-- Distinct indices get distinct primes. -/
theorem primeForFiniteIndex_injective :
    Function.Injective (primeForFiniteIndex J) := by
  intro a b hab
  apply (Fintype.equivFin J).injective
  apply Fin.ext
  exact (Nat.nth_injective Nat.infinite_setOfPred_prime) hab

/-- The chosen prime as a nonzero complex unit. -/
noncomputable def primeUnit (j : J) : ℂˣ :=
  Units.mk0 (primeForFiniteIndex J j : ℂ) (by
    exact_mod_cast (primeForFiniteIndex_prime J j).ne_zero)

/-- Products of integer powers of distinct primes form a
multiplicative character of the free group. -/
noncomputable def finitePrimeCharacter :
    (J → Multiplicative ℤ) →* ℂˣ where
  toFun vector := ∏ j : J,
    (primeUnit J j) ^ (Multiplicative.toAdd (vector j))
  map_one' := by
    simp
  map_mul' first second := by
    change (∏ j : J,
      (primeUnit J j) ^
        (Multiplicative.toAdd (first j) +
          Multiplicative.toAdd (second j))) = _
    simp only [zpow_add, Finset.prod_mul_distrib]

end SymPlGH.Core
