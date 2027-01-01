module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.FieldTheory.Minpoly.Field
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
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.Algebra.Subalgebra.Pointwise
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Group.Subgroup
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Hom.Units
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Analysis.Asymptotics.Prod
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Filtered.Connected
public import Mathlib.CategoryTheory.Limits.Connected
public import Mathlib.CategoryTheory.Limits.Types.Images
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.ChainOfDivisors
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Finiteness.Nakayama
public import Mathlib.RingTheory.FreeCommRing
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.RingTheory.PrincipalIdealDomainOfPrime
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.Valuation.IsTrivialOn
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.WithTopology

/-!
# Prime-power obstruction for a vanishing root sum

The cyclotomic polynomial divides the integral polynomial encoding
the sum. Its value at one forces the number of terms to be divisible
by the prime, with repeated roots counted at their multiplicities.
-/

@[expose] public section

namespace SymPlGH.LamLeung

open Polynomial
open scoped BigOperators

/-- The integral polynomial relation associated with any vanishing sum is
divisible by the cyclotomic polynomial of the primitive root order. -/
theorem cyclotomic_dvd_of_vanishing_at_primitive
    {K : Type*} [Field K] [CharZero K] {ζ : K} {n : ℕ}
    (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n)
    (P : ℤ[X]) (hP : aeval ζ P = 0) :
    cyclotomic n ℤ ∣ P := by
  rw [cyclotomic_eq_minpoly hζ hn]
  exact minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hn) hP


/-- If a primitive `p`-power root of unity is a root of an integer polynomial, then `p` divides its
    value at one. -/
theorem prime_dvd_eval_one_of_primitive_primePower_root
    {K : Type*} [Field K] [CharZero K] {ζ : K} {p k : ℕ}
    (hp : p.Prime) (hζ : IsPrimitiveRoot ζ (p ^ (k + 1)))
    (P : ℤ[X]) (hP : aeval ζ P = 0) :
    (p : ℤ) ∣ P.eval 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hpos : 0 < p ^ (k + 1) := pow_pos hp.pos _
  have hdiv : cyclotomic (p ^ (k + 1)) ℤ ∣ P :=
    cyclotomic_dvd_of_vanishing_at_primitive hpos hζ P hP
  obtain ⟨Q, hQ⟩ := hdiv
  rw [hQ, eval_mul, eval_one_cyclotomic_prime_pow]
  exact dvd_mul_right _ _

/-- A vanishing sum of `p ^ (k + 1)`-th roots has length divisible by `p`.
The roots may repeat, and the exponent list is arbitrary. -/
theorem prime_dvd_length_of_vanishing_primePower
    {K : Type*} [Field K] [CharZero K] {ζ : K} {p k m : ℕ}
    (hp : p.Prime) (hζ : IsPrimitiveRoot ζ (p ^ (k + 1)))
    (a : Fin m → ℕ) (hzero : ∑ i : Fin m, ζ ^ a i = 0) :
    p ∣ m := by
  let P : ℤ[X] := ∑ i : Fin m, X ^ a i
  have hP : aeval ζ P = 0 := by simpa [P] using hzero
  have hdiv := prime_dvd_eval_one_of_primitive_primePower_root hp hζ P hP
  have hPeval : P.eval 1 = (m : ℤ) := by
    simp [P, eval_finsetSum]
  rw [hPeval] at hdiv
  exact_mod_cast hdiv

/-- The same divisibility statement for an arbitrary indexed family of roots. -/
theorem prime_dvd_length_of_vanishing_primePower_roots
    {K : Type*} [Field K] [CharZero K] {ζ : K} {p k m : ℕ}
    (hp : p.Prime) (hζ : IsPrimitiveRoot ζ (p ^ (k + 1)))
    (r : Fin m → K) (hroot : ∀ i, r i ^ (p ^ (k + 1)) = 1)
    (hzero : ∑ i, r i = 0) :
    p ∣ m := by
  have hnonzero : p ^ (k + 1) ≠ 0 := (pow_pos hp.pos _).ne'
  let _ : NeZero (p ^ (k + 1)) := ⟨hnonzero⟩
  have hrep : ∀ i : Fin m, ∃ a : ℕ, ζ ^ a = r i := by
    intro i
    obtain ⟨a, _, ha⟩ := hζ.eq_pow_of_pow_eq_one (hroot i)
    exact ⟨a, ha⟩
  choose a ha using hrep
  apply prime_dvd_length_of_vanishing_primePower hp hζ a
  simpa only [ha] using hzero


/-- A sum of an odd number of complex roots of two-power order
is nonzero. -/
theorem twoPower_sum_ne_zero_of_odd {m : ℕ} (a : ℕ) (odd : Odd m)
    (r : Fin m → ℂ) (roots : ∀ i, r i ^ (2 ^ a : ℕ) = 1) :
    ∑ i, r i ≠ 0 := by
  intro vanish
  let n := (2 : ℕ) ^ (a + 1)
  have hpos : 0 < n := pow_pos Nat.zero_lt_two _
  have ζ := Complex.isPrimitiveRoot_exp n hpos.ne'
  have roots' (i : Fin m) : r i ^ (2 ^ (a + 1) : ℕ) = 1 := by
    rw [pow_succ (2 : ℕ), pow_mul, roots i, one_pow]
  have divide := prime_dvd_length_of_vanishing_primePower_roots Nat.prime_two ζ r roots' vanish
  obtain ⟨j, hj⟩ := divide
  obtain ⟨k, hk⟩ := odd
  omega

end SymPlGH.LamLeung
