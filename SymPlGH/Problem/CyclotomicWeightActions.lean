module

public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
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
public import Mathlib.Algebra.Algebra.ZMod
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
public import Mathlib.Data.PNat.Prime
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
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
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
# Coprime cyclotomic weight actions

An automorphism of the combined cyclotomic field can fix one root
order and act by a supplied coprime power on the other. In an even
cyclotomic field finite-order elements already have the defining
root order as a period.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open Polynomial IsCyclotomicExtension

private theorem coprime_congr_modulus {a b n : ℕ} (h : a ≡ b [MOD n]) :
    a.Coprime n ↔ b.Coprime n := by
  change a % n = b % n at h
  unfold Nat.Coprime
  rw [Nat.gcd_comm a n, Nat.gcd_comm b n, Nat.gcd_rec n a, Nat.gcd_rec n b, h]

/-- The Chinese remainder automorphism fixes all roots of the
first order and raises all roots of the second order to the
specified coprime power. -/
theorem exists_cyclotomic_weight_action
    (K : Type*) [Field K] [Algebra ℚ K] (d p m : ℕ)
    [IsCyclotomicExtension {d * p} ℚ K]
    (hd : 0 < d) (hp : 0 < p) (coprime : d.Coprime p) (power : m.Coprime p) :
    ∃ σ : K ≃ₐ[ℚ] K,
      (∀ x : K, x ^ d = 1 → σ x = x) ∧
      (∀ x : K, x ^ p = 1 → σ x = x ^ m) := by
  let _ : NeZero (d * p) := ⟨(Nat.mul_pos hd hp).ne'⟩
  let e := Nat.chineseRemainder coprime 1 m
  have copD : e.val.Coprime d := (coprime_congr_modulus e.property.1).mpr (Nat.coprime_one_left d)
  have copP : e.val.Coprime p := (coprime_congr_modulus e.property.2).mpr power
  have co : e.val.Coprime (d * p) := copD.mul_right copP
  let ζ := IsCyclotomicExtension.zeta (d * p) ℚ K
  have ζRoot : IsPrimitiveRoot ζ (d * p) := IsCyclotomicExtension.zeta_spec _ _ _
  have primitive : IsPrimitiveRoot (ζ ^ e.val) (d * p) :=
    ζRoot.pow_of_coprime _ co
  let σ := IsCyclotomicExtension.fromZetaAut primitive
    (cyclotomic.irreducible_rat (Nat.mul_pos hd hp))
  have σζ : σ ζ = ζ ^ e.val :=
    IsCyclotomicExtension.fromZetaAut_spec primitive (cyclotomic.irreducible_rat (Nat.mul_pos hd hp))
  have sigmaRead (x : K) (root : x ^ (d * p) = 1) : σ x = x ^ e.val := by
    obtain ⟨k, _, rfl⟩ := ζRoot.eq_pow_of_pow_eq_one root
    rw [map_pow, σζ, ← pow_mul, Nat.mul_comm e.val k, pow_mul]
  refine ⟨σ, ?_, ?_⟩
  · intro x h
    have root : x ^ (d * p) = 1 := by rw [pow_mul, h, one_pow]
    rw [sigmaRead x root, pow_eq_pow_of_modEq e.property.1 h, pow_one]
  · intro x h
    have root : x ^ (d * p) = 1 := by rw [Nat.mul_comm, pow_mul, h, one_pow]
    rw [sigmaRead x root, pow_eq_pow_of_modEq e.property.2 h]

/-- If the defining cyclotomic order is even, it is a period for
every finite-order element in that field. -/
theorem pow_eq_one_of_evenCyclotomic
    {K : Type*} [Field K] [NumberField K] {n : ℕ}
    [IsCyclotomicExtension {n} ℚ K] (positive : 0 < n) (even : Even n)
    {x : K} (finite : IsOfFinOrder x) : x ^ n = 1 := by
  let _ : NeZero n := ⟨positive.ne'⟩
  have xOrder : orderOf x ≠ 0 := finite.orderOf_pos.ne'
  have prim := IsPrimitiveRoot.orderOf x
  have ζRoot := IsCyclotomicExtension.zeta_spec n ℚ K
  have bound := IsPrimitiveRoot.lcm_totient_le_finrank prim ζRoot
    (cyclotomic.irreducible_rat (Nat.lcm_pos (Nat.pos_of_ne_zero xOrder) positive))
  rw [IsCyclotomicExtension.finrank K (cyclotomic.irreducible_rat positive)] at bound
  obtain ⟨r, hr⟩ := _root_.dvd_lcm_right (orderOf x) n
  change Nat.lcm (orderOf x) n = n * r at hr
  rw [hr] at bound
  have φpos : 0 < n.totient := Nat.totient_pos.mpr positive
  have small := (mul_le_iff_le_one_right φpos).mp
    ((Nat.totient_super_multiplicative n r).trans bound)
  have rpos : 0 < r := by
    by_contra! h
    have rzero : r = 0 := Nat.eq_zero_of_le_zero h
    rw [rzero, mul_zero] at hr
    exact (Nat.lcm_pos (Nat.pos_of_ne_zero xOrder) positive).ne' hr
  rcases (Nat.dvd_prime Nat.prime_two).mp (Nat.dvd_two_of_totient_le_one rpos small) with h | h
  · rw [h, mul_one] at hr
    have divides : orderOf x ∣ n := hr ▸ _root_.dvd_lcm_left (orderOf x) n
    obtain ⟨q, hq⟩ := divides
    rw [hq, pow_mul, pow_orderOf_eq_one, one_pow]
  · rw [h, Nat.mul_comm n 2, Nat.totient_two_mul_of_even even] at bound
    omega

end SymPlGH.TwoSorted
