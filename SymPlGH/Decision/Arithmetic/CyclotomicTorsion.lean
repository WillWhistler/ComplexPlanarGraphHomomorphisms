module

public import SymPlGH.Core.BoundedDegreeRootsOfUnity
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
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
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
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
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.WithTopology

/-!
# Roots of unity of the cyclotomic field of an even order

Theorem 41.3 works with a positive even period `N` over `K=ℚ(ζ_N)` before external normalization. The torsion
of `K^×` is exactly `μ_N`, and for `X,Y∈K` the test `B(X,Y)=0` accepts the axes and precisely the pairs off
them with torsion ratio.

For an even `N`, every root of unity of `ℚ(ζ_N)` is an `N`-th root of unity: a root of order `m` and a primitive
`N`-th root give a primitive root of order `lcm(N, m)` in `ℚ(ζ_N)`, so `φ(lcm(N, m)) ≤ φ(N)`, and for even `N`
this forces `m ∣ N` (`eq_of_dvd_of_totient_le`).

* `pow_eq_one_of_mem_cyclotomicClosure`: a complex number of finite order in the subfield generated by the
  `N`-th roots of unity has `N`-th power one.
* `pow_eq_pow_of_cyclotomicClosure`: two nonzero numbers of that subfield with a ratio of finite order have equal
  `N`-th powers; with one common scalar factor this is the flatness of a table at `N`.
-/

@[expose] public section

namespace SymPlGH.Decision.Arithmetic

open Polynomial

/-- The subfield of `ℂ` generated by the `N`-th roots of unity. -/
noncomputable def cyclotomicClosure (N : ℕ) : Subfield ℂ := Subfield.closure {z : ℂ | z ^ N = 1}

/-- **A multiple of an even number with no larger totient is that number.** -/
theorem eq_of_dvd_of_totient_le {N L : ℕ} (hN : Even N) (hN0 : 0 < N) (hdvd : N ∣ L) (hL : 0 < L)
    (hφ : L.totient ≤ N.totient) : L = N := by
  obtain ⟨k, rfl⟩ := hdvd
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hL
  by_contra hne
  have hk1 : k ≠ 1 := by
    rintro rfl
    exact hne (mul_one N)
  have hp : k.minFac.Prime := Nat.minFac_prime hk1
  have hdvd' : k.minFac * N ∣ N * k := by
    rw [mul_comm]
    exact mul_dvd_mul_left N (Nat.minFac_dvd k)
  have hle : (k.minFac * N).totient ≤ (N * k).totient :=
    Nat.le_of_dvd (Nat.totient_pos.2 hL) (Nat.totient_dvd_of_dvd hdvd')
  have hφN : 0 < N.totient := Nat.totient_pos.2 hN0
  have hlow : 2 * N.totient ≤ (k.minFac * N).totient := by
    by_cases hpN : k.minFac ∣ N
    · rw [Nat.totient_mul_of_dvd hpN]
      exact Nat.mul_le_mul_right _ hp.two_le
    · rw [Nat.totient_mul ((Nat.Prime.coprime_iff_not_dvd hp).2 hpN), Nat.totient_prime hp]
      have h2 : k.minFac ≠ 2 := by
        rintro h2
        exact hpN (h2 ▸ even_iff_two_dvd.1 hN)
      have h3 : 3 ≤ k.minFac := by
        have := hp.two_le
        omega
      exact Nat.mul_le_mul_right _ (by omega)
  omega

/-- **The roots of unity of `ℚ(ζ_N)`, `N` even, are the `N`-th roots of unity**: a complex number of finite
order in the subfield generated by the `N`-th roots of unity has `N`-th power one. -/
theorem pow_eq_one_of_mem_cyclotomicClosure {N : ℕ} (hN : Even N) (hN0 : 0 < N) {r : ℂ}
    (hr : r ∈ cyclotomicClosure N) (hfin : IsOfFinOrder r) : r ^ N = 1 := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / N) with hζdef
  have hζ : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp N hN0.ne'
  have hint : IsIntegral ℚ ζ := (hζ.isIntegral hN0).tower_top
  let F : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {ζ}
  have : FiniteDimensional ℚ F := IntermediateField.adjoin.finiteDimensional hint
  have : NeZero N := ⟨hN0.ne'⟩
  have hζF : ζ ∈ F := IntermediateField.mem_adjoin_simple_self ℚ ζ
  -- the subfield generated by the `N`-th roots of unity lies in `ℚ(ζ)`
  have hle : cyclotomicClosure N ≤ F.toSubfield := by
    refine Subfield.closure_le.2 fun z hz => ?_
    obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
    exact pow_mem hζF i
  have hrF : r ∈ F := hle hr
  set m := orderOf r with hm
  have hm0 : 0 < m := hfin.orderOf_pos
  have hr' : IsPrimitiveRoot r m := IsPrimitiveRoot.orderOf r
  -- a primitive root of order `lcm(N, m)` in `ℚ(ζ)`
  have hL := hζ.pow_mul_pow_lcm hr' hN0.ne' hm0.ne'
  set μ := ζ ^ (N / Nat.factorizationLCMLeft N m) * r ^ (m / Nat.factorizationLCMRight N m) with hμ
  have hμF : μ ∈ F := mul_mem (pow_mem hζF _) (pow_mem hrF _)
  have hLF : IsPrimitiveRoot (⟨μ, hμF⟩ : F) (Nat.lcm N m) :=
    IsPrimitiveRoot.of_map_of_injective (f := F.val) (h := hL) Subtype.val_injective
  have hlcm0 : 0 < Nat.lcm N m := Nat.lcm_pos hN0 hm0
  have hφ : (Nat.lcm N m).totient ≤ N.totient := by
    have h1 := totient_le_finrank_of_isPrimitiveRoot hLF hlcm0
    have h2 : Module.finrank ℚ F = N.totient := by
      rw [IntermediateField.adjoin.finrank hint, ← cyclotomic_eq_minpoly_rat hζ hN0, natDegree_cyclotomic]
    rw [h2] at h1
    exact h1
  have hEq := eq_of_dvd_of_totient_le hN hN0 (Nat.dvd_lcm_left N m) hlcm0 hφ
  have hmN : m ∣ N := by
    have := Nat.dvd_lcm_right N m
    rwa [hEq] at this
  exact orderOf_dvd_iff_pow_eq_one.1 hmN

/-- **Equal `N`-th powers** of two nonzero numbers of `ℚ(ζ_N)`, `N` even, with a ratio of finite order. -/
theorem pow_eq_pow_of_cyclotomicClosure {N : ℕ} (hN : Even N) (hN0 : 0 < N) {a b : ℂ}
    (ha : a ∈ cyclotomicClosure N) (hb : b ∈ cyclotomicClosure N) (hb0 : b ≠ 0)
    (htor : IsOfFinOrder (a / b)) : a ^ N = b ^ N := by
  have h := pow_eq_one_of_mem_cyclotomicClosure hN hN0 (div_mem ha hb) htor
  rw [div_pow] at h
  exact (div_eq_one_iff_eq (pow_ne_zero _ hb0)).1 h

end SymPlGH.Decision.Arithmetic
