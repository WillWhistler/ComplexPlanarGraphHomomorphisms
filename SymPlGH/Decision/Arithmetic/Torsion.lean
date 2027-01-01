module

public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.Data.Nat.Factorization.Basic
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
# A uniform exponent for the roots of unity of a number field

Section 40: in a field of degree at most `D` every root of unity has order dividing
`T(D)=lcm(1,...,2D)`. As there, a primitive root of order `n` generates a field of degree
`φ(n) ≤ D`, and for a prime power `p^a` exactly dividing `n`, `p^a ≤ 2 φ(p^a) ≤ 2 φ(n) ≤ 2D`, so
every such prime power divides `lcm(1, …, 2D)`, hence so does `n`.

`torsionExp D` is that least common multiple (`torsionExp_pos`), and
`pow_torsionExp_eq_one` says that every element of finite order of a
field of degree at most `D` over `ℚ` has `torsionExp D`-th power one. Torsion
tests on numbers of such a field are therefore single exact equations.
-/

@[expose] public section

namespace SymPlGH.Decision.Arithmetic

open Polynomial

/-- `lcm(1, …, 2D)`. -/
def torsionExp (D : ℕ) : ℕ := ((List.range (2 * D)).map (· + 1)).foldl Nat.lcm 1

/-- The start value divides the left-fold lcm of a list. -/
theorem dvd_foldl_lcm (l : List ℕ) (a : ℕ) : a ∣ l.foldl Nat.lcm a := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => exact (Nat.dvd_lcm_left a x).trans (ih _)

/-- Every member of a list divides its left-fold lcm. -/
theorem mem_dvd_foldl_lcm (l : List ℕ) (a : ℕ) : ∀ x ∈ l, x ∣ l.foldl Nat.lcm a := by
  induction l generalizing a with
  | nil => simp
  | cons y l ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact (Nat.dvd_lcm_right a x).trans (dvd_foldl_lcm l _)
    · exact ih _ x hx

/-- The left-fold lcm of positive numbers from a positive start is positive. -/
theorem foldl_lcm_pos (l : List ℕ) (a : ℕ) (ha : 0 < a) (hl : ∀ x ∈ l, 0 < x) :
    0 < l.foldl Nat.lcm a := by
  induction l generalizing a with
  | nil => simpa
  | cons y l ih =>
    exact ih _ (Nat.lcm_pos ha (hl y (by simp))) fun x hx => hl x (by simp [hx])

/-- The torsion exponent `torsionExp D = lcm(1, …, 2D)` is positive. -/
theorem torsionExp_pos (D : ℕ) : 0 < torsionExp D :=
  foldl_lcm_pos _ _ one_pos fun x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; omega

/-- Every `k` with `1 ≤ k ≤ 2D` divides the torsion exponent `torsionExp D`. -/
theorem dvd_torsionExp {D k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ 2 * D) : k ∣ torsionExp D :=
  mem_dvd_foldl_lcm _ _ k (List.mem_map.2 ⟨k - 1, List.mem_range.2 (by omega), by omega⟩)

/-- `p^a ≤ 2 φ(p^a)` for a prime `p` and `a ≥ 1`. -/
theorem prime_pow_le_two_totient {p a : ℕ} (hp : p.Prime) (ha : 0 < a) :
    p ^ a ≤ 2 * (p ^ a).totient := by
  rw [Nat.totient_prime_pow hp ha]
  have h2 := hp.two_le
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  rw [pow_succ, Nat.add_sub_cancel]
  have : p ≤ 2 * (p - 1) := by omega
  calc p ^ b * p ≤ p ^ b * (2 * (p - 1)) := Nat.mul_le_mul_left _ this
    _ = 2 * (p ^ b * (p - 1)) := by ring

/-- An order with totient at most `D` divides `lcm(1, …, 2D)`. -/
theorem dvd_torsionExp_of_totient_le {n D : ℕ} (hn : 0 < n) (h : n.totient ≤ D) :
    n ∣ torsionExp D := by
  rw [← Nat.factorization_le_iff_dvd hn.ne' (torsionExp_pos D).ne']
  intro p
  by_cases hp : p.Prime
  · by_cases ha : n.factorization p = 0
    · rw [ha]; exact Nat.zero_le _
    have hdvd : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
    have ht : (p ^ n.factorization p).totient ≤ D :=
      (Nat.le_of_dvd (Nat.totient_pos.2 hn) (Nat.totient_dvd_of_dvd hdvd)).trans h
    have hle := prime_pow_le_two_totient hp (Nat.pos_of_ne_zero ha)
    have h1 : 1 ≤ p ^ n.factorization p := Nat.one_le_pow _ _ hp.pos
    exact (hp.pow_dvd_iff_le_factorization (torsionExp_pos D).ne').1
      (dvd_torsionExp h1 (by omega))
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- **Roots of unity of a field of degree at most `D`** have
`torsionExp D`-th power one (Lemma 17.29). -/
theorem pow_torsionExp_eq_one {L : Type*} [Field L] [CharZero L] [FiniteDimensional ℚ L]
    {D : ℕ} (hD : Module.finrank ℚ L ≤ D) {ζ : L} (hζ : IsOfFinOrder ζ) :
    ζ ^ torsionExp D = 1 := by
  have hn := hζ.orderOf_pos
  have hprim : IsPrimitiveRoot ζ (orderOf ζ) := IsPrimitiveRoot.orderOf ζ
  have hirr : Irreducible (cyclotomic (Nat.lcm (orderOf ζ) (orderOf ζ)) ℚ) := by
    rw [Nat.lcm_self]; exact cyclotomic.irreducible_rat hn
  have htot := IsPrimitiveRoot.lcm_totient_le_finrank (K := ℚ) hprim hprim hirr
  rw [Nat.lcm_self] at htot
  exact orderOf_dvd_iff_pow_eq_one.1 (dvd_torsionExp_of_totient_le hn (htot.trans hD))

end SymPlGH.Decision.Arithmetic
