/-
Adapted from `planar-homomorphisms-lean/PlanarHom/BiasedBinaryPrimeNormalization.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.BiasedBinaryRealEmbedding
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.Nat.Prime.Infinite
public import Batteries.Data.List.Count
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Star.Pi
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam

/-! A fixed rational prime separates the occupied-degree statistic in a real
number field. This converts the joint-product gate into a single interaction
product after attaching the available unary (1,p) at both edge endpoints. -/

@[expose] public section

namespace PlanarHom.BiasedBinaryProductSeparation

private theorem rational_valuation_zero (q : ℚ) (hq : q≠0) (p : ℕ)
    (hn : q.num.natAbs<p) (hd : q.den<p) : padicValRat p q=0 := by
  unfold padicValRat padicValInt
  rw [multiplicity_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt
      (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hq)) hn),
    multiplicity_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt q.den_pos hd)]
  simp

/-- The prime is fixed by the three coefficients, independent of the input. -/
theorem exists_common_unit_prime (a b c : ℚ) (ha : a≠0) (hb : b≠0) (hc : c≠0) :
    ∃ p : ℕ,p.Prime ∧ padicValRat p a=0 ∧ padicValRat p b=0 ∧ padicValRat p c=0 := by
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes
    (a.num.natAbs+a.den+b.num.natAbs+b.den+c.num.natAbs+c.den+1)
  refine ⟨p,hprime,rational_valuation_zero a ha p (by omega) (by omega),
    rational_valuation_zero b hb p (by omega) (by omega),
    rational_valuation_zero c hc p (by omega) (by omega)⟩

variable {K : Type*} [Field K] [Algebra ℚ K] [Module.Finite ℚ K]

theorem exists_norm_unit_prime (a b c : K) (ha : a≠0) (hb : b≠0) (hc : c≠0) :
    ∃ p : ℕ,p.Prime ∧ padicValRat p (Algebra.norm ℚ a)=0 ∧
      padicValRat p (Algebra.norm ℚ b)=0 ∧ padicValRat p (Algebra.norm ℚ c)=0 :=
  exists_common_unit_prime _ _ _ (Algebra.norm_ne_zero_iff.mpr ha)
    (Algebra.norm_ne_zero_iff.mpr hb) (Algebra.norm_ne_zero_iff.mpr hc)

namespace EdgeCounts

theorem normalized_product (s : EdgeCounts) (a b c p : K) :
    s.product a (b*p) (c*p^2)=s.product a b c*p^s.occupiedDegree := by
  simp only [product,occupiedDegree,mul_pow,pow_add,pow_mul]
  ring

/-- Taking the p-adic valuation after the field norm reads the occupied degree
of the normalized interaction exactly, scaled by the fixed field dimension. -/
theorem normalized_norm_valuation (s : EdgeCounts) (a b c : K) (p : ℕ)
    (hp : p.Prime) (ha : a≠0) (hb : b≠0) (hc : c≠0)
    (hva : padicValRat p (Algebra.norm ℚ a)=0)
    (hvb : padicValRat p (Algebra.norm ℚ b)=0)
    (hvc : padicValRat p (Algebra.norm ℚ c)=0) :
    padicValRat p (Algebra.norm ℚ (s.product a (b*(p:K)) (c*(p:K)^2)))=
      (s.occupiedDegree : ℤ)*(Module.finrank ℚ K : ℤ) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hna : Algebra.norm ℚ a≠0 := Algebra.norm_ne_zero_iff.mpr ha
  have hnb : Algebra.norm ℚ b≠0 := Algebra.norm_ne_zero_iff.mpr hb
  have hnc : Algebra.norm ℚ c≠0 := Algebra.norm_ne_zero_iff.mpr hc
  have hpq : (p:ℚ)≠0 := by exact_mod_cast hp.ne_zero
  have hnp : Algebra.norm ℚ (p:K)=(p:ℚ)^Module.finrank ℚ K := by
    rw [← map_natCast (algebraMap ℚ K),Algebra.norm_algebraMap]
  rw [normalized_product]
  simp only [product,map_mul,map_pow,hnp]
  rw [padicValRat.mul (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hna)
      (pow_ne_zero _ hnb)) (pow_ne_zero _ hnc))
      (pow_ne_zero _ (pow_ne_zero _ hpq)),
    padicValRat.mul (mul_ne_zero (pow_ne_zero _ hna) (pow_ne_zero _ hnb)) (pow_ne_zero _ hnc),
    padicValRat.mul (pow_ne_zero _ hna) (pow_ne_zero _ hnb)]
  simp only [padicValRat.pow,padicValRat.self hp.one_lt,
    hva,hvb,hvc,mul_zero,zero_add,mul_one]

/-- Equality of the one normalized source product already forces equal degree. -/
theorem degree_eq_of_normalized_product (s t : EdgeCounts) (a b c : K) (p : ℕ)
    (hp : p.Prime) (ha : a≠0) (hb : b≠0) (hc : c≠0)
    (hva : padicValRat p (Algebra.norm ℚ a)=0)
    (hvb : padicValRat p (Algebra.norm ℚ b)=0)
    (hvc : padicValRat p (Algebra.norm ℚ c)=0)
    (he : s.product a (b*(p:K)) (c*(p:K)^2)=t.product a (b*(p:K)) (c*(p:K)^2)) :
    s.occupiedDegree=t.occupiedDegree := by
  have hv := congrArg (fun x : K => padicValRat p (Algebra.norm ℚ x)) he
  rw [normalized_norm_valuation s a b c p hp ha hb hc hva hvb hvc,
    normalized_norm_valuation t a b c p hp ha hb hc hva hvb hvc] at hv
  have hd : (Module.finrank ℚ K : ℤ)≠0 := by
    exact_mod_cast (Nat.ne_of_gt (Module.finrank_pos (R:=ℚ) (M:=K)))
  exact_mod_cast mul_right_cancel₀ hd hv
end EdgeCounts
end PlanarHom.BiasedBinaryProductSeparation
