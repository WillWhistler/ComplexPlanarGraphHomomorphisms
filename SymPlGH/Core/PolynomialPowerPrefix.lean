module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Tactic
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Star.Pi
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TypeStar

/-!
# Recover a polynomial from a power and its constant coefficient

A coefficient of a power depends linearly on the first unknown
coefficient once the lower coefficients have been fixed. The
nonzero constant coefficient and the positive power determine
the normalization in characteristic zero.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open Polynomial
open scoped Classical BigOperators

variable {K : Type*} [Field K]

private theorem coeff_mul_single_initial (A B : Polynomial K) (n : ℕ)
    (vanishes : ∀ j < n, A.coeff j = 0) :
    (A * B).coeff n = A.coeff n * B.coeff 0 := by
  rw [coeff_mul,Finset.sum_eq_single (n,0)]
  · intro p mem different
    have total : p.1 + p.2 = n := Finset.mem_antidiagonal.mp mem
    have smaller : p.1 < n := by
      by_contra! large
      exact different (Prod.ext (by omega) (by omega))
    rw [vanishes _ smaller,zero_mul]
  · simp

/-- The degree-`n` coefficient of the difference of two powers is
linear in the degree-`n` difference if their lower coefficients agree. -/
theorem coeff_power_sub_of_prefix (A B : Polynomial K) {n : ℕ} (positive : 0 < n)
    (exponent : ℕ) (same : ∀ j < n, A.coeff j = B.coeff j) :
    (A^exponent).coeff n - (B^exponent).coeff n =
      (A.coeff n - B.coeff n) * ((exponent : K) * A.coeff 0^(exponent-1)) := by
  let tail := ∑ i ∈ Finset.range exponent, A^i * B^(exponent-1-i)
  have powerConstant (U : Polynomial K) (k : ℕ) : (U^k).coeff 0 = U.coeff 0^k := by
    simp only [coeff_zero_eq_eval_zero,eval_pow]
  have constant : tail.coeff 0 = (exponent : K) * A.coeff 0^(exponent-1) := by
    have product (i : ℕ) (mem : i ∈ Finset.range exponent) :
        (A^i * B^(exponent-1-i)).coeff 0 = A.coeff 0^(exponent-1) := by
      rw [mul_coeff_zero,powerConstant,powerConstant,← same 0 positive,← pow_add,
        Nat.add_sub_of_le (Nat.le_sub_one_of_lt (Finset.mem_range.mp mem))]
    simp only [tail, finsetSum_coeff]
    rw [Finset.sum_congr rfl product]
    simp
  rw [← coeff_sub,← (Commute.all A B).mul_geom_sum₂ exponent]
  change ((A - B) * tail).coeff n = _
  rw [coeff_mul_single_initial _ _ _ (fun j small => by rw [coeff_sub,same j small,sub_self]),
    coeff_sub,constant]

/-- Compute the ascending coefficients of a root with the supplied
constant. Each stage retains the already recovered coefficients. -/
def recoverPowerPrefix (power : Polynomial K) (exponent : ℕ) (constant : K) : ℕ → Polynomial K
  | 0 => C constant
  | n + 1 =>
    let earlier := recoverPowerPrefix power exponent constant n
    earlier + monomial (n+1)
      ((power.coeff (n+1) - (earlier^exponent).coeff (n+1)) /
        ((exponent : K) * constant^(exponent-1)))

/-- The recovered power prefix of order `n` has degree at most `n`. -/
theorem recoverPowerPrefix_natDegree_le (power : Polynomial K) (exponent : ℕ) (constant : K)
    (n : ℕ) : (recoverPowerPrefix power exponent constant n).natDegree ≤ n := by
  induction n with
  | zero => simp [recoverPowerPrefix]
  | succ n ih =>
    rw [recoverPowerPrefix]
    exact natDegree_add_le_of_degree_le (ih.trans (Nat.le_succ _)) (natDegree_monomial_le _)

/-- The recovered power prefix of order `n` of `root ^ exponent` has the coefficients of `root` up
    to degree `n`. -/
theorem recoverPowerPrefix_coeff [CharZero K] (root : Polynomial K) {exponent : ℕ}
    (positive : 0 < exponent) (constantLive : root.coeff 0 ≠ 0) :
    ∀ n j, j ≤ n → (recoverPowerPrefix (root^exponent) exponent (root.coeff 0) n).coeff j = root.coeff j := by
  have denominatorLive : (exponent : K) * root.coeff 0^(exponent-1) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr positive.ne') (pow_ne_zero _ constantLive)
  intro n
  induction n with
  | zero => intro j bound; have : j = 0 := Nat.eq_zero_of_le_zero bound; subst j; simp [recoverPowerPrefix]
  | succ n ih =>
    intro j bound
    let earlier := recoverPowerPrefix (root^exponent) exponent (root.coeff 0) n
    rw [recoverPowerPrefix,coeff_add,coeff_monomial,Finsupp.single_apply]
    simp only [@eq_comm ℕ j]
    change earlier.coeff j + (if n+1 = j then _ else 0) = _
    by_cases equal : n+1 = j
    · subst j
      rw [ite_eq_left rfl]
      have new := coeff_power_sub_of_prefix root earlier (Nat.succ_pos n) exponent
        (fun k small => (ih k (Nat.le_of_lt_succ small)).symm)
      rw [new,mul_div_cancel_right₀ _ denominatorLive]
      ring
    · rw [ite_eq_right equal,add_zero]
      exact ih j (by omega)

/-- A complete prefix of a polynomial with a prescribed nonzero
constant determines it from its known power. -/
theorem recoverPowerPrefix_eq [CharZero K] (root : Polynomial K) {exponent cap : ℕ}
    (positive : 0 < exponent) (constantLive : root.coeff 0 ≠ 0) (bound : root.natDegree ≤ cap) :
    recoverPowerPrefix (root^exponent) exponent (root.coeff 0) cap = root := by
  ext j
  by_cases low : j ≤ cap
  · exact recoverPowerPrefix_coeff root positive constantLive cap j low
  · rw [coeff_eq_zero_of_natDegree_lt ((recoverPowerPrefix_natDegree_le _ _ _ _).trans_lt (lt_of_not_ge low)),
      coeff_eq_zero_of_natDegree_lt (bound.trans_lt (lt_of_not_ge low))]

end SymPlGH
