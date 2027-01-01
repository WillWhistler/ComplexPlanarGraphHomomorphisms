module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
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
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Polynomial.Monomial
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Star.Pi
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Set.Finite.Lemmas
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
public import Mathlib.RingTheory.Localization.FractionRing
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
# Saturated power sums

When every positive power sum of unit phases has zero norm or full
norm, one positive power makes all the phases equal. This is the
cross-ratio step for a flat modulus square of a row Gram.
-/

@[expose] public section

namespace SymPlGH

open Complex
open scoped ComplexConjugate

variable {I : Type*} [Fintype I] [Nonempty I]

/-- Unit complex numbers attaining the full norm in their sum coincide. -/
theorem eq_of_norm_sum_eq_card (u : I → ℂ) (unit : ∀ i, ‖u i‖ = 1)
    (saturated : ‖∑ i, u i‖ = Fintype.card I) (i j : I) :
    u i = u j := by
  let S : ℂ := ∑ i, u i
  let c := (Fintype.card I : ℝ)
  have hc : 0 < c := by
    change (0 : ℝ) < (Fintype.card I : ℝ)
    exact_mod_cast (Fintype.card_pos (α := I))
  have hn : S ≠ 0 := by
    intro h
    change ‖S‖ = c at saturated
    rw [h, norm_zero] at saturated
    exact hc.ne' saturated.symm
  let v (i : I) : ℂ := u i / S
  have unitV (i : I) : ‖v i‖ = 1 / c := by
    change ‖u i / S‖ = 1 / c
    rw [norm_div, unit, saturated]
  have hsum : ∑ i, v i = 1 := by
    change ∑ i, u i / S = 1
    rw [← Finset.sum_div, div_self hn]
  have realSum : ∑ i, (v i).re = 1 := by
    have h := congrArg reAddGroupHom hsum
    rw [map_sum] at h
    change (∑ i, (v i).re) = (1 : ℂ).re at h
    simpa only [one_re] using h
  have bound : ∀ i ∈ Finset.univ, (v i).re ≤ (1 / c) := by
    intro i _
    exact (re_le_norm _).trans_eq (unitV i)
  have equality : ∑ i, (v i).re = ∑ _ : I, 1 / c := by
    rw [realSum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div,
      div_self hc.ne']
  have realPart (i : I) : (v i).re = 1 / c :=
    (Finset.sum_eq_sum_iff_of_le bound).mp equality i (Finset.mem_univ _)
  have imaginaryPart (i : I) : (v i).im = 0 := by
    have h := normSq_eq_norm_sq (v i)
    rw [normSq_apply, unitV, realPart] at h
    nlinarith
  have h : v i = v j := Complex.ext
    ((realPart i).trans (realPart j).symm)
    ((imaginaryPart i).trans (imaginaryPart j).symm)
  exact (div_left_inj₀ hn).mp h

end SymPlGH
