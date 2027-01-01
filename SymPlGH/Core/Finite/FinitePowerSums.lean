module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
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
# Finite power sums separate nonzero bases

A finite weighted sum of powers of distinct nonzero field elements cannot
vanish at every positive exponent unless every weight vanishes. This is
the Vandermonde step used when traces of matrix powers are expressed as
power sums of their eigenvalues. The result works over any field.
-/

@[expose] public section

namespace SymPlGH

open scoped Matrix

universe u

/-- Explicit inversion of the finite moment system. The transpose of
the Vandermonde matrix has rows indexed by powers and columns indexed
by distinct values. Unlike the uniqueness lemma above, this theorem
gives the exact arithmetic expression for every class count. -/
theorem recover_coefficients_of_finitePowerMoments
    {K : Type u} [Field K]
    (S : Finset K) (coeff : K → K) :
    let node : Fin S.card → K := fun i => (S.equivFin.symm i).1;
    ((Matrix.vandermonde node)ᵀ)⁻¹ *ᵥ
      (fun k : Fin S.card =>
        ∑ value ∈ S, coeff value * value ^ k.val) =
      fun i => coeff (node i) := by
  classical
  let n := S.card
  let e := S.equivFin
  let node : Fin n → K := fun i => (e.symm i).1
  let V := (Matrix.vandermonde node)ᵀ
  have hnode : Function.Injective node := by
    intro i j hij
    exact e.symm.injective (Subtype.val_injective hij)
  have hdet : V.det ≠ 0 := by
    simpa only [V, Matrix.det_transpose] using
      (Matrix.det_vandermonde_ne_zero_iff.mpr hnode)
  have hunit : IsUnit V.det := isUnit_iff_ne_zero.mpr hdet
  have hsumEquiv (f : K → K) :
      ∑ value ∈ S, f value = ∑ i : Fin n, f (node i) := by
    conv_lhs => rw [← S.sum_coe_sort f]
    exact Fintype.sum_equiv e (fun x => f x.1)
      (fun i => f (node i)) (fun x => by simp [node])
  have hmoments :
      (fun k : Fin n =>
        ∑ value ∈ S, coeff value * value ^ k.val) =
      V *ᵥ (fun i => coeff (node i)) := by
    funext k
    rw [hsumEquiv]
    simp [Matrix.mulVec, dotProduct, V,
      Matrix.transpose_apply, Matrix.vandermonde_apply, mul_comm]
  rw [hmoments]
  change V⁻¹ *ᵥ (V *ᵥ fun i => coeff (node i)) =
    (fun i => coeff (node i))
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul V hunit,
    Matrix.one_mulVec]

/-- The same inversion formula for any injective indexed node list.
This is the form needed when a machine enumerates distinct candidates
in its own order. -/
theorem recover_coefficients_of_injectivePowerMoments
    {K : Type u} [Field K]
    {n : ℕ} (node : Fin n → K)
    (hinjective : Function.Injective node)
    (coeff : Fin n → K) :
    ((Matrix.vandermonde node)ᵀ)⁻¹ *ᵥ
      (fun k : Fin n =>
        ∑ i : Fin n, coeff i * node i ^ k.val) = coeff := by
  classical
  let V := (Matrix.vandermonde node)ᵀ
  have hdet : V.det ≠ 0 := by
    simpa only [V, Matrix.det_transpose] using
      (Matrix.det_vandermonde_ne_zero_iff.mpr hinjective)
  have hunit : IsUnit V.det := isUnit_iff_ne_zero.mpr hdet
  have hmoments :
      (fun k : Fin n =>
        ∑ i : Fin n, coeff i * node i ^ k.val) =
      V *ᵥ coeff := by
    funext k
    simp [Matrix.mulVec, dotProduct, V,
      Matrix.transpose_apply, Matrix.vandermonde_apply, mul_comm]
  rw [hmoments]
  change V⁻¹ *ᵥ (V *ᵥ coeff) = coeff
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul V hunit,
    Matrix.one_mulVec]

/-- A duplicate-free list may supply the Vandermonde node order
directly. Its list length is the matrix dimension. -/
theorem recover_coefficients_of_nodupListPowerMoments
    {K : Type u} [Field K]
    (nodes : List K) (hnodup : nodes.Nodup)
    (coeff : K → K) :
    let node : Fin nodes.length → K := nodes.get
    ((Matrix.vandermonde node)ᵀ)⁻¹ *ᵥ
      (fun k : Fin nodes.length =>
        ∑ i : Fin nodes.length,
          coeff (node i) * node i ^ k.val) =
      fun i => coeff (node i) := by
  let node : Fin nodes.length → K := nodes.get
  exact recover_coefficients_of_injectivePowerMoments node
    (List.nodup_iff_injective_get.mp hnodup)
    (fun i => coeff (node i))

/-- A duplicate-free list's finite-set sum can be indexed by its
physical positions. -/
theorem nodupList_sum_toFinset_eq_sum_get
    {A M : Type*} [DecidableEq A] [AddCommMonoid M]
    (nodes : List A) (hnodup : nodes.Nodup)
    (f : A → M) :
    ∑ value ∈ nodes.toFinset, f value =
      ∑ i : Fin nodes.length, f (nodes.get i) := by
  calc
    ∑ value ∈ nodes.toFinset, f value =
        (nodes.map f).sum := List.sum_toFinset f hnodup
    _ = ((List.ofFn nodes.get).map f).sum := by
      rw [List.ofFn_get]
    _ = ∑ i : Fin nodes.length, f (nodes.get i) := by
      rw [List.map_ofFn, List.sum_ofFn]
      rfl

end SymPlGH
