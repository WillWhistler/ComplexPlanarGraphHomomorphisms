module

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
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Polynomial.Monomial
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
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
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.Finiteness.Lattice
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
# Projective separation for cyclic matrix starters

A scalar equality on a cyclic starter propagates to all orbit
columns, and hence to the whole matrix. This provides the orbit
separation needed by three-coordinate interpolation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Matrix

variable {K : Type*} [Field K] {n : ℕ}

/-- Column j is the jth power of the transition applied to the starter. -/
def guoWilliamsCyclicOrbitColumns (transition : Matrix (Fin n) (Fin n) K)
    (starter : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  fun i j => ((transition ^ j.val) *ᵥ starter) i

/-- If the orbit of a starter vector under the transition spans the space and `transition ^ k`
    scales the starter, then `transition ^ k` is that scalar times the identity. -/
theorem guoWilliamsCyclicOrbit_scalar_of_starter_scalar
    (transition : Matrix (Fin n) (Fin n) K) (starter : Fin n → K)
    (cyclic : IsUnit (guoWilliamsCyclicOrbitColumns transition starter))
    (k : ℕ) (scale : K) (onStarter : transition ^ k *ᵥ starter = scale • starter) :
    transition ^ k = scale • (1 : Matrix (Fin n) (Fin n) K) := by
  let columns := guoWilliamsCyclicOrbitColumns transition starter
  have onColumns : transition ^ k * columns = scale • columns := by
    ext i j
    change (transition ^ k *ᵥ ((transition ^ j.val) *ᵥ starter)) i =
      (scale • ((transition ^ j.val) *ᵥ starter)) i
    apply congrFun
    calc
      _ = (transition ^ k * transition ^ j.val) *ᵥ starter := by rw [Matrix.mulVec_mulVec]
      _ = (transition ^ j.val * transition ^ k) *ᵥ starter := by
        rw [← pow_add, Nat.add_comm k j.val, pow_add]
      _ = _ := by rw [← Matrix.mulVec_mulVec, onStarter, Matrix.mulVec_smul]
  have detUnit : IsUnit columns.det := (Matrix.isUnit_iff_isUnit_det columns).mp cyclic
  calc
    _ = (transition ^ k * columns) * columns⁻¹ :=
      (Matrix.mul_nonsing_inv_cancel_right columns (transition ^ k) detUnit).symm
    _ = (scale • columns) * columns⁻¹ := congrArg (· * columns⁻¹) onColumns
    _ = scale • (1 : Matrix (Fin n) (Fin n) K) := by
      rw [Matrix.smul_mul, Matrix.mul_nonsing_inv _ detUnit]

/-- All ordered pairs of distinct chronological indices are
projectively distinct for a cyclic nonsingular transition with no
positive scalar power. -/
theorem guoWilliamsCyclicOrbit_ne_smul_of_lt
    (transition : Matrix (Fin n) (Fin n) K) (starter : Fin n → K)
    (unit : IsUnit transition)
    (cyclic : IsUnit (guoWilliamsCyclicOrbitColumns transition starter))
    (noScalar : ∀ k : ℕ, 0 < k → ∀ scale : K,
      transition ^ k ≠ scale • (1 : Matrix (Fin n) (Fin n) K))
    {i j : ℕ} (later : i < j) (scale : K) :
    transition ^ j *ᵥ starter ≠ scale • (transition ^ i *ᵥ starter) := by
  intro equal
  have injective := Matrix.mulVec_injective_iff_isUnit.mpr (unit.pow i)
  have factor : i + (j - i) = j := by omega
  have scaled : transition ^ (j - i) *ᵥ starter = scale • starter := by
    apply injective
    rw [Matrix.mulVec_mulVec, ← pow_add, factor, Matrix.mulVec_smul]
    exact equal
  exact noScalar (j - i) (by omega) scale
    (guoWilliamsCyclicOrbit_scalar_of_starter_scalar transition starter cyclic (j - i) scale scaled)

end SymPlGH.Bridge
