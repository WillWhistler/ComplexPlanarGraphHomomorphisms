module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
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
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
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
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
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
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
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
# A finite biorthogonal family has at most the ambient dimension

This rank bound applies to phase-Gram row representatives without
choosing a complex embedding or dividing by a row norm. The two
families may differ: only the diagonal pairings must be nonzero and
the off-diagonal pairings zero.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped BigOperators Classical

/-- A biorthogonal family of vectors in `K^D` has at most `|D|` members. -/
theorem finiteBiorthogonalFamily_card_le
    {K I D : Type*} [Field K]
    [Fintype I] [DecidableEq I] [Fintype D]
    (left right : I → D → K)
    (hdiagonal : ∀ i, ∑ z : D, left i z * right i z ≠ 0)
    (hoff : ∀ i j, i ≠ j →
      ∑ z : D, left i z * right j z = 0) :
    Fintype.card I ≤ Fintype.card D := by
  let rows : Matrix I D K := fun i z => left i z
  let columns : Matrix D I K := fun z j => right j z
  let diagonal : I → K := fun i =>
    ∑ z : D, left i z * right i z
  have hproduct : rows * columns = Matrix.diagonal diagonal := by
    ext i j
    change (∑ z : D, left i z * right j z) =
      Matrix.diagonal diagonal i j
    by_cases hij : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq]
    · rw [Matrix.diagonal_apply_ne diagonal hij]
      exact hoff i j hij
  have hunit : IsUnit (rows * columns) := by
    rw [hproduct]
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    rw [Matrix.det_diagonal]
    apply isUnit_iff_ne_zero.mpr
    exact Finset.prod_ne_zero_iff.mpr
      (by intro i _; exact hdiagonal i)
  have hfull : (rows * columns).rank = Fintype.card I :=
    Matrix.rank_of_isUnit (rows * columns) hunit
  calc
    Fintype.card I = (rows * columns).rank := hfull.symm
    _ ≤ rows.rank := Matrix.rank_mul_le_left rows columns
    _ ≤ Fintype.card D := Matrix.rank_le_card_width rows

end SymPlGH.Core
