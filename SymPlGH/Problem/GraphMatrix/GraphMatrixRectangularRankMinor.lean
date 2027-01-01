module

public import Mathlib.LinearAlgebra.Matrix.Rank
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
# Rank two and rectangular minors

Over a field, rank at least two exposes a nonzero two-by-two minor.
The index types may have different sizes.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

/-- A rectangular field matrix of rank at least two has a nonzero
two-by-two minor, with the four entries left in their original order. -/
theorem exists_nonzero_rectangular_minor_of_rank_two
    {row column K : Type*} [Fintype row] [Fintype column]
    [Field K] (M : Matrix row column K) (hrank : 2 ≤ M.rank) :
    ∃ i k : row, ∃ j ell : column,
      M i j * M k ell ≠ M i ell * M k j := by
  classical
  by_contra hnone
  have hall : ∀ i k : row, ∀ j ell : column,
      M i j * M k ell = M i ell * M k j := by
    intro i k j ell
    by_contra h
    exact hnone ⟨i, k, j, ell, h⟩
  have hpivot : ∃ i : row, ∃ j : column, M i j ≠ 0 := by
    by_contra hzero
    have hM : M = 0 := by
      ext i j
      by_contra h
      exact hzero ⟨i, j, h⟩
    rw [hM, Matrix.rank_zero] at hrank
    omega
  obtain ⟨i₀, j₀, hpivot⟩ := hpivot
  have hfactor : M =
      Matrix.vecMulVec (fun i => M i j₀ / M i₀ j₀)
        (fun j => M i₀ j) := by
    ext i j
    simp only [Matrix.vecMulVec_apply]
    rw [div_mul_eq_mul_div]
    exact (eq_div_iff hpivot).mpr (hall i i₀ j j₀)
  have hle : M.rank ≤ 1 := by
    rw [hfactor]
    exact Matrix.rank_vecMulVec_le _ _
  omega

/-- A nonzero two-by-two minor forces rank at least two, even when
the selected row and column indices are presented without distinctness
proofs. The minor inequality itself supplies those facts. -/
theorem rank_two_of_nonzero_rectangular_minor
    {row column K : Type*} [Fintype row] [Fintype column]
    [Field K] (M : Matrix row column K)
    (i k : row) (j ell : column)
    (hminor : M i j * M k ell ≠ M i ell * M k j) :
    2 ≤ M.rank := by
  classical
  let r : Fin 2 → row := fun t => if t = 0 then i else k
  let c : Fin 2 → column := fun t => if t = 0 then j else ell
  have hdet : (M.submatrix r c).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simpa [r, c] using sub_ne_zero.mpr hminor
  have hunit : IsUnit (M.submatrix r c) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr hdet)
  have hsubrank : (M.submatrix r c).rank = 2 := by
    simpa using Matrix.rank_of_isUnit (M.submatrix r c) hunit
  have hle := Matrix.rank_submatrix_le M r c
  omega

end SymPlGH.Problem.GraphMatrix
