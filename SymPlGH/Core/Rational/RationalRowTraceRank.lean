module

public import SymPlGH.Core.Finite.FiniteRationalRowTrace
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Batteries.Data.List.Count
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Set.Finite.Lemmas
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
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam

/-!
# Rank preservation under certified rational row moves

The finite row-move trace used by the rational Gaussian machine
preserves coefficient-matrix rank as well as affine solution sets.
-/

@[expose] public section

namespace SymPlGH.Core

open Matrix
open Module
open scoped Classical

variable {R C : Type*} [Fintype C]

/-- Two rational matrices with the same homogeneous solutions have
the same rank. -/
theorem rationalMatrix_rank_eq_of_homogeneous_iff
    (A B : Matrix R C ℚ)
    (h : ∀ x : C → ℚ,
      RationalSystem A 0 x ↔ RationalSystem B 0 x) :
    A.rank = B.rank := by
  have hzero (M : Matrix R C ℚ) (x : C → ℚ) :
      RationalSystem M 0 x ↔ M *ᵥ x = 0 := by
    simp [RationalSystem, rationalRowDot,
      Matrix.mulVec, dotProduct, funext_iff]
  have hker : LinearMap.ker A.mulVecLin =
      LinearMap.ker B.mulVecLin := by
    ext x
    simpa only [LinearMap.mem_ker, Matrix.mulVecLin_apply,
      ← hzero] using h x
  have hA := A.mulVecLin.finrank_range_add_finrank_ker
  have hB := B.mulVecLin.finrank_range_add_finrank_ker
  rw [hker] at hA
  rw [Matrix.finrank_range_mulVecLin] at hA hB
  omega

/-- A row swap preserves rational coefficient rank. -/
theorem rationalSwapRows_rank
    (A : Matrix R C ℚ) (first second : R) :
    (rationalSwapRowsMatrix A first second).rank = A.rank := by
  apply rationalMatrix_rank_eq_of_homogeneous_iff
  intro x
  have hzero :
      rationalSwapRowsRHS (0 : R → ℚ) first second = 0 := by
    funext row
    rfl
  simpa only [hzero] using
    (rationalSwapRows_solution_iff A 0 x first second)

/-- Scaling one row by a nonzero rational preserves rank. -/
theorem rationalScaleRow_rank
    (A : Matrix R C ℚ) (target : R) (scalar : ℚ)
    (hscalar : scalar ≠ 0) :
    (rationalScaleRowMatrix A target scalar).rank = A.rank := by
  apply rationalMatrix_rank_eq_of_homogeneous_iff
  intro x
  have hzero :
      rationalScaleRowRHS (0 : R → ℚ) target scalar = 0 := by
    funext row
    simp [rationalScaleRowRHS]
  simpa only [hzero] using
    (rationalScaleRow_solution_iff A 0 x target scalar hscalar)

/-- Adding a multiple of a distinct source row preserves rank. -/
theorem rationalAddRow_rank
    (A : Matrix R C ℚ) (target source : R) (scalar : ℚ)
    (hdistinct : source ≠ target) :
    (rationalAddRowMatrix A target source scalar).rank = A.rank := by
  apply rationalMatrix_rank_eq_of_homogeneous_iff
  intro x
  have hzero :
      rationalAddRowRHS (0 : R → ℚ) target source scalar = 0 := by
    funext row
    simp [rationalAddRowRHS]
  simpa only [hzero] using
    (rationalAddRow_solution_iff A 0 x target source scalar
      hdistinct)

end SymPlGH.Core
