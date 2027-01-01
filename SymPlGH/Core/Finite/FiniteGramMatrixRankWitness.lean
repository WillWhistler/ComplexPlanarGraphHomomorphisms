module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Fintype.Basic
public import Mathlib
public import SymPlGH.Core.Finite.FiniteGroupQuadraticDerivative
public import SymPlGH.Core.ComplexGramEquality
public import Mathlib.Analysis.Complex.Circle
public import SymPlGH.Core.Finite.FiniteGroupCentralizerFrame
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra

/-!
# Explicit finite Gram rank witnesses

The amplitude and phase tests produce finite nonnegative
matrices. This module turns failure of their respective rank-one
criteria into a nonzero `2 × 2` minor and a genuine matrix-rank bound.
The entries are numerical tensors: no actual palette gadget, graph
reduction, or external hardness theorem is inferred here.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped BigOperators Classical

/-- A nonzero `2 × 2` minor forces matrix rank at least two over any
field. This permits numerical witness theorems to use `Matrix.rank`
without choosing a global basis of the matrix image. -/
theorem matrix_rank_two_le_of_minor_ne_zero
    {K : Type*} [Field K]
    {Row Column : Type*} [Fintype Row] [Fintype Column]
    (matrix : Matrix Row Column K)
    (r₀ r₁ : Row) (c₀ c₁ : Column)
    (hminor : matrix r₀ c₀ * matrix r₁ c₁ -
      matrix r₀ c₁ * matrix r₁ c₀ ≠ 0) :
    2 ≤ matrix.rank := by
  classical
  let small : Matrix (Fin 2) (Fin 2) K :=
    matrix.submatrix ![r₀, r₁] ![c₀, c₁]
  have hdet : small.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    change matrix r₀ c₀ * matrix r₁ c₁ -
      matrix r₀ c₁ * matrix r₁ c₀ ≠ 0
    exact hminor
  have hunit : IsUnit small :=
    (Matrix.isUnit_iff_isUnit_det small).mpr
      (isUnit_iff_ne_zero.mpr hdet)
  have hrank : small.rank = 2 := by
    simpa using Matrix.rank_of_isUnit small hunit
  exact hrank ▸ Matrix.rank_submatrix_le
    matrix ![r₀, r₁] ![c₀, c₁]

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

variable {A : Type*} [AddCommGroup A] [Fintype A]

end SymPlGH.Core
