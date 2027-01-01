module

public import SymPlGH.Bridge.Rational.RationalMatrixRankOneFinite
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Batteries.Data.List.Count
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.Interval
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam

/-!
# Positive printed quadratic forms

The finite rank-one readout connects the rational quadratic value printed
from physical matrix rows to a positive-definite real shape matrix.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured
open Matrix
open scoped Classical BigOperators

/-- A nonzero rational column remains nonzero after coordinatewise
casting to real numbers. -/
theorem rationalColumn_real_ne_zero
    {n : ℕ} (column : Fin n → ℚ)
    (hnonzero : ∃ index, column index ≠ 0) :
    (fun index : Fin n => (column index : ℝ)) ≠ 0 := by
  intro hzero
  obtain ⟨index, hentry⟩ := hnonzero
  have hcast : (column index : ℝ) = 0 := by
    simpa using congrFun hzero index
  exact hentry (by exact_mod_cast hcast)

/-- The costed rational quadratic-form program prints a positive value
whenever the real interpretation of its matrix is positive definite and
the rational cut column is nonzero. -/
theorem rationalQuadraticFormProgram_pos
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (column : Fin n → ℚ)
    (hshape :
      Matrix.PosDef
        (fun i j : Fin n => (A i j : ℝ)))
    (hnonzero : ∃ index, column index ≠ 0) :
    0 < rationalQuadraticFormProgram.run
      (List.ofFn fun row : Fin n => List.ofFn (A row),
        List.ofFn column) := by
  let realColumn : Fin n → ℝ :=
    fun index => (column index : ℝ)
  let real_shape : Matrix (Fin n) (Fin n) ℝ :=
    fun i j => (A i j : ℝ)
  have hpositive :
      0 < star realColumn ⬝ᵥ
        (real_shape *ᵥ realColumn) :=
    hshape.dotProduct_mulVec_pos
      (rationalColumn_real_ne_zero column hnonzero)
  have hcast :
      ((∑ index : Fin n,
        column index * (A.mulVec column) index : ℚ) : ℝ) =
        star realColumn ⬝ᵥ
          (real_shape *ᵥ realColumn) := by
    simp [dotProduct, Matrix.mulVec,
      realColumn, real_shape, Rat.cast_sum, Rat.cast_mul]
  rw [rationalQuadraticFormProgram_finite]
  have hreal :
      (0 : ℝ) <
        ((∑ index : Fin n,
          column index * (A.mulVec column) index : ℚ) : ℝ) := by
    rw [hcast]
    exact hpositive
  exact_mod_cast hreal

end SymPlGH.Bridge
