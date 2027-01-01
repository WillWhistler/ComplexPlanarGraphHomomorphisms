module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Action.FunLike
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.CharZero
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.ToFun
public import Mathlib.Tactic.TypeStar

/-!
# Exact rational row operations

The elementary operations preserve the solution set of a finite
rational equality system. They are the semantic contracts for a
source-paid Gaussian elimination program.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped BigOperators Classical

variable {R C : Type*} [Fintype C]

/-- Evaluation of one rational matrix row on a column vector. -/
def rationalRowDot (A : Matrix R C ℚ) (x : C → ℚ) (row : R) : ℚ :=
  ∑ column : C, A row column * x column

/-- A rational equality system, with right-hand side supplied per row. -/
def RationalSystem (A : Matrix R C ℚ) (b : R → ℚ)
    (x : C → ℚ) : Prop :=
  ∀ row, rationalRowDot A x row = b row

/-- Permute rows by a transposition. -/
noncomputable def rationalSwapRowsMatrix
    (A : Matrix R C ℚ) (first second : R) :
    Matrix R C ℚ :=
  fun row column => A (Equiv.swap first second row) column

/-- Apply the same transposition to right-hand sides. -/
noncomputable def rationalSwapRowsRHS
    (b : R → ℚ) (first second : R) : R → ℚ :=
  fun row => b (Equiv.swap first second row)

/-- Swapping two rows of a rational system does not change its solutions. -/
theorem rationalSwapRows_solution_iff
    (A : Matrix R C ℚ) (b : R → ℚ)
    (x : C → ℚ) (first second : R) :
    RationalSystem (rationalSwapRowsMatrix A first second)
        (rationalSwapRowsRHS b first second) x ↔
      RationalSystem A b x := by
  constructor
  · intro h row
    have hswapped := h (Equiv.swap first second row)
    simpa [rationalRowDot, rationalSwapRowsMatrix,
      rationalSwapRowsRHS] using hswapped
  · intro h row
    simpa [rationalRowDot, rationalSwapRowsMatrix,
      rationalSwapRowsRHS] using
        h (Equiv.swap first second row)

/-- Scale one matrix row by a rational scalar. -/
noncomputable def rationalScaleRowMatrix
    (A : Matrix R C ℚ) (target : R) (scalar : ℚ) :
    Matrix R C ℚ :=
  fun row column =>
    if row = target then scalar * A target column
    else A row column

/-- Scale the corresponding right-hand side. -/
noncomputable def rationalScaleRowRHS
    (b : R → ℚ) (target : R) (scalar : ℚ) : R → ℚ :=
  fun row => if row = target then scalar * b target else b row

/-- Scaling a row scales its dot product. -/
theorem rational_scale_row_dot
    (A : Matrix R C ℚ) (x : C → ℚ)
    (target row : R) (scalar : ℚ) :
    rationalRowDot (rationalScaleRowMatrix A target scalar) x row =
      if row = target then scalar * rationalRowDot A x target
      else rationalRowDot A x row := by
  by_cases hrow : row = target
  · subst row
    simp [rationalRowDot, rationalScaleRowMatrix,
      Finset.mul_sum, mul_assoc]
  · simp [rationalRowDot, rationalScaleRowMatrix, hrow]

/-- A nonzero scale changes no rational solutions. -/
theorem rationalScaleRow_solution_iff
    (A : Matrix R C ℚ) (b : R → ℚ)
    (x : C → ℚ) (target : R) (scalar : ℚ)
    (hscalar : scalar ≠ 0) :
    RationalSystem (rationalScaleRowMatrix A target scalar)
        (rationalScaleRowRHS b target scalar) x ↔
      RationalSystem A b x := by
  constructor
  · intro h row
    by_cases hrow : row = target
    · subst row
      have hscaled := h target
      simp only [rational_scale_row_dot, rationalScaleRowRHS]
        at hscaled
      exact mul_left_cancel₀ hscalar hscaled
    · simpa [rational_scale_row_dot, rationalScaleRowRHS, hrow]
        using h row
  · intro h row
    by_cases hrow : row = target
    · subst row
      simpa [rational_scale_row_dot, rationalScaleRowRHS]
        using congrArg (scalar * ·) (h target)
    · simpa [rational_scale_row_dot, rationalScaleRowRHS, hrow]
        using h row

/-- Add a scalar multiple of one source row to a distinct target row. -/
noncomputable def rationalAddRowMatrix
    (A : Matrix R C ℚ) (target source : R) (scalar : ℚ) :
    Matrix R C ℚ :=
  fun row column =>
    if row = target then
      A target column + scalar * A source column
    else A row column

/-- Apply the same row addition to the right-hand side. -/
noncomputable def rationalAddRowRHS
    (b : R → ℚ) (target source : R) (scalar : ℚ) : R → ℚ :=
  fun row =>
    if row = target then b target + scalar * b source
    else b row

/-- Adding a multiple of a row adds the multiple of its dot product. -/
theorem rational_add_row_dot
    (A : Matrix R C ℚ) (x : C → ℚ)
    (target source row : R) (scalar : ℚ) :
    rationalRowDot
        (rationalAddRowMatrix A target source scalar) x row =
      if row = target then
        rationalRowDot A x target +
          scalar * rationalRowDot A x source
      else rationalRowDot A x row := by
  by_cases hrow : row = target
  · subst row
    simp [rationalRowDot, rationalAddRowMatrix,
      Finset.sum_add_distrib, Finset.mul_sum,
      add_mul, mul_assoc]
  · simp [rationalRowDot, rationalAddRowMatrix, hrow]

/-- Adding a multiple of another row preserves all solutions. The
distinct-row condition ensures the source equation remains present. -/
theorem rationalAddRow_solution_iff
    (A : Matrix R C ℚ) (b : R → ℚ)
    (x : C → ℚ) (target source : R) (scalar : ℚ)
    (hdistinct : source ≠ target) :
    RationalSystem (rationalAddRowMatrix A target source scalar)
        (rationalAddRowRHS b target source scalar) x ↔
      RationalSystem A b x := by
  constructor
  · intro h row
    by_cases hrow : row = target
    · subst row
      have hsource : rationalRowDot A x source = b source := by
        simpa [rational_add_row_dot, rationalAddRowRHS,
          hdistinct] using h source
      have htarget := h target
      simp only [rational_add_row_dot, rationalAddRowRHS] at htarget
      rw [hsource] at htarget
      exact add_right_cancel htarget
    · simpa [rational_add_row_dot, rationalAddRowRHS,
        hrow] using h row
  · intro h row
    by_cases hrow : row = target
    · subst row
      simp [rational_add_row_dot, rationalAddRowRHS,
        h target, h source]
    · simpa [rational_add_row_dot, rationalAddRowRHS,
        hrow] using h row

end SymPlGH.Core
