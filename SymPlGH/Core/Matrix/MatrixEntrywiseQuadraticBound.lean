module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic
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
public import Mathlib.Algebra.BigOperators.Module
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Monovary
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Multiset.Fintype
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
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Localization.Integer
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
# Quadratic-form error from entrywise matrix error

An entrywise bound on a real finite matrix controls its quadratic form
through the one-norm of the vector. Finite Cauchy-Schwarz then converts
this to the dimension times the squared Euclidean norm.
-/

@[expose] public section

namespace SymPlGH.Core

open Matrix
open scoped Classical BigOperators

/-- Entrywise absolute error bounds the absolute quadratic-form error
by the square of the vector's one-norm. -/
theorem matrix_quadratic_abs_le_entrywise
    {n : ℕ} (error : Matrix (Fin n) (Fin n) ℝ)
    (vector : Fin n → ℝ) (delta : ℝ)
    (hentry : ∀ row column,
      |error row column| ≤ delta) :
    |∑ row : Fin n,
      ∑ column : Fin n,
        vector row * error row column *
          vector column| ≤
      delta * (∑ index : Fin n,
        |vector index|) ^ 2 := by
  let total : ℝ :=
    ∑ index : Fin n, |vector index|
  have hcell (row column : Fin n) :
      |vector row * error row column *
          vector column| ≤
        |vector row| * delta *
          |vector column| := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (hentry row column) (abs_nonneg _))
      (abs_nonneg _)
  have hinner (row : Fin n) :
      |∑ column : Fin n,
        vector row * error row column *
          vector column| ≤
        ∑ column : Fin n,
          |vector row| * delta *
            |vector column| := by
    calc
      _ ≤ ∑ column : Fin n,
          |vector row * error row column *
            vector column| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ column : Fin n,
          |vector row| * delta *
            |vector column| :=
        Finset.sum_le_sum fun column _ =>
          hcell row column
  have hfactor (row : Fin n) :
      (∑ column : Fin n,
        |vector row| * delta *
          |vector column|) =
        (|vector row| * delta) * total := by
    rw [Finset.mul_sum]
  calc
    _ ≤ ∑ row : Fin n,
        |∑ column : Fin n,
          vector row * error row column *
            vector column| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ row : Fin n,
        ∑ column : Fin n,
          |vector row| * delta *
            |vector column| :=
      Finset.sum_le_sum fun row _ => hinner row
    _ = ∑ row : Fin n,
          (|vector row| * delta) * total := by
      congr 1
      funext row
      exact hfactor row
    _ = ((∑ row : Fin n,
          |vector row|) * delta) * total := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
    _ = delta * total ^ 2 := by
      dsimp [total]
      ring

/-- The same entrywise bound controls the quadratic form by dimension
times the vector's squared two-norm. -/
theorem matrix_quadratic_abs_le_dimension
    {n : ℕ} (error : Matrix (Fin n) (Fin n) ℝ)
    (vector : Fin n → ℝ) (delta : ℝ)
    (hdelta : 0 ≤ delta)
    (hentry : ∀ row column,
      |error row column| ≤ delta) :
    |∑ row : Fin n,
      ∑ column : Fin n,
        vector row * error row column *
          vector column| ≤
      n * delta *
        (∑ index : Fin n,
          vector index ^ 2) := by
  have hfirst :=
    matrix_quadratic_abs_le_entrywise
      error vector delta hentry
  have hcs :
      (∑ index : Fin n,
        |vector index|) ^ 2 ≤
        n * (∑ index : Fin n,
          vector index ^ 2) := by
    simpa [sq_abs] using
      (sq_sum_le_card_mul_sum_sq
        (s := Finset.univ)
        (f := fun index : Fin n =>
          |vector index|))
  calc
    _ ≤ delta *
        (∑ index : Fin n,
          |vector index|) ^ 2 := hfirst
    _ ≤ delta *
        (n * ∑ index : Fin n,
          vector index ^ 2) :=
      mul_le_mul_of_nonneg_left hcs hdelta
    _ = n * delta *
        (∑ index : Fin n,
          vector index ^ 2) := by ring

/-- Entrywise rounding subtracts at most `n·delta` from a quadratic
lower margin. The resulting inequality is valid even when that new
margin is not positive. -/
theorem matrix_quadratic_margin_of_entrywise
    {n : ℕ}
    (raw printed : Matrix (Fin n) (Fin n) ℝ)
    (delta margin : ℝ)
    (hdelta : 0 ≤ delta)
    (hmargin : ∀ vector : Fin n → ℝ,
      margin * (∑ index : Fin n,
        vector index ^ 2) ≤
          star vector ⬝ᵥ (raw *ᵥ vector))
    (hentry : ∀ row column,
      |raw row column - printed row column| ≤
        delta)
    (vector : Fin n → ℝ) :
    (margin - n * delta) *
        (∑ index : Fin n,
          vector index ^ 2) ≤
      star vector ⬝ᵥ (printed *ᵥ vector) := by
  have herr :=
    matrix_quadratic_abs_le_dimension
      (raw - printed) vector delta hdelta
      (by intro row column
          simpa using hentry row column)
  have hupper :
      star vector ⬝ᵥ
          ((raw - printed) *ᵥ vector) ≤
        n * delta *
          (∑ index : Fin n,
            vector index ^ 2) := by
    have habs :
        |star vector ⬝ᵥ
          ((raw - printed) *ᵥ vector)| ≤
        n * delta *
          (∑ index : Fin n,
            vector index ^ 2) := by
      simpa [dotProduct, mulVec,
        Finset.mul_sum, mul_assoc] using herr
    exact (abs_le.mp habs).2
  rw [sub_mulVec, dotProduct_sub] at hupper
  have hlower := hmargin vector
  nlinarith

/-- An entrywise perturbation preserves positive definiteness when the
unrounded real symmetric matrix has a quadratic lower margin exceeding
the dimension times the entry error. -/
theorem matrix_posDef_of_entrywise_margin
    {n : ℕ}
    (raw printed : Matrix (Fin n) (Fin n) ℝ)
    (delta margin : ℝ)
    (hprinted : printed.IsHermitian)
    (hdelta : 0 ≤ delta)
    (hgap : n * delta < margin)
    (hmargin : ∀ vector : Fin n → ℝ,
      margin * (∑ index : Fin n,
        vector index ^ 2) ≤
          star vector ⬝ᵥ (raw *ᵥ vector))
    (hentry : ∀ row column,
      |raw row column - printed row column| ≤
        delta) :
    printed.PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
    hprinted
  intro vector hvector
  let squares : ℝ :=
    ∑ index : Fin n, vector index ^ 2
  have hsquaresNonneg : 0 ≤ squares := by
    dsimp [squares]
    exact Finset.sum_nonneg fun index _ =>
      sq_nonneg (vector index)
  have hsquaresNe : squares ≠ 0 := by
    intro hzero
    apply hvector
    apply dotProduct_self_eq_zero.mp
    simpa [dotProduct, squares, pow_two] using hzero
  have hsquares : 0 < squares :=
    lt_of_le_of_ne hsquaresNonneg
      (Ne.symm hsquaresNe)
  have hbound :=
    matrix_quadratic_margin_of_entrywise
      raw printed delta margin hdelta
      hmargin hentry vector
  change (margin - n * delta) * squares ≤
    star vector ⬝ᵥ (printed *ᵥ vector) at hbound
  have hstrict : 0 < (margin - n * delta) * squares :=
    mul_pos (sub_pos.mpr hgap) hsquares
  exact lt_of_lt_of_le hstrict hbound

end SymPlGH.Core
