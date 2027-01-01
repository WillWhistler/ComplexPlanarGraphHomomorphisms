module

public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic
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
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.ToFun
public import Mathlib.Tactic.TypeStar

/-!
# Series-square defect of a rotated pair of bits

In cycle order the two directional weights are u and v and the
opposite weight is their product. The square is circulant. Its
symmetric Hadamard square violates the product equation across
the two bits at u = 2 and v = 1.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open scoped Matrix BigOperators

def FourCycleIsingSeriesDefect.turn (i j : Fin 4) : ℕ := (j.val + 4 - i.val) % 4
open FourCycleIsingSeriesDefect

/-- Cycle order travels through the bit patterns 00, 10, 11, 01. -/
def rotatingPairKernel (u v : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j =>
    if turn i j = 0 then 1 else if turn i j = 1 then u else if turn i j = 2 then u * v else v

/-- The complete square in the original cyclic numbering. -/
theorem rotatingPairKernel_square (u v : ℝ) (i j : Fin 4) :
    (rotatingPairKernel u v * rotatingPairKernel u v) i j =
      if turn i j = 0 then (1 + u * v) ^ 2 else if turn i j = 1 then 2 * u * (1 + v ^ 2)
        else if turn i j = 2 then (u + v) ^ 2 else 2 * v * (1 + u ^ 2) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [rotatingPairKernel, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_four, turn] <;> ring

/-- At a positive pair sample the symmetrized square cannot be
a product of a table on the first bit and a table on the second. -/
theorem rotatingPairKernel_symmetrizedSquare_violates_product :
    let B := rotatingPairKernel 2 1 * rotatingPairKernel 2 1
    let S := B ⊙ Bᵀ
    S 0 0 * S 0 2 ≠ S 0 1 * S 0 3 := by
  simp only [Matrix.hadamard_apply, Matrix.transpose_apply, rotatingPairKernel_square]
  norm_num [turn]

end SymPlGH
