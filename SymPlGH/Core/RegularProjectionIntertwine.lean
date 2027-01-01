module

public import SymPlGH.Core.RegularExtraWireProjection
public import Mathlib.Data.Matrix.Basic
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
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.CharZero
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.ToFun

/-!
# Intertwining a distinct-tuple projection

An operator intertwining the two families of pair tests also
intertwines the products of their complements. The source and
target spaces may have different index types.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical

variable {I A B V W K : Type*} [Fintype I] [CommRing A] [CommRing B]
  [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Ring K]

/-- Intertwining equality tests intertwines the projectors for
injective tuples. -/
theorem distinctTupleProjection_intertwine (E : I → I → A) (F : I → I → B)
    (first : A →+* Matrix V V K) (second : B →+* Matrix W W K)
    (D : Matrix V W K) (agree : ∀ i j, first (E i j) * D = D * second (F i j)) :
    first (distinctTupleProjection E) * D = D * second (distinctTupleProjection F) := by
  have factor (i j : I) : first (1 - E i j) * D = D * second (1 - F i j) := by
    rw [map_sub, map_sub, map_one, map_one, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, agree]
  unfold distinctTupleProjection
  generalize Finset.univ.filter (fun ij : I × I => ij.1 ≠ ij.2) = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert ij s hnotMem ih =>
    rw [Finset.prod_insert hnotMem, Finset.prod_insert hnotMem, map_mul, map_mul,
      Matrix.mul_assoc, ih, ← Matrix.mul_assoc _ D, factor, Matrix.mul_assoc]

end SymPlGH.CopyPartition
