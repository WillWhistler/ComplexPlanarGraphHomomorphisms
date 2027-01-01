module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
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
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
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
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TypeStar

/-!
# Local equality tests for COPY and exchange

COPY provides an equality projection. A self-adjoint exchange that
fixes the copied vectors fixes the range of this projection on both
sides. On three wires, this absorbs the exchange in the product of
the two adjacent equality tests.
-/

@[expose] public section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Kronecker

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- The COPY coproduct sends the coordinate vector at `a` to the
coordinate vector at `(a, a)`. -/
def coordinateCopy : Matrix (C × C) C ℂ :=
  fun p a => if p = (a, a) then 1 else 0

/-- The projection to the copied diagonal. -/
def pairProjection : Matrix (C × C) (C × C) ℂ :=
  diagonal fun p => if p.1 = p.2 then 1 else 0

/-- The coordinate copy composed with its adjoint is the equality projection on pairs. -/
theorem coordinateCopy_mul_adjoint :
    coordinateCopy (C := C) * (coordinateCopy (C := C))ᴴ = pairProjection := by
  ext p q
  by_cases hq : q.1 = q.2
  · have eq : (q.1, q.1) = q := Prod.ext rfl hq
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, coordinateCopy]
    rw [Finset.sum_eq_single q.1]
    · have right : star (if q = (q.1, q.1) then (1 : ℂ) else 0) = 1 := by
        rw [ite_eq_left eq.symm, star_one]
      rw [right, mul_one, eq]
      by_cases hpq : p = q
      · subst p
        simp [pairProjection, hq]
      · simp [pairProjection, hpq]
    · intro a _ ha
      have ne : q ≠ (a, a) := fun h => ha (congrArg Prod.fst h).symm
      simp [ne]
    · simp
  · have ne (a : C) : q ≠ (a, a) := fun h => hq (by simp [h])
    by_cases hpq : p = q
    · subst p
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, coordinateCopy, ne,
        pairProjection, hq]
    · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, coordinateCopy, ne,
        pairProjection, hpq]

end SymPlGH.CopyPartition
