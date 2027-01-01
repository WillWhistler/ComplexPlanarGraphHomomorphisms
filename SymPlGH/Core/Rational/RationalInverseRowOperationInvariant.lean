module

public import SymPlGH.Core.Finite.FiniteRationalRowOperations
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Polynomial.Monomial
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.LinearPMap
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
# Two-block invariant for rational inverse computation

In a row-operation computation on `[M | I]`, write the current left
and right blocks as `L` and `R`. The equation `L = R * M` holds at the
start, survives each elementary row operation applied to both blocks,
and identifies `R` as the inverse once `L = I` and `M` is nonsingular.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical BigOperators

variable {n : ℕ}

/-- Algebraic invariant of an inverse tableau. -/
def RationalInverseRowRelation
    (M L R : Matrix (Fin n) (Fin n) ℚ) : Prop :=
  L = R * M

/-- Any simultaneous reindexing of the tableau rows preserves the
inverse relation; the reverse Gaussian pass uses `Fin.rev`. -/
theorem rationalInverseRowRelation_reindex
    (M L R : Matrix (Fin n) (Fin n) ℚ)
    (reindex : Fin n → Fin n)
    (h : RationalInverseRowRelation M L R) :
    RationalInverseRowRelation M
      (L.submatrix reindex id) (R.submatrix reindex id) := by
  unfold RationalInverseRowRelation at h ⊢
  rw [h]
  ext row column
  simp [Matrix.mul_apply, Matrix.submatrix_apply]

/-- Reaching the identity on the left identifies the right block
with the nonsingular inverse. -/
theorem rationalInverseRowRelation_finish
    (M R : Matrix (Fin n) (Fin n) ℚ)
    (hdet : M.det ≠ 0)
    (h : RationalInverseRowRelation M 1 R) :
    R = M⁻¹ := by
  have hRM : R * M = 1 := by
    simpa only [RationalInverseRowRelation] using h.symm
  calc
    R = R * 1 := by rw [Matrix.mul_one]
    _ = R * (M * M⁻¹) := by
      rw [Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet)]
    _ = (R * M) * M⁻¹ := by rw [Matrix.mul_assoc]
    _ = M⁻¹ := by rw [hRM, Matrix.one_mul]

end SymPlGH.Core
