module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Tactic.Ring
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
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Polynomial.Monomial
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
public import Mathlib.LinearAlgebra.LinearPMap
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
# Bordered-minor identity for successive Gaussian pivots

For a nonzero prefix minor, adjoining either of two rows and either
of two columns gives four bordered minors. Their cross product is the
prefix determinant times the determinant adjoining both rows and
columns. This is the determinant identity needed to transport the
minor-ratio invariant across one physical Gaussian pivot.

The blocks use `ι ⊕ Fin 1` and `ι ⊕ Fin 2`. Reindexing selected rows
and columns from a concrete augmented matrix is a separate step.
-/

@[expose] public section

namespace SymPlGH.Core

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The selected one-row, one-column border of a common prefix block.
Its row and column choices can differ. -/
def rationalBorderedMinor (A : Matrix ι ι ℚ)
    (B : Matrix ι (Fin 2) ℚ)
    (C : Matrix (Fin 2) ι ℚ)
    (D : Matrix (Fin 2) (Fin 2) ℚ)
    (row column : Fin 2) :
    Matrix (ι ⊕ Fin 1) (ι ⊕ Fin 1) ℚ :=
  Matrix.fromBlocks A
    (fun r (_ : Fin 1) => B r column)
    (fun (_ : Fin 1) c => C row c)
    (fun _ _ => D row column)

/-- A single bordered determinant is the prefix determinant times
its Schur-complement entry. -/
theorem rationalBorderedMinor_det
    (A : Matrix ι ι ℚ)
    (B : Matrix ι (Fin 2) ℚ)
    (C : Matrix (Fin 2) ι ℚ)
    (D : Matrix (Fin 2) (Fin 2) ℚ)
    [Invertible A] (row column : Fin 2) :
    (rationalBorderedMinor A B C D row column).det =
      A.det * (D - C * ⅟A * B) row column := by
  change (Matrix.fromBlocks A
    (fun r (_ : Fin 1) => B r column)
    (fun (_ : Fin 1) c => C row c)
    (fun _ _ => D row column)).det = _
  rw [Matrix.det_fromBlocks₁₁ A
    (fun r (_ : Fin 1) => B r column)
    (fun (_ : Fin 1) c => C row c)
    (fun _ _ => D row column)]
  rw [Matrix.det_fin_one]
  congr 1

/-- The exact bordered-minor cross identity. It is also valid when
the full two-row extension is singular; only the prefix minor must
be nonzero. -/
theorem rationalBorderedMinor_cross
    (A : Matrix ι ι ℚ)
    (B : Matrix ι (Fin 2) ℚ)
    (C : Matrix (Fin 2) ι ℚ)
    (D : Matrix (Fin 2) (Fin 2) ℚ)
    (hA : A.det ≠ 0) :
    (rationalBorderedMinor A B C D 0 0).det *
        (rationalBorderedMinor A B C D 1 1).det -
      (rationalBorderedMinor A B C D 1 0).det *
        (rationalBorderedMinor A B C D 0 1).det =
      A.det * (Matrix.fromBlocks A B C D).det := by
  letI : Invertible A :=
    Matrix.invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr hA)
  rw [rationalBorderedMinor_det A B C D 0 0,
    rationalBorderedMinor_det A B C D 1 1,
    rationalBorderedMinor_det A B C D 1 0,
    rationalBorderedMinor_det A B C D 0 1,
    Matrix.det_fromBlocks₁₁,
    Matrix.det_fin_two]
  ring

end SymPlGH.Core
