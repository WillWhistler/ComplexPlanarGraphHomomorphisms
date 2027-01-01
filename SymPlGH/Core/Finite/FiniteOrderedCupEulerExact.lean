module

public import SymPlGH.Core.Finite.FiniteOrderedCupCoboundary
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Batteries.Data.List.Count
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

/-!
# Euler criterion for exact rational one-cocycles

For a finite ordered triangle complex, the one-coboundary matrix is
the transpose of the two-boundary matrix. Rank-nullity then gives a
first-cohomology exactness criterion from the Euler count and the
dimensions of the zero-cochain kernel and two-cycle space.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped BigOperators Classical

variable {V E T : Type*} [Fintype V] [Fintype E] [Fintype T]

namespace FiniteOrderedTriangleVertices

variable (K : FiniteOrderedTriangleVertices V E T)

/-- A single upward edge step in the one-skeleton. -/
def edgeStep (first second : V) : Prop :=
  ∃ edge : E, K.source edge = first ∧ K.target edge = second

/-- Connectivity of the actual one-skeleton, including every vertex
and every formal edge of the finite complex. -/
def EdgeConnected : Prop :=
  ∀ first second : V, Relation.EqvGen K.edgeStep first second

/-- The upward-edge coboundary as a rational linear map. -/
noncomputable def zeroCoboundaryLinear :
    (V → ℚ) →ₗ[ℚ] (E → ℚ) where
  toFun := K.zeroCoboundary
  map_add' := by
    intro g h
    funext e
    simp [zeroCoboundary]
    ring
  map_smul' := by
    intro a g
    funext e
    simp [zeroCoboundary]
    ring

omit [Fintype V] [Fintype E] [Fintype T] in
/-- The linear zero coboundary agrees with the zero coboundary. -/
@[simp] theorem zeroCoboundaryLinear_apply (g : V → ℚ) :
    K.zeroCoboundaryLinear g = K.zeroCoboundary g := rfl

end FiniteOrderedTriangleVertices

namespace FiniteOrderedTriangleEdges

variable (K : FiniteOrderedTriangleEdges E T)

/-- Signed triangle incidence matrix, with triangles as rows and
oriented edges as columns. -/
noncomputable def coboundaryMatrix : Matrix T E ℚ :=
  fun t e => K.twoBoundaryCoefficient e t

end FiniteOrderedTriangleEdges

namespace FiniteOrderedTriangleVertices

end FiniteOrderedTriangleVertices

end SymPlGH.Core
