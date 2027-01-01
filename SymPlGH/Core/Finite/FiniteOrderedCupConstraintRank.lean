module

public import SymPlGH.Core.Finite.FiniteOrderedCupPairing
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Ring.GeomSum

/-!
# Rank bound for cup equations on a cycle space

Cup evaluation against fixed one-cocycles is a rational linear
functional of the two-chain. Restricted to any chosen two-cycle
subspace, the span of all such functionals has dimension at most the
dimension of that subspace. This is the linear-algebra bound used to
compress the cup-constrained basic LP.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped BigOperators Classical

variable {E T : Type*} [Fintype E] [Fintype T]

namespace FiniteOrderedTriangleEdges

variable (K : FiniteOrderedTriangleEdges E T)

/-- Signed incidence coefficient of an oriented edge in a triangle.
The alternating boundary is `12 - 02 + 01`. -/
noncomputable def twoBoundaryCoefficient (e : E) (t : T) : ℚ :=
  (if K.edge12 t = e then 1 else 0) -
    (if K.edge02 t = e then 1 else 0) +
    (if K.edge01 t = e then 1 else 0)

/-- The rational boundary of a two-chain. -/
noncomputable def twoBoundary : (T → ℚ) →ₗ[ℚ] (E → ℚ) where
  toFun n e := ∑ t : T, K.twoBoundaryCoefficient e t * n t
  map_add' := by
    intro n m
    funext e
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro a n
    funext e
    simp [Finset.mul_sum, mul_left_comm]

/-- Rational two-cycles of the ordered triangle data. -/
noncomputable def twoCycleSpace : Submodule ℚ (T → ℚ) :=
  K.twoBoundary.ker

end FiniteOrderedTriangleEdges

end SymPlGH.Core
