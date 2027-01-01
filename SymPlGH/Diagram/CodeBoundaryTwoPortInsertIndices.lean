module

public import SymPlGH.Diagram.CodeBoundaryRelabel
public import SymPlGH.Diagram.CodeGlue
public import SymPlGH.Diagram.CodeDisjoint
public import Mathlib.GroupTheory.Perm.Fin
public import SymPlGH.Diagram.CodeBoundaryAfterPairValue
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Tactic.DSimpPercent
/-!
# Original boundary positions in a first-leg box join

The cross-factor pair removes original positions zero and `n + 1`.
The old host legs `1,…,n` compress to `0,…,n-1`, and the box's
second leg compresses to `n`. These are the positions rotated in the
ordered insertion.
-/

@[expose] public section

namespace SymPlGH.Diagram.ShapeCode

open SymPlGH.Encoding.IndexRemoval

/-- The position of a host boundary port in the boundary of the disjoint union of host and box. -/
def firstBoundaryTwoPortHostIndex
    (host box : ShapeCode) (n : ℕ)
    (hcount : host.boundaryCount = n + 1)
    (port : Fin (n + 1)) :
    Fin (host.disjointUnion box).boundaryCount :=
  Fin.castAdd box.boundaryCount (Fin.cast hcount.symm port)

/-- The position of a box boundary port in the boundary of the disjoint union of host and box. -/
def firstBoundaryTwoPortBoxIndex
    (host box : ShapeCode)
    (htwo : box.boundaryCount = 2)
    (port : Fin 2) :
    Fin (host.disjointUnion box).boundaryCount :=
  Fin.natAdd host.boundaryCount (Fin.cast htwo.symm port)

/-- Host boundary ports keep their indices. -/
@[simp] theorem firstBoundaryTwoPortHostIndex_val
    (host box : ShapeCode) (n : ℕ)
    (hcount : host.boundaryCount = n + 1)
    (port : Fin (n + 1)) :
    (firstBoundaryTwoPortHostIndex host box n hcount port).val = port.val :=
  rfl

/-- Box boundary ports come after the host boundary. -/
@[simp] theorem firstBoundaryTwoPortBoxIndex_val
    (host box : ShapeCode)
    (htwo : box.boundaryCount = 2)
    (port : Fin 2) :
    (firstBoundaryTwoPortBoxIndex host box htwo port).val =
      host.boundaryCount + port.val :=
  rfl

end SymPlGH.Diagram.ShapeCode
