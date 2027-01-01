module

public import Mathlib.LinearAlgebra.Basis.Bilinear
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Data.Fintype.Pi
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
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TypeStar

/-!
# Cup constraints on a finite ordered triangle complex

Each triangle records its three oriented edges in vertex order. A
one-cocycle has zero alternating edge sum on every triangle. Pairing
the Alexander–Whitney cup of two such cochains with a rational
two-chain is bilinear, so a finite basis of one-cocycles supplies all
cup equations used by a cup-constrained basic LP.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped BigOperators
open Module

variable {E T : Type*} [Fintype E] [Fintype T]
variable {ι : Type*} [Fintype ι]

/-- The edge data of triangles whose vertices are ordered `0<1<2`.
The three edges are `01`, `12`, and `02`, each oriented upwards. -/
structure FiniteOrderedTriangleEdges (E T : Type*) where
  edge01 : T → E
  edge12 : T → E
  edge02 : T → E

namespace FiniteOrderedTriangleEdges

variable (K : FiniteOrderedTriangleEdges E T)

/-- The alternating coboundary on rational one-cochains. -/
def oneCoboundary : (E → ℚ) →ₗ[ℚ] (T → ℚ) where
  toFun c t := c (K.edge12 t) - c (K.edge02 t) + c (K.edge01 t)
  map_add' := by
    intro c d
    funext t
    dsimp
    ring
  map_smul' := by
    intro a c
    funext t
    dsimp
    ring

/-- Rational one-cocycles of the ordered triangle data. -/
def oneCocycles : Submodule ℚ (E → ℚ) := K.oneCoboundary.ker

/-- Evaluation of the ordered cup `c ∪ d` on a rational two-chain. -/
def cupPairing (n : T → ℚ) (c d : E → ℚ) : ℚ :=
  ∑ t : T, n t * c (K.edge01 t) * d (K.edge12 t)

end FiniteOrderedTriangleEdges

end SymPlGH.Core
