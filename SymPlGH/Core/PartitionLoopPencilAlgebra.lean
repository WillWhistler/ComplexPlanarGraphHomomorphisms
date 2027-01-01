module

public import SymPlGH.Core.PartitionLoopTileTwoE
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Batteries.Data.List.Count
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.RingTheory.Finiteness.Bilinear
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam

/-!
# Algebra of a partition-projector pencil

The partition-loop tile uses `N(w) = P + w E`, where `P` is normalized
block equality and `E` is a symmetric, block-supported, centered
idempotent. This file records the exact multiplication law of that
pencil. It makes no claim that `N(w)` is an actual gadget or an
effectively adjoinable signature.
-/

@[expose] public section

namespace SymPlGH.Core

open Matrix

variable {K D B : Type*} [Field K] [CharZero K]
    [Fintype D] [DecidableEq B]

/-- The algebraic data of a partition-loop pencil on a finite domain. -/
structure PartitionLoopPencil (K D B : Type*)
    [Field K] [Fintype D] [DecidableEq B] where
  blockOf : D → B
  active : Matrix D D K
  blockSupport : IsPartitionBlockDiagonal blockOf active
  symmetric : ∀ a b, active a b = active b a
  rowCentered : IsBlockRowCentered blockOf active
  activeIdempotent : active * active = active

namespace PartitionLoopPencil

variable (data : PartitionLoopPencil K D B)

/-- The normalized block matrix of this pencil. -/
noncomputable def projector : Matrix D D K :=
  normalizedPartitionProjector data.blockOf

/-- One algebraic member `P + w E` of the pencil. -/
noncomputable def member (w : K) : Matrix D D K :=
  data.projector + w • data.active

end PartitionLoopPencil

end SymPlGH.Core
