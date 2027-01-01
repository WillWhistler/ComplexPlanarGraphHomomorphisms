module

public import Mathlib.Data.Matrix.Basic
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
public import Mathlib.Algebra.Module.Basic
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
public import Mathlib.Tactic.ToFun
public import Mathlib.Tactic.TypeStar

/-!
# The normalized partition projector

For a finite state set partitioned into blocks, the normalized block
matrix has entry `1 / |B|` inside each block and zero across blocks.
The two centeredness equations below are the exact algebraic facts
used by partition-loop tile extraction. They make no assertion that
the matrix is an actual signature or gadget.
-/

@[expose] public section

namespace SymPlGH.Core

open Matrix
open scoped BigOperators

variable {K D B : Type*} [Field K] [Fintype D]
    [DecidableEq B]

/-- Number of states in the block containing `a`. -/
def partitionBlockSize (blockOf : D → B) (a : D) : ℕ :=
  (Finset.univ.filter fun x => blockOf x = blockOf a).card

/-- Normalized equality on the blocks of `blockOf`. -/
noncomputable def normalizedPartitionProjector
    (blockOf : D → B) : Matrix D D K :=
  fun a b => if blockOf a = blockOf b then
    (partitionBlockSize blockOf a : K)⁻¹ else 0

/-- The row-centering condition for a matrix on every partition block. -/
def IsBlockRowCentered (blockOf : D → B)
    (E : Matrix D D K) : Prop :=
  ∀ a b, (∑ x ∈ Finset.univ.filter
    (fun x => blockOf x = blockOf b), E a x) = 0

end SymPlGH.Core
