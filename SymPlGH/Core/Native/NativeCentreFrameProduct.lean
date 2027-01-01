module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Pi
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
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.ToFun
public import Mathlib.Tactic.TypeStar

/-!
# Merge the outputs of native central readings

The index of a retained output includes its chosen character.
An output appearing in both operands is merged in its split
centre. Other outputs keep their own centre coordinates.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.NativeOwner

open Matrix
open scoped Classical

variable {K Key : Type*} [CommSemiring K] (dimension : Key → ℕ)

/-- Coordinates on the tensor of the split centres for the retained
output pairs. A central tensor may have arbitrary coefficients in
these coordinates. -/
abbrev CentrePins (keys : Finset Key) := (i : keys) → Fin (dimension i)

/-- Read the coordinates of a subcollection in the merged tuple. -/
def CentrePins.restrict {keys superset : Finset Key} (sub : keys ⊆ superset)
    (pins : CentrePins dimension superset) : CentrePins dimension keys :=
  fun i => pins ⟨i.val,sub i.property⟩

/-- The tensor of the chosen characters, as a linear read on
an entire central tensor. -/
def centreCharacter (character : ∀ i, Fin (dimension i)) (keys : Finset Key) :
    (CentrePins dimension keys → K) →ₗ[K] K :=
  LinearMap.proj (fun i : keys => character i.val)

variable [DecidableEq Key]

/-- The multiplication table on shared centre indices. It keeps
one output for each pair in the union and keeps the two selections
independent for pairs belonging to distinct characters. -/
def centreFrameMerge (left right : Finset Key) :
    Matrix (CentrePins dimension (left ∪ right)) (CentrePins dimension left × CentrePins dimension right) K :=
  fun pins pair =>
    if pair = (CentrePins.restrict dimension Finset.subset_union_left pins,
      CentrePins.restrict dimension Finset.subset_union_right pins) then 1 else 0

end SymPlGH.NativeOwner
