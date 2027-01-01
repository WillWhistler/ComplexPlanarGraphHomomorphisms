module

public import SymPlGH.Source.MarkedCurveParity
public import Mathlib.Dynamics.PeriodicPts.Lemmas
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
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.PNat.Basic
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# Source-bounded closed orbits of two finite matchings

The composition of two involutions is a permutation. Starting at any
point of a finite carrier, its least positive period gives a closed
walk that alternates the two matching moves. Its list of starting
points for the two-step passes has no repetitions, and both the
number of passes and the number of elementary moves are bounded by
the finite carrier size. No planarity or simplicity of the underlying
unlabelled graph is used; the two matching tags remain distinct even
when they connect the same pair of points.

An orbit may be a proper subset of a connected two-matching
component. Component coverage is a separate theorem.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Source.MarkedCurve
open scoped Classical

/-- A tagged move of either finite matching. -/
inductive TwoMatchingMove {X : Type}
    (edge mate : X → X) : X → X → Type where
  | through (point : X) : TwoMatchingMove edge mate point (mate point)
  | edge (point : X) : TwoMatchingMove edge mate point (edge point)

end SymPlGH.Source
