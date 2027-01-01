module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Group.Units.Basic
public import Mathlib.Data.Fin.Basic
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
public import Batteries.Tactic.Alias
public import Batteries.Tactic.PermuteGoals
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.Prod.Basic
public import Mathlib.Data.Sum.Basic
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.TypeStar

/-!
# Gluing the four-port facet scales

The two facets at the same port are disjoint. Every other pair
intersects. Reciprocal overlaps and the triangle equations give
one scale on each facet using three reference ports.
-/

@[expose] public section

namespace SymPlGH.SheetSelector

/-- The two possible bits at each of the four ports. -/
abbrev FourPortFacet := Fin 4 × Bool

end SymPlGH.SheetSelector
