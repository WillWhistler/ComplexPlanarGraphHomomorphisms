module

public import Mathlib.Logic.Relation
public import Mathlib.Data.Nat.Find
public import Batteries.Control.Lemmas
public import Batteries.Linter.Misc
public import Batteries.Tactic.Alias
public import Batteries.Tactic.SeqFocus
public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Tactic.Push

/-!
# Rank-decreasing parents toward a rooted relation

If every point reaches a designated root set through a relation's
undirected edges, each non-root point has a chosen adjacent parent of
strictly smaller natural rank. The construction uses the shortest
finite relation walk; it does not require the graph to be acyclic or
finite. It supplies the parent data for later finite contraction traces.
-/

@[expose] public section

namespace SymPlGH.Source

variable {α : Type*}

/-- A walk of exactly the displayed length from a point to a root. -/
inductive RootWalk (relation : α → α → Prop) (roots : Set α) :
    ℕ → α → Prop
  | root {point} : point ∈ roots → RootWalk relation roots 0 point
  | step {count point next} :
      relation point next →
      RootWalk relation roots count next →
      RootWalk relation roots (count + 1) point

end SymPlGH.Source
