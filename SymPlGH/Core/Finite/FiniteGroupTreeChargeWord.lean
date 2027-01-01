module

public import SymPlGH.Core.Finite.FiniteGroupTreeChargeTriangular
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.Meta.UnusedNames
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Tactic.Alias
public import Batteries.Tactic.PermuteGoals
public import Batteries.Tactic.SeqFocus
public import Mathlib.Algebra.Divisibility.Basic
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Conv

/-!
# Ordered symbolic words for finite tree charges

The nonroot parent-edge label is a word in nonroot vertex charges.
The child words occur in reverse child order, followed by the
vertex's own charge. This uses the exact noncommutative cyclic order
of the tree-charge inverse.
-/

@[expose] public section

namespace SymPlGH.Core

variable {V G : Type} [DecidableEq V] [Group G]

namespace RankedRootedTree

/-- The ordered formal charge letters for one recovered parent edge.
The root has no parent edge and contributes the empty word. -/
def inverseChargeWordAt
    (tree : RankedRootedTree V)
    (children : V → List V)
    (hchildren : ∀ v child, child ∈ children v →
      tree.rank v < tree.rank child)
    (bound : ℕ) (hbound : ∀ v, tree.rank v ≤ bound)
    (v : V) : List V :=
  if _h : v = tree.root then []
  else ((children v).reverse.attach.flatMap fun child =>
    tree.inverseChargeWordAt children hchildren bound hbound
      child.1) ++ [v]
termination_by bound - tree.rank v
decreasing_by
  have hmem : child.1 ∈ children v :=
    List.mem_reverse.mp child.2
  have hgreater := hchildren v child.1 hmem
  have hvBound := hbound v
  have hchildBound := hbound child.1
  omega

/-- Evaluate a symbolic charge word in any target group. -/
def evalChargeWord (charge : V → G) (word : List V) : G :=
  (word.map charge).prod

end RankedRootedTree

end SymPlGH.Core
