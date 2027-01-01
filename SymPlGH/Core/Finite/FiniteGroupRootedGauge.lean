module

public import Mathlib

/-!
# Group potentials on a ranked rooted tree

A parent pointer with strictly decreasing rank supplies the part of
face gauge fixing that only uses a tree. The potential is normalized
at the root and recovers each oriented tree-edge label. Residual
labels on other edges are defined by the same noncommutative formula.
-/

@[expose] public section

namespace SymPlGH.Core

variable {V D G : Type} [DecidableEq V] [Group G]

/-- A parent pointer whose rank decreases toward the root. -/
structure RankedRootedTree (V : Type) where
  root : V
  parent : V → V
  rank : V → ℕ
  decrease : ∀ v, v ≠ root → rank (parent v) < rank v

namespace RankedRootedTree

/-- Unique root-normalized potential determined by the oriented
labels on parent edges. -/
def potential (tree : RankedRootedTree V) (edge : V → G)
    (v : V) : G :=
  if _h : v = tree.root then 1
  else tree.potential edge (tree.parent v) * edge v
termination_by tree.rank v
decreasing_by exact tree.decrease v _h

/-- An arbitrary oriented edge label is uniquely reconstructed from
its residual label and the two endpoint potentials. -/
def residual (tree : RankedRootedTree V) (edge : V → G)
    (before after : D → V) (label : D → G)
    (dart : D) : G :=
  tree.potential edge (before dart) * label dart *
    (tree.potential edge (after dart))⁻¹

end RankedRootedTree

end SymPlGH.Core
