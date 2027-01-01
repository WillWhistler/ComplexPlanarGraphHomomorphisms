module

public import SymPlGH.Core.Finite.FiniteGroupRootedGauge

/-!
# Triangular changes of group-valued tree variables

At a nonroot vertex, its charge is a product of a factor determined
by strictly deeper tree variables and its own parent-edge variable.
The change of variables is bijective for any finite group. This is
the algebraic part of the tree-charge substitution; a concrete
cyclic-order factor and its costed inverse require graph data.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical

variable {V G : Type} [Fintype V] [DecidableEq V]
  [Group G]

/-- A group assignment with the root coordinate fixed to one. -/
def RankedRootedTree.RootFixed
    (tree : RankedRootedTree V) : Type :=
  {x : V → G // x tree.root = 1}

/-- The root-fixed group assignments of a tree are finite. -/
noncomputable instance RankedRootedTree.rootFixedFintype
    [Fintype G] (tree : RankedRootedTree V) :
    Fintype (tree.RootFixed (G := G)) := by
  classical
  dsimp [RankedRootedTree.RootFixed]
  infer_instance

namespace RankedRootedTree

/-- An arbitrary triangular charge factor. At each nonroot vertex,
the factor may inspect only variables of strictly greater rank. -/
def charge (tree : RankedRootedTree V)
    (factor : (V → G) → V → G)
    (x : tree.RootFixed (G := G)) :
    tree.RootFixed (G := G) :=
  ⟨fun v => if v = tree.root then 1
      else factor x.1 v * x.1 v,
    by simp⟩

variable [Fintype G]

end RankedRootedTree

end SymPlGH.Core
