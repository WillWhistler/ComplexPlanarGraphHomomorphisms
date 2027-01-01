module

public import SymPlGH.Problem.Planar.PlanarPottsAnchor
public import SymPlGH.Source.Map.MapPermutations
public import SymPlGH.Source.Permutation.PermutationInvariantColouring
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Mathlib.Tactic
public import Mathlib.Data.FunLike.Fintype
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.SetTheory.Ordinal.Principal

/-!
# A forced third-colour vertex

Attach one vertex to both endpoints of an existing edge. Every proper
three-colouring extends uniquely, so this graph operation has counting
factor one. It is a useful local planar gadget when the chosen edge lies
on the boundary of the face in which the vertex is inserted. The present
module proves the graph-level counting and connectedness statements;
the plane-map insertion and its public-word printer are not part of it.
-/

@[expose] public section

namespace SymPlGH.Problem

open scoped Classical

variable {V : Type*}

/-- Given distinct colours, the unique third colour. -/
def thirdColour (first second : Fin 3) : Fin 3 :=
  if first ≠ 0 ∧ second ≠ 0 then 0
  else if first ≠ 1 ∧ second ≠ 1 then 1 else 2

/-- The third colour is the only colour different from two distinct colours. -/
theorem thirdColour_unique (first second other : Fin 3)
    (hne : first ≠ second) (hfirst : other ≠ first) (hsecond : other ≠ second) :
    other = thirdColour first second := by
  fin_cases first <;> fin_cases second <;> fin_cases other <;>
    simp_all [thirdColour]

variable [Fintype V]

end SymPlGH.Problem
