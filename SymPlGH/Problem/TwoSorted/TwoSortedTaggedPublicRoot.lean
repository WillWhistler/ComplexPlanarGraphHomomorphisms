module

public import SymPlGH.Problem.TwoSorted.TwoSortedConnectedTaggedRoot
public import SymPlGH.Problem.Rooted.RootedMixedTransport
public import SymPlGH.Problem.Rooted.RootedSelectedFiniteQuery
public import SymPlGH.Problem.ComponentConnectedBridge

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-!
# Public rooted value of a tagged block component

Each connected typed component has a public plane GH graph with the
same incidences. Its intrinsic root tag selects one of the two fixed
colour-side subsets of the symmetric block matrix.
-/

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH.GHStatement
open PlanarHom.Complexity
open PlanarHom.HomogeneousSourceOrientation

noncomputable section

/-- The colours on a given shore. -/
def sideColourSet {leftColours rightColours : ℕ}
    (side : Bool) : Finset (Fin (leftColours + rightColours)) :=
  Finset.univ.filter (fun colour =>
    colourSide colour = side)

/-- The colour set of a side is the bipartite domain of that side. -/
theorem sideColourSet_coe
    {leftColours rightColours : ℕ}
    (d : Fin 2) :
    (↑(sideColourSet (leftColours := leftColours)
      (rightColours := rightColours)
      (decide (d = 1))) : Set (Fin (leftColours + rightColours))) =
      PlanarHom.FixedRealRootRestrictions.Bipartite.domains
        (colourSide (leftColours := leftColours)
          (rightColours := rightColours)) d := by
  ext colour
  simp [sideColourSet,
    PlanarHom.FixedRealRootRestrictions.Bipartite.domains]

end
end SymPlGH.TwoSorted
