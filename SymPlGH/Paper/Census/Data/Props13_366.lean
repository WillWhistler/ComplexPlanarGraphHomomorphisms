module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3660 : (graphEndpointDecision (level13.getD 3660 dflt) && connCheck (level13.getD 3660 dflt) &&
    !graphPlanarDecision (level13.getD 3660 dflt)) = true := by
  decide +kernel

theorem props13_3661 : (graphEndpointDecision (level13.getD 3661 dflt) && connCheck (level13.getD 3661 dflt) &&
    !graphPlanarDecision (level13.getD 3661 dflt)) = true := by
  decide +kernel

theorem props13_3662 : (graphEndpointDecision (level13.getD 3662 dflt) && connCheck (level13.getD 3662 dflt) &&
    !graphPlanarDecision (level13.getD 3662 dflt)) = true := by
  decide +kernel

theorem props13_3663 : (graphEndpointDecision (level13.getD 3663 dflt) && connCheck (level13.getD 3663 dflt) &&
    !graphPlanarDecision (level13.getD 3663 dflt)) = true := by
  decide +kernel

theorem props13_3664 : (graphEndpointDecision (level13.getD 3664 dflt) && connCheck (level13.getD 3664 dflt) &&
    !graphPlanarDecision (level13.getD 3664 dflt)) = true := by
  decide +kernel

theorem props13_3665 : (graphEndpointDecision (level13.getD 3665 dflt) && connCheck (level13.getD 3665 dflt) &&
    !graphPlanarDecision (level13.getD 3665 dflt)) = true := by
  decide +kernel

theorem props13_3666 : (graphEndpointDecision (level13.getD 3666 dflt) && connCheck (level13.getD 3666 dflt) &&
    !graphPlanarDecision (level13.getD 3666 dflt)) = true := by
  decide +kernel

theorem props13_3667 : (graphEndpointDecision (level13.getD 3667 dflt) && connCheck (level13.getD 3667 dflt) &&
    !graphPlanarDecision (level13.getD 3667 dflt)) = true := by
  decide +kernel

theorem props13_3668 : (graphEndpointDecision (level13.getD 3668 dflt) && connCheck (level13.getD 3668 dflt) &&
    !graphPlanarDecision (level13.getD 3668 dflt)) = true := by
  decide +kernel

theorem props13_3669 : (graphEndpointDecision (level13.getD 3669 dflt) && connCheck (level13.getD 3669 dflt) &&
    !graphPlanarDecision (level13.getD 3669 dflt)) = true := by
  decide +kernel

theorem props13_chunk366 : ∀ i ∈ List.range' 3660 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3660 ∨ i = 3661 ∨ i = 3662 ∨ i = 3663 ∨ i = 3664 ∨ i = 3665 ∨ i = 3666 ∨ i = 3667 ∨ i = 3668 ∨ i = 3669 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3660, props13_3661, props13_3662, props13_3663, props13_3664, props13_3665, props13_3666, props13_3667, props13_3668, props13_3669]

end SymPlGH.Paper.Census
