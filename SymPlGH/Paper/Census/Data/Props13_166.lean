module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1660 : (graphEndpointDecision (level13.getD 1660 dflt) && connCheck (level13.getD 1660 dflt) &&
    !graphPlanarDecision (level13.getD 1660 dflt)) = true := by
  decide +kernel

theorem props13_1661 : (graphEndpointDecision (level13.getD 1661 dflt) && connCheck (level13.getD 1661 dflt) &&
    !graphPlanarDecision (level13.getD 1661 dflt)) = true := by
  decide +kernel

theorem props13_1662 : (graphEndpointDecision (level13.getD 1662 dflt) && connCheck (level13.getD 1662 dflt) &&
    !graphPlanarDecision (level13.getD 1662 dflt)) = true := by
  decide +kernel

theorem props13_1663 : (graphEndpointDecision (level13.getD 1663 dflt) && connCheck (level13.getD 1663 dflt) &&
    !graphPlanarDecision (level13.getD 1663 dflt)) = true := by
  decide +kernel

theorem props13_1664 : (graphEndpointDecision (level13.getD 1664 dflt) && connCheck (level13.getD 1664 dflt) &&
    !graphPlanarDecision (level13.getD 1664 dflt)) = true := by
  decide +kernel

theorem props13_1665 : (graphEndpointDecision (level13.getD 1665 dflt) && connCheck (level13.getD 1665 dflt) &&
    !graphPlanarDecision (level13.getD 1665 dflt)) = true := by
  decide +kernel

theorem props13_1666 : (graphEndpointDecision (level13.getD 1666 dflt) && connCheck (level13.getD 1666 dflt) &&
    !graphPlanarDecision (level13.getD 1666 dflt)) = true := by
  decide +kernel

theorem props13_1667 : (graphEndpointDecision (level13.getD 1667 dflt) && connCheck (level13.getD 1667 dflt) &&
    !graphPlanarDecision (level13.getD 1667 dflt)) = true := by
  decide +kernel

theorem props13_1668 : (graphEndpointDecision (level13.getD 1668 dflt) && connCheck (level13.getD 1668 dflt) &&
    !graphPlanarDecision (level13.getD 1668 dflt)) = true := by
  decide +kernel

theorem props13_1669 : (graphEndpointDecision (level13.getD 1669 dflt) && connCheck (level13.getD 1669 dflt) &&
    !graphPlanarDecision (level13.getD 1669 dflt)) = true := by
  decide +kernel

theorem props13_chunk166 : ∀ i ∈ List.range' 1660 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1660 ∨ i = 1661 ∨ i = 1662 ∨ i = 1663 ∨ i = 1664 ∨ i = 1665 ∨ i = 1666 ∨ i = 1667 ∨ i = 1668 ∨ i = 1669 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1660, props13_1661, props13_1662, props13_1663, props13_1664, props13_1665, props13_1666, props13_1667, props13_1668, props13_1669]

end SymPlGH.Paper.Census
