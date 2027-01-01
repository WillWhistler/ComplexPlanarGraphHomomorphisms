module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1650 : (graphEndpointDecision (level13.getD 1650 dflt) && connCheck (level13.getD 1650 dflt) &&
    !graphPlanarDecision (level13.getD 1650 dflt)) = true := by
  decide +kernel

theorem props13_1651 : (graphEndpointDecision (level13.getD 1651 dflt) && connCheck (level13.getD 1651 dflt) &&
    !graphPlanarDecision (level13.getD 1651 dflt)) = true := by
  decide +kernel

theorem props13_1652 : (graphEndpointDecision (level13.getD 1652 dflt) && connCheck (level13.getD 1652 dflt) &&
    !graphPlanarDecision (level13.getD 1652 dflt)) = true := by
  decide +kernel

theorem props13_1653 : (graphEndpointDecision (level13.getD 1653 dflt) && connCheck (level13.getD 1653 dflt) &&
    !graphPlanarDecision (level13.getD 1653 dflt)) = true := by
  decide +kernel

theorem props13_1654 : (graphEndpointDecision (level13.getD 1654 dflt) && connCheck (level13.getD 1654 dflt) &&
    !graphPlanarDecision (level13.getD 1654 dflt)) = true := by
  decide +kernel

theorem props13_1655 : (graphEndpointDecision (level13.getD 1655 dflt) && connCheck (level13.getD 1655 dflt) &&
    !graphPlanarDecision (level13.getD 1655 dflt)) = true := by
  decide +kernel

theorem props13_1656 : (graphEndpointDecision (level13.getD 1656 dflt) && connCheck (level13.getD 1656 dflt) &&
    !graphPlanarDecision (level13.getD 1656 dflt)) = true := by
  decide +kernel

theorem props13_1657 : (graphEndpointDecision (level13.getD 1657 dflt) && connCheck (level13.getD 1657 dflt) &&
    !graphPlanarDecision (level13.getD 1657 dflt)) = true := by
  decide +kernel

theorem props13_1658 : (graphEndpointDecision (level13.getD 1658 dflt) && connCheck (level13.getD 1658 dflt) &&
    !graphPlanarDecision (level13.getD 1658 dflt)) = true := by
  decide +kernel

theorem props13_1659 : (graphEndpointDecision (level13.getD 1659 dflt) && connCheck (level13.getD 1659 dflt) &&
    !graphPlanarDecision (level13.getD 1659 dflt)) = true := by
  decide +kernel

theorem props13_chunk165 : ∀ i ∈ List.range' 1650 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1650 ∨ i = 1651 ∨ i = 1652 ∨ i = 1653 ∨ i = 1654 ∨ i = 1655 ∨ i = 1656 ∨ i = 1657 ∨ i = 1658 ∨ i = 1659 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1650, props13_1651, props13_1652, props13_1653, props13_1654, props13_1655, props13_1656, props13_1657, props13_1658, props13_1659]

end SymPlGH.Paper.Census
