module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1590 : (graphEndpointDecision (level13.getD 1590 dflt) && connCheck (level13.getD 1590 dflt) &&
    !graphPlanarDecision (level13.getD 1590 dflt)) = true := by
  decide +kernel

theorem props13_1591 : (graphEndpointDecision (level13.getD 1591 dflt) && connCheck (level13.getD 1591 dflt) &&
    !graphPlanarDecision (level13.getD 1591 dflt)) = true := by
  decide +kernel

theorem props13_1592 : (graphEndpointDecision (level13.getD 1592 dflt) && connCheck (level13.getD 1592 dflt) &&
    !graphPlanarDecision (level13.getD 1592 dflt)) = true := by
  decide +kernel

theorem props13_1593 : (graphEndpointDecision (level13.getD 1593 dflt) && connCheck (level13.getD 1593 dflt) &&
    !graphPlanarDecision (level13.getD 1593 dflt)) = true := by
  decide +kernel

theorem props13_1594 : (graphEndpointDecision (level13.getD 1594 dflt) && connCheck (level13.getD 1594 dflt) &&
    !graphPlanarDecision (level13.getD 1594 dflt)) = true := by
  decide +kernel

theorem props13_1595 : (graphEndpointDecision (level13.getD 1595 dflt) && connCheck (level13.getD 1595 dflt) &&
    !graphPlanarDecision (level13.getD 1595 dflt)) = true := by
  decide +kernel

theorem props13_1596 : (graphEndpointDecision (level13.getD 1596 dflt) && connCheck (level13.getD 1596 dflt) &&
    !graphPlanarDecision (level13.getD 1596 dflt)) = true := by
  decide +kernel

theorem props13_1597 : (graphEndpointDecision (level13.getD 1597 dflt) && connCheck (level13.getD 1597 dflt) &&
    !graphPlanarDecision (level13.getD 1597 dflt)) = true := by
  decide +kernel

theorem props13_1598 : (graphEndpointDecision (level13.getD 1598 dflt) && connCheck (level13.getD 1598 dflt) &&
    !graphPlanarDecision (level13.getD 1598 dflt)) = true := by
  decide +kernel

theorem props13_1599 : (graphEndpointDecision (level13.getD 1599 dflt) && connCheck (level13.getD 1599 dflt) &&
    !graphPlanarDecision (level13.getD 1599 dflt)) = true := by
  decide +kernel

theorem props13_chunk159 : ∀ i ∈ List.range' 1590 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1590 ∨ i = 1591 ∨ i = 1592 ∨ i = 1593 ∨ i = 1594 ∨ i = 1595 ∨ i = 1596 ∨ i = 1597 ∨ i = 1598 ∨ i = 1599 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1590, props13_1591, props13_1592, props13_1593, props13_1594, props13_1595, props13_1596, props13_1597, props13_1598, props13_1599]

end SymPlGH.Paper.Census
