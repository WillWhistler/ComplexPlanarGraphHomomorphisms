module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1570 : (graphEndpointDecision (level13.getD 1570 dflt) && connCheck (level13.getD 1570 dflt) &&
    !graphPlanarDecision (level13.getD 1570 dflt)) = true := by
  decide +kernel

theorem props13_1571 : (graphEndpointDecision (level13.getD 1571 dflt) && connCheck (level13.getD 1571 dflt) &&
    !graphPlanarDecision (level13.getD 1571 dflt)) = true := by
  decide +kernel

theorem props13_1572 : (graphEndpointDecision (level13.getD 1572 dflt) && connCheck (level13.getD 1572 dflt) &&
    !graphPlanarDecision (level13.getD 1572 dflt)) = true := by
  decide +kernel

theorem props13_1573 : (graphEndpointDecision (level13.getD 1573 dflt) && connCheck (level13.getD 1573 dflt) &&
    !graphPlanarDecision (level13.getD 1573 dflt)) = true := by
  decide +kernel

theorem props13_1574 : (graphEndpointDecision (level13.getD 1574 dflt) && connCheck (level13.getD 1574 dflt) &&
    !graphPlanarDecision (level13.getD 1574 dflt)) = true := by
  decide +kernel

theorem props13_1575 : (graphEndpointDecision (level13.getD 1575 dflt) && connCheck (level13.getD 1575 dflt) &&
    !graphPlanarDecision (level13.getD 1575 dflt)) = true := by
  decide +kernel

theorem props13_1576 : (graphEndpointDecision (level13.getD 1576 dflt) && connCheck (level13.getD 1576 dflt) &&
    !graphPlanarDecision (level13.getD 1576 dflt)) = true := by
  decide +kernel

theorem props13_1577 : (graphEndpointDecision (level13.getD 1577 dflt) && connCheck (level13.getD 1577 dflt) &&
    !graphPlanarDecision (level13.getD 1577 dflt)) = true := by
  decide +kernel

theorem props13_1578 : (graphEndpointDecision (level13.getD 1578 dflt) && connCheck (level13.getD 1578 dflt) &&
    !graphPlanarDecision (level13.getD 1578 dflt)) = true := by
  decide +kernel

theorem props13_1579 : (graphEndpointDecision (level13.getD 1579 dflt) && connCheck (level13.getD 1579 dflt) &&
    !graphPlanarDecision (level13.getD 1579 dflt)) = true := by
  decide +kernel

theorem props13_chunk157 : ∀ i ∈ List.range' 1570 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1570 ∨ i = 1571 ∨ i = 1572 ∨ i = 1573 ∨ i = 1574 ∨ i = 1575 ∨ i = 1576 ∨ i = 1577 ∨ i = 1578 ∨ i = 1579 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1570, props13_1571, props13_1572, props13_1573, props13_1574, props13_1575, props13_1576, props13_1577, props13_1578, props13_1579]

end SymPlGH.Paper.Census
