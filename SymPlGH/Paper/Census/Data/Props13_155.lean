module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1550 : (graphEndpointDecision (level13.getD 1550 dflt) && connCheck (level13.getD 1550 dflt) &&
    !graphPlanarDecision (level13.getD 1550 dflt)) = true := by
  decide +kernel

theorem props13_1551 : (graphEndpointDecision (level13.getD 1551 dflt) && connCheck (level13.getD 1551 dflt) &&
    !graphPlanarDecision (level13.getD 1551 dflt)) = true := by
  decide +kernel

theorem props13_1552 : (graphEndpointDecision (level13.getD 1552 dflt) && connCheck (level13.getD 1552 dflt) &&
    !graphPlanarDecision (level13.getD 1552 dflt)) = true := by
  decide +kernel

theorem props13_1553 : (graphEndpointDecision (level13.getD 1553 dflt) && connCheck (level13.getD 1553 dflt) &&
    !graphPlanarDecision (level13.getD 1553 dflt)) = true := by
  decide +kernel

theorem props13_1554 : (graphEndpointDecision (level13.getD 1554 dflt) && connCheck (level13.getD 1554 dflt) &&
    !graphPlanarDecision (level13.getD 1554 dflt)) = true := by
  decide +kernel

theorem props13_1555 : (graphEndpointDecision (level13.getD 1555 dflt) && connCheck (level13.getD 1555 dflt) &&
    !graphPlanarDecision (level13.getD 1555 dflt)) = true := by
  decide +kernel

theorem props13_1556 : (graphEndpointDecision (level13.getD 1556 dflt) && connCheck (level13.getD 1556 dflt) &&
    !graphPlanarDecision (level13.getD 1556 dflt)) = true := by
  decide +kernel

theorem props13_1557 : (graphEndpointDecision (level13.getD 1557 dflt) && connCheck (level13.getD 1557 dflt) &&
    !graphPlanarDecision (level13.getD 1557 dflt)) = true := by
  decide +kernel

theorem props13_1558 : (graphEndpointDecision (level13.getD 1558 dflt) && connCheck (level13.getD 1558 dflt) &&
    !graphPlanarDecision (level13.getD 1558 dflt)) = true := by
  decide +kernel

theorem props13_1559 : (graphEndpointDecision (level13.getD 1559 dflt) && connCheck (level13.getD 1559 dflt) &&
    !graphPlanarDecision (level13.getD 1559 dflt)) = true := by
  decide +kernel

theorem props13_chunk155 : ∀ i ∈ List.range' 1550 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1550 ∨ i = 1551 ∨ i = 1552 ∨ i = 1553 ∨ i = 1554 ∨ i = 1555 ∨ i = 1556 ∨ i = 1557 ∨ i = 1558 ∨ i = 1559 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1550, props13_1551, props13_1552, props13_1553, props13_1554, props13_1555, props13_1556, props13_1557, props13_1558, props13_1559]

end SymPlGH.Paper.Census
