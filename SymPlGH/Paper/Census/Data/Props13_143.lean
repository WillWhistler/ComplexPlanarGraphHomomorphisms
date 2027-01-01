module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1430 : (graphEndpointDecision (level13.getD 1430 dflt) && connCheck (level13.getD 1430 dflt) &&
    !graphPlanarDecision (level13.getD 1430 dflt)) = true := by
  decide +kernel

theorem props13_1431 : (graphEndpointDecision (level13.getD 1431 dflt) && connCheck (level13.getD 1431 dflt) &&
    !graphPlanarDecision (level13.getD 1431 dflt)) = true := by
  decide +kernel

theorem props13_1432 : (graphEndpointDecision (level13.getD 1432 dflt) && connCheck (level13.getD 1432 dflt) &&
    !graphPlanarDecision (level13.getD 1432 dflt)) = true := by
  decide +kernel

theorem props13_1433 : (graphEndpointDecision (level13.getD 1433 dflt) && connCheck (level13.getD 1433 dflt) &&
    !graphPlanarDecision (level13.getD 1433 dflt)) = true := by
  decide +kernel

theorem props13_1434 : (graphEndpointDecision (level13.getD 1434 dflt) && connCheck (level13.getD 1434 dflt) &&
    !graphPlanarDecision (level13.getD 1434 dflt)) = true := by
  decide +kernel

theorem props13_1435 : (graphEndpointDecision (level13.getD 1435 dflt) && connCheck (level13.getD 1435 dflt) &&
    !graphPlanarDecision (level13.getD 1435 dflt)) = true := by
  decide +kernel

theorem props13_1436 : (graphEndpointDecision (level13.getD 1436 dflt) && connCheck (level13.getD 1436 dflt) &&
    !graphPlanarDecision (level13.getD 1436 dflt)) = true := by
  decide +kernel

theorem props13_1437 : (graphEndpointDecision (level13.getD 1437 dflt) && connCheck (level13.getD 1437 dflt) &&
    !graphPlanarDecision (level13.getD 1437 dflt)) = true := by
  decide +kernel

theorem props13_1438 : (graphEndpointDecision (level13.getD 1438 dflt) && connCheck (level13.getD 1438 dflt) &&
    !graphPlanarDecision (level13.getD 1438 dflt)) = true := by
  decide +kernel

theorem props13_1439 : (graphEndpointDecision (level13.getD 1439 dflt) && connCheck (level13.getD 1439 dflt) &&
    !graphPlanarDecision (level13.getD 1439 dflt)) = true := by
  decide +kernel

theorem props13_chunk143 : ∀ i ∈ List.range' 1430 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1430 ∨ i = 1431 ∨ i = 1432 ∨ i = 1433 ∨ i = 1434 ∨ i = 1435 ∨ i = 1436 ∨ i = 1437 ∨ i = 1438 ∨ i = 1439 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1430, props13_1431, props13_1432, props13_1433, props13_1434, props13_1435, props13_1436, props13_1437, props13_1438, props13_1439]

end SymPlGH.Paper.Census
