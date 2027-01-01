module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1480 : (graphEndpointDecision (level13.getD 1480 dflt) && connCheck (level13.getD 1480 dflt) &&
    !graphPlanarDecision (level13.getD 1480 dflt)) = true := by
  decide +kernel

theorem props13_1481 : (graphEndpointDecision (level13.getD 1481 dflt) && connCheck (level13.getD 1481 dflt) &&
    !graphPlanarDecision (level13.getD 1481 dflt)) = true := by
  decide +kernel

theorem props13_1482 : (graphEndpointDecision (level13.getD 1482 dflt) && connCheck (level13.getD 1482 dflt) &&
    !graphPlanarDecision (level13.getD 1482 dflt)) = true := by
  decide +kernel

theorem props13_1483 : (graphEndpointDecision (level13.getD 1483 dflt) && connCheck (level13.getD 1483 dflt) &&
    !graphPlanarDecision (level13.getD 1483 dflt)) = true := by
  decide +kernel

theorem props13_1484 : (graphEndpointDecision (level13.getD 1484 dflt) && connCheck (level13.getD 1484 dflt) &&
    !graphPlanarDecision (level13.getD 1484 dflt)) = true := by
  decide +kernel

theorem props13_1485 : (graphEndpointDecision (level13.getD 1485 dflt) && connCheck (level13.getD 1485 dflt) &&
    !graphPlanarDecision (level13.getD 1485 dflt)) = true := by
  decide +kernel

theorem props13_1486 : (graphEndpointDecision (level13.getD 1486 dflt) && connCheck (level13.getD 1486 dflt) &&
    !graphPlanarDecision (level13.getD 1486 dflt)) = true := by
  decide +kernel

theorem props13_1487 : (graphEndpointDecision (level13.getD 1487 dflt) && connCheck (level13.getD 1487 dflt) &&
    !graphPlanarDecision (level13.getD 1487 dflt)) = true := by
  decide +kernel

theorem props13_1488 : (graphEndpointDecision (level13.getD 1488 dflt) && connCheck (level13.getD 1488 dflt) &&
    !graphPlanarDecision (level13.getD 1488 dflt)) = true := by
  decide +kernel

theorem props13_1489 : (graphEndpointDecision (level13.getD 1489 dflt) && connCheck (level13.getD 1489 dflt) &&
    !graphPlanarDecision (level13.getD 1489 dflt)) = true := by
  decide +kernel

theorem props13_chunk148 : ∀ i ∈ List.range' 1480 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1480 ∨ i = 1481 ∨ i = 1482 ∨ i = 1483 ∨ i = 1484 ∨ i = 1485 ∨ i = 1486 ∨ i = 1487 ∨ i = 1488 ∨ i = 1489 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1480, props13_1481, props13_1482, props13_1483, props13_1484, props13_1485, props13_1486, props13_1487, props13_1488, props13_1489]

end SymPlGH.Paper.Census
