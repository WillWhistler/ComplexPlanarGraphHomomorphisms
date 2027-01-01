module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1450 : (graphEndpointDecision (level13.getD 1450 dflt) && connCheck (level13.getD 1450 dflt) &&
    !graphPlanarDecision (level13.getD 1450 dflt)) = true := by
  decide +kernel

theorem props13_1451 : (graphEndpointDecision (level13.getD 1451 dflt) && connCheck (level13.getD 1451 dflt) &&
    !graphPlanarDecision (level13.getD 1451 dflt)) = true := by
  decide +kernel

theorem props13_1452 : (graphEndpointDecision (level13.getD 1452 dflt) && connCheck (level13.getD 1452 dflt) &&
    !graphPlanarDecision (level13.getD 1452 dflt)) = true := by
  decide +kernel

theorem props13_1453 : (graphEndpointDecision (level13.getD 1453 dflt) && connCheck (level13.getD 1453 dflt) &&
    !graphPlanarDecision (level13.getD 1453 dflt)) = true := by
  decide +kernel

theorem props13_1454 : (graphEndpointDecision (level13.getD 1454 dflt) && connCheck (level13.getD 1454 dflt) &&
    !graphPlanarDecision (level13.getD 1454 dflt)) = true := by
  decide +kernel

theorem props13_1455 : (graphEndpointDecision (level13.getD 1455 dflt) && connCheck (level13.getD 1455 dflt) &&
    !graphPlanarDecision (level13.getD 1455 dflt)) = true := by
  decide +kernel

theorem props13_1456 : (graphEndpointDecision (level13.getD 1456 dflt) && connCheck (level13.getD 1456 dflt) &&
    !graphPlanarDecision (level13.getD 1456 dflt)) = true := by
  decide +kernel

theorem props13_1457 : (graphEndpointDecision (level13.getD 1457 dflt) && connCheck (level13.getD 1457 dflt) &&
    !graphPlanarDecision (level13.getD 1457 dflt)) = true := by
  decide +kernel

theorem props13_1458 : (graphEndpointDecision (level13.getD 1458 dflt) && connCheck (level13.getD 1458 dflt) &&
    !graphPlanarDecision (level13.getD 1458 dflt)) = true := by
  decide +kernel

theorem props13_1459 : (graphEndpointDecision (level13.getD 1459 dflt) && connCheck (level13.getD 1459 dflt) &&
    !graphPlanarDecision (level13.getD 1459 dflt)) = true := by
  decide +kernel

theorem props13_chunk145 : ∀ i ∈ List.range' 1450 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1450 ∨ i = 1451 ∨ i = 1452 ∨ i = 1453 ∨ i = 1454 ∨ i = 1455 ∨ i = 1456 ∨ i = 1457 ∨ i = 1458 ∨ i = 1459 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1450, props13_1451, props13_1452, props13_1453, props13_1454, props13_1455, props13_1456, props13_1457, props13_1458, props13_1459]

end SymPlGH.Paper.Census
