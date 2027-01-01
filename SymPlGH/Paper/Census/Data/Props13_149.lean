module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1490 : (graphEndpointDecision (level13.getD 1490 dflt) && connCheck (level13.getD 1490 dflt) &&
    !graphPlanarDecision (level13.getD 1490 dflt)) = true := by
  decide +kernel

theorem props13_1491 : (graphEndpointDecision (level13.getD 1491 dflt) && connCheck (level13.getD 1491 dflt) &&
    !graphPlanarDecision (level13.getD 1491 dflt)) = true := by
  decide +kernel

theorem props13_1492 : (graphEndpointDecision (level13.getD 1492 dflt) && connCheck (level13.getD 1492 dflt) &&
    !graphPlanarDecision (level13.getD 1492 dflt)) = true := by
  decide +kernel

theorem props13_1493 : (graphEndpointDecision (level13.getD 1493 dflt) && connCheck (level13.getD 1493 dflt) &&
    !graphPlanarDecision (level13.getD 1493 dflt)) = true := by
  decide +kernel

theorem props13_1494 : (graphEndpointDecision (level13.getD 1494 dflt) && connCheck (level13.getD 1494 dflt) &&
    !graphPlanarDecision (level13.getD 1494 dflt)) = true := by
  decide +kernel

theorem props13_1495 : (graphEndpointDecision (level13.getD 1495 dflt) && connCheck (level13.getD 1495 dflt) &&
    !graphPlanarDecision (level13.getD 1495 dflt)) = true := by
  decide +kernel

theorem props13_1496 : (graphEndpointDecision (level13.getD 1496 dflt) && connCheck (level13.getD 1496 dflt) &&
    !graphPlanarDecision (level13.getD 1496 dflt)) = true := by
  decide +kernel

theorem props13_1497 : (graphEndpointDecision (level13.getD 1497 dflt) && connCheck (level13.getD 1497 dflt) &&
    !graphPlanarDecision (level13.getD 1497 dflt)) = true := by
  decide +kernel

theorem props13_1498 : (graphEndpointDecision (level13.getD 1498 dflt) && connCheck (level13.getD 1498 dflt) &&
    !graphPlanarDecision (level13.getD 1498 dflt)) = true := by
  decide +kernel

theorem props13_1499 : (graphEndpointDecision (level13.getD 1499 dflt) && connCheck (level13.getD 1499 dflt) &&
    !graphPlanarDecision (level13.getD 1499 dflt)) = true := by
  decide +kernel

theorem props13_chunk149 : ∀ i ∈ List.range' 1490 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1490 ∨ i = 1491 ∨ i = 1492 ∨ i = 1493 ∨ i = 1494 ∨ i = 1495 ∨ i = 1496 ∨ i = 1497 ∨ i = 1498 ∨ i = 1499 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1490, props13_1491, props13_1492, props13_1493, props13_1494, props13_1495, props13_1496, props13_1497, props13_1498, props13_1499]

end SymPlGH.Paper.Census
