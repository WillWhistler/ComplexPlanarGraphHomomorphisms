module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1470 : (graphEndpointDecision (level13.getD 1470 dflt) && connCheck (level13.getD 1470 dflt) &&
    !graphPlanarDecision (level13.getD 1470 dflt)) = true := by
  decide +kernel

theorem props13_1471 : (graphEndpointDecision (level13.getD 1471 dflt) && connCheck (level13.getD 1471 dflt) &&
    !graphPlanarDecision (level13.getD 1471 dflt)) = true := by
  decide +kernel

theorem props13_1472 : (graphEndpointDecision (level13.getD 1472 dflt) && connCheck (level13.getD 1472 dflt) &&
    !graphPlanarDecision (level13.getD 1472 dflt)) = true := by
  decide +kernel

theorem props13_1473 : (graphEndpointDecision (level13.getD 1473 dflt) && connCheck (level13.getD 1473 dflt) &&
    !graphPlanarDecision (level13.getD 1473 dflt)) = true := by
  decide +kernel

theorem props13_1474 : (graphEndpointDecision (level13.getD 1474 dflt) && connCheck (level13.getD 1474 dflt) &&
    !graphPlanarDecision (level13.getD 1474 dflt)) = true := by
  decide +kernel

theorem props13_1475 : (graphEndpointDecision (level13.getD 1475 dflt) && connCheck (level13.getD 1475 dflt) &&
    !graphPlanarDecision (level13.getD 1475 dflt)) = true := by
  decide +kernel

theorem props13_1476 : (graphEndpointDecision (level13.getD 1476 dflt) && connCheck (level13.getD 1476 dflt) &&
    !graphPlanarDecision (level13.getD 1476 dflt)) = true := by
  decide +kernel

theorem props13_1477 : (graphEndpointDecision (level13.getD 1477 dflt) && connCheck (level13.getD 1477 dflt) &&
    !graphPlanarDecision (level13.getD 1477 dflt)) = true := by
  decide +kernel

theorem props13_1478 : (graphEndpointDecision (level13.getD 1478 dflt) && connCheck (level13.getD 1478 dflt) &&
    !graphPlanarDecision (level13.getD 1478 dflt)) = true := by
  decide +kernel

theorem props13_1479 : (graphEndpointDecision (level13.getD 1479 dflt) && connCheck (level13.getD 1479 dflt) &&
    !graphPlanarDecision (level13.getD 1479 dflt)) = true := by
  decide +kernel

theorem props13_chunk147 : ∀ i ∈ List.range' 1470 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1470 ∨ i = 1471 ∨ i = 1472 ∨ i = 1473 ∨ i = 1474 ∨ i = 1475 ∨ i = 1476 ∨ i = 1477 ∨ i = 1478 ∨ i = 1479 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1470, props13_1471, props13_1472, props13_1473, props13_1474, props13_1475, props13_1476, props13_1477, props13_1478, props13_1479]

end SymPlGH.Paper.Census
