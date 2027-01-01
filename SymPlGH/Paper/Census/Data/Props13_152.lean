module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1520 : (graphEndpointDecision (level13.getD 1520 dflt) && connCheck (level13.getD 1520 dflt) &&
    !graphPlanarDecision (level13.getD 1520 dflt)) = true := by
  decide +kernel

theorem props13_1521 : (graphEndpointDecision (level13.getD 1521 dflt) && connCheck (level13.getD 1521 dflt) &&
    !graphPlanarDecision (level13.getD 1521 dflt)) = true := by
  decide +kernel

theorem props13_1522 : (graphEndpointDecision (level13.getD 1522 dflt) && connCheck (level13.getD 1522 dflt) &&
    !graphPlanarDecision (level13.getD 1522 dflt)) = true := by
  decide +kernel

theorem props13_1523 : (graphEndpointDecision (level13.getD 1523 dflt) && connCheck (level13.getD 1523 dflt) &&
    !graphPlanarDecision (level13.getD 1523 dflt)) = true := by
  decide +kernel

theorem props13_1524 : (graphEndpointDecision (level13.getD 1524 dflt) && connCheck (level13.getD 1524 dflt) &&
    !graphPlanarDecision (level13.getD 1524 dflt)) = true := by
  decide +kernel

theorem props13_1525 : (graphEndpointDecision (level13.getD 1525 dflt) && connCheck (level13.getD 1525 dflt) &&
    !graphPlanarDecision (level13.getD 1525 dflt)) = true := by
  decide +kernel

theorem props13_1526 : (graphEndpointDecision (level13.getD 1526 dflt) && connCheck (level13.getD 1526 dflt) &&
    !graphPlanarDecision (level13.getD 1526 dflt)) = true := by
  decide +kernel

theorem props13_1527 : (graphEndpointDecision (level13.getD 1527 dflt) && connCheck (level13.getD 1527 dflt) &&
    !graphPlanarDecision (level13.getD 1527 dflt)) = true := by
  decide +kernel

theorem props13_1528 : (graphEndpointDecision (level13.getD 1528 dflt) && connCheck (level13.getD 1528 dflt) &&
    !graphPlanarDecision (level13.getD 1528 dflt)) = true := by
  decide +kernel

theorem props13_1529 : (graphEndpointDecision (level13.getD 1529 dflt) && connCheck (level13.getD 1529 dflt) &&
    !graphPlanarDecision (level13.getD 1529 dflt)) = true := by
  decide +kernel

theorem props13_chunk152 : ∀ i ∈ List.range' 1520 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1520 ∨ i = 1521 ∨ i = 1522 ∨ i = 1523 ∨ i = 1524 ∨ i = 1525 ∨ i = 1526 ∨ i = 1527 ∨ i = 1528 ∨ i = 1529 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1520, props13_1521, props13_1522, props13_1523, props13_1524, props13_1525, props13_1526, props13_1527, props13_1528, props13_1529]

end SymPlGH.Paper.Census
