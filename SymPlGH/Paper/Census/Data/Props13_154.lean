module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1540 : (graphEndpointDecision (level13.getD 1540 dflt) && connCheck (level13.getD 1540 dflt) &&
    !graphPlanarDecision (level13.getD 1540 dflt)) = true := by
  decide +kernel

theorem props13_1541 : (graphEndpointDecision (level13.getD 1541 dflt) && connCheck (level13.getD 1541 dflt) &&
    !graphPlanarDecision (level13.getD 1541 dflt)) = true := by
  decide +kernel

theorem props13_1542 : (graphEndpointDecision (level13.getD 1542 dflt) && connCheck (level13.getD 1542 dflt) &&
    !graphPlanarDecision (level13.getD 1542 dflt)) = true := by
  decide +kernel

theorem props13_1543 : (graphEndpointDecision (level13.getD 1543 dflt) && connCheck (level13.getD 1543 dflt) &&
    !graphPlanarDecision (level13.getD 1543 dflt)) = true := by
  decide +kernel

theorem props13_1544 : (graphEndpointDecision (level13.getD 1544 dflt) && connCheck (level13.getD 1544 dflt) &&
    !graphPlanarDecision (level13.getD 1544 dflt)) = true := by
  decide +kernel

theorem props13_1545 : (graphEndpointDecision (level13.getD 1545 dflt) && connCheck (level13.getD 1545 dflt) &&
    !graphPlanarDecision (level13.getD 1545 dflt)) = true := by
  decide +kernel

theorem props13_1546 : (graphEndpointDecision (level13.getD 1546 dflt) && connCheck (level13.getD 1546 dflt) &&
    !graphPlanarDecision (level13.getD 1546 dflt)) = true := by
  decide +kernel

theorem props13_1547 : (graphEndpointDecision (level13.getD 1547 dflt) && connCheck (level13.getD 1547 dflt) &&
    !graphPlanarDecision (level13.getD 1547 dflt)) = true := by
  decide +kernel

theorem props13_1548 : (graphEndpointDecision (level13.getD 1548 dflt) && connCheck (level13.getD 1548 dflt) &&
    !graphPlanarDecision (level13.getD 1548 dflt)) = true := by
  decide +kernel

theorem props13_1549 : (graphEndpointDecision (level13.getD 1549 dflt) && connCheck (level13.getD 1549 dflt) &&
    !graphPlanarDecision (level13.getD 1549 dflt)) = true := by
  decide +kernel

theorem props13_chunk154 : ∀ i ∈ List.range' 1540 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1540 ∨ i = 1541 ∨ i = 1542 ∨ i = 1543 ∨ i = 1544 ∨ i = 1545 ∨ i = 1546 ∨ i = 1547 ∨ i = 1548 ∨ i = 1549 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1540, props13_1541, props13_1542, props13_1543, props13_1544, props13_1545, props13_1546, props13_1547, props13_1548, props13_1549]

end SymPlGH.Paper.Census
