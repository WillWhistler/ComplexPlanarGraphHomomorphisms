module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1560 : (graphEndpointDecision (level13.getD 1560 dflt) && connCheck (level13.getD 1560 dflt) &&
    !graphPlanarDecision (level13.getD 1560 dflt)) = true := by
  decide +kernel

theorem props13_1561 : (graphEndpointDecision (level13.getD 1561 dflt) && connCheck (level13.getD 1561 dflt) &&
    !graphPlanarDecision (level13.getD 1561 dflt)) = true := by
  decide +kernel

theorem props13_1562 : (graphEndpointDecision (level13.getD 1562 dflt) && connCheck (level13.getD 1562 dflt) &&
    !graphPlanarDecision (level13.getD 1562 dflt)) = true := by
  decide +kernel

theorem props13_1563 : (graphEndpointDecision (level13.getD 1563 dflt) && connCheck (level13.getD 1563 dflt) &&
    !graphPlanarDecision (level13.getD 1563 dflt)) = true := by
  decide +kernel

theorem props13_1564 : (graphEndpointDecision (level13.getD 1564 dflt) && connCheck (level13.getD 1564 dflt) &&
    !graphPlanarDecision (level13.getD 1564 dflt)) = true := by
  decide +kernel

theorem props13_1565 : (graphEndpointDecision (level13.getD 1565 dflt) && connCheck (level13.getD 1565 dflt) &&
    !graphPlanarDecision (level13.getD 1565 dflt)) = true := by
  decide +kernel

theorem props13_1566 : (graphEndpointDecision (level13.getD 1566 dflt) && connCheck (level13.getD 1566 dflt) &&
    !graphPlanarDecision (level13.getD 1566 dflt)) = true := by
  decide +kernel

theorem props13_1567 : (graphEndpointDecision (level13.getD 1567 dflt) && connCheck (level13.getD 1567 dflt) &&
    !graphPlanarDecision (level13.getD 1567 dflt)) = true := by
  decide +kernel

theorem props13_1568 : (graphEndpointDecision (level13.getD 1568 dflt) && connCheck (level13.getD 1568 dflt) &&
    !graphPlanarDecision (level13.getD 1568 dflt)) = true := by
  decide +kernel

theorem props13_1569 : (graphEndpointDecision (level13.getD 1569 dflt) && connCheck (level13.getD 1569 dflt) &&
    !graphPlanarDecision (level13.getD 1569 dflt)) = true := by
  decide +kernel

theorem props13_chunk156 : ∀ i ∈ List.range' 1560 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1560 ∨ i = 1561 ∨ i = 1562 ∨ i = 1563 ∨ i = 1564 ∨ i = 1565 ∨ i = 1566 ∨ i = 1567 ∨ i = 1568 ∨ i = 1569 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1560, props13_1561, props13_1562, props13_1563, props13_1564, props13_1565, props13_1566, props13_1567, props13_1568, props13_1569]

end SymPlGH.Paper.Census
