module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1600 : (graphEndpointDecision (level13.getD 1600 dflt) && connCheck (level13.getD 1600 dflt) &&
    !graphPlanarDecision (level13.getD 1600 dflt)) = true := by
  decide +kernel

theorem props13_1601 : (graphEndpointDecision (level13.getD 1601 dflt) && connCheck (level13.getD 1601 dflt) &&
    !graphPlanarDecision (level13.getD 1601 dflt)) = true := by
  decide +kernel

theorem props13_1602 : (graphEndpointDecision (level13.getD 1602 dflt) && connCheck (level13.getD 1602 dflt) &&
    !graphPlanarDecision (level13.getD 1602 dflt)) = true := by
  decide +kernel

theorem props13_1603 : (graphEndpointDecision (level13.getD 1603 dflt) && connCheck (level13.getD 1603 dflt) &&
    !graphPlanarDecision (level13.getD 1603 dflt)) = true := by
  decide +kernel

theorem props13_1604 : (graphEndpointDecision (level13.getD 1604 dflt) && connCheck (level13.getD 1604 dflt) &&
    !graphPlanarDecision (level13.getD 1604 dflt)) = true := by
  decide +kernel

theorem props13_1605 : (graphEndpointDecision (level13.getD 1605 dflt) && connCheck (level13.getD 1605 dflt) &&
    !graphPlanarDecision (level13.getD 1605 dflt)) = true := by
  decide +kernel

theorem props13_1606 : (graphEndpointDecision (level13.getD 1606 dflt) && connCheck (level13.getD 1606 dflt) &&
    !graphPlanarDecision (level13.getD 1606 dflt)) = true := by
  decide +kernel

theorem props13_1607 : (graphEndpointDecision (level13.getD 1607 dflt) && connCheck (level13.getD 1607 dflt) &&
    !graphPlanarDecision (level13.getD 1607 dflt)) = true := by
  decide +kernel

theorem props13_1608 : (graphEndpointDecision (level13.getD 1608 dflt) && connCheck (level13.getD 1608 dflt) &&
    !graphPlanarDecision (level13.getD 1608 dflt)) = true := by
  decide +kernel

theorem props13_1609 : (graphEndpointDecision (level13.getD 1609 dflt) && connCheck (level13.getD 1609 dflt) &&
    !graphPlanarDecision (level13.getD 1609 dflt)) = true := by
  decide +kernel

theorem props13_chunk160 : ∀ i ∈ List.range' 1600 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1600 ∨ i = 1601 ∨ i = 1602 ∨ i = 1603 ∨ i = 1604 ∨ i = 1605 ∨ i = 1606 ∨ i = 1607 ∨ i = 1608 ∨ i = 1609 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1600, props13_1601, props13_1602, props13_1603, props13_1604, props13_1605, props13_1606, props13_1607, props13_1608, props13_1609]

end SymPlGH.Paper.Census
