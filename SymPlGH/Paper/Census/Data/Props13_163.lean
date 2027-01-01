module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1630 : (graphEndpointDecision (level13.getD 1630 dflt) && connCheck (level13.getD 1630 dflt) &&
    !graphPlanarDecision (level13.getD 1630 dflt)) = true := by
  decide +kernel

theorem props13_1631 : (graphEndpointDecision (level13.getD 1631 dflt) && connCheck (level13.getD 1631 dflt) &&
    !graphPlanarDecision (level13.getD 1631 dflt)) = true := by
  decide +kernel

theorem props13_1632 : (graphEndpointDecision (level13.getD 1632 dflt) && connCheck (level13.getD 1632 dflt) &&
    !graphPlanarDecision (level13.getD 1632 dflt)) = true := by
  decide +kernel

theorem props13_1633 : (graphEndpointDecision (level13.getD 1633 dflt) && connCheck (level13.getD 1633 dflt) &&
    !graphPlanarDecision (level13.getD 1633 dflt)) = true := by
  decide +kernel

theorem props13_1634 : (graphEndpointDecision (level13.getD 1634 dflt) && connCheck (level13.getD 1634 dflt) &&
    !graphPlanarDecision (level13.getD 1634 dflt)) = true := by
  decide +kernel

theorem props13_1635 : (graphEndpointDecision (level13.getD 1635 dflt) && connCheck (level13.getD 1635 dflt) &&
    !graphPlanarDecision (level13.getD 1635 dflt)) = true := by
  decide +kernel

theorem props13_1636 : (graphEndpointDecision (level13.getD 1636 dflt) && connCheck (level13.getD 1636 dflt) &&
    !graphPlanarDecision (level13.getD 1636 dflt)) = true := by
  decide +kernel

theorem props13_1637 : (graphEndpointDecision (level13.getD 1637 dflt) && connCheck (level13.getD 1637 dflt) &&
    !graphPlanarDecision (level13.getD 1637 dflt)) = true := by
  decide +kernel

theorem props13_1638 : (graphEndpointDecision (level13.getD 1638 dflt) && connCheck (level13.getD 1638 dflt) &&
    !graphPlanarDecision (level13.getD 1638 dflt)) = true := by
  decide +kernel

theorem props13_1639 : (graphEndpointDecision (level13.getD 1639 dflt) && connCheck (level13.getD 1639 dflt) &&
    !graphPlanarDecision (level13.getD 1639 dflt)) = true := by
  decide +kernel

theorem props13_chunk163 : ∀ i ∈ List.range' 1630 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1630 ∨ i = 1631 ∨ i = 1632 ∨ i = 1633 ∨ i = 1634 ∨ i = 1635 ∨ i = 1636 ∨ i = 1637 ∨ i = 1638 ∨ i = 1639 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1630, props13_1631, props13_1632, props13_1633, props13_1634, props13_1635, props13_1636, props13_1637, props13_1638, props13_1639]

end SymPlGH.Paper.Census
