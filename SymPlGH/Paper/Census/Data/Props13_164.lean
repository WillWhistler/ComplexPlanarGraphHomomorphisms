module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1640 : (graphEndpointDecision (level13.getD 1640 dflt) && connCheck (level13.getD 1640 dflt) &&
    !graphPlanarDecision (level13.getD 1640 dflt)) = true := by
  decide +kernel

theorem props13_1641 : (graphEndpointDecision (level13.getD 1641 dflt) && connCheck (level13.getD 1641 dflt) &&
    !graphPlanarDecision (level13.getD 1641 dflt)) = true := by
  decide +kernel

theorem props13_1642 : (graphEndpointDecision (level13.getD 1642 dflt) && connCheck (level13.getD 1642 dflt) &&
    !graphPlanarDecision (level13.getD 1642 dflt)) = true := by
  decide +kernel

theorem props13_1643 : (graphEndpointDecision (level13.getD 1643 dflt) && connCheck (level13.getD 1643 dflt) &&
    !graphPlanarDecision (level13.getD 1643 dflt)) = true := by
  decide +kernel

theorem props13_1644 : (graphEndpointDecision (level13.getD 1644 dflt) && connCheck (level13.getD 1644 dflt) &&
    !graphPlanarDecision (level13.getD 1644 dflt)) = true := by
  decide +kernel

theorem props13_1645 : (graphEndpointDecision (level13.getD 1645 dflt) && connCheck (level13.getD 1645 dflt) &&
    !graphPlanarDecision (level13.getD 1645 dflt)) = true := by
  decide +kernel

theorem props13_1646 : (graphEndpointDecision (level13.getD 1646 dflt) && connCheck (level13.getD 1646 dflt) &&
    !graphPlanarDecision (level13.getD 1646 dflt)) = true := by
  decide +kernel

theorem props13_1647 : (graphEndpointDecision (level13.getD 1647 dflt) && connCheck (level13.getD 1647 dflt) &&
    !graphPlanarDecision (level13.getD 1647 dflt)) = true := by
  decide +kernel

theorem props13_1648 : (graphEndpointDecision (level13.getD 1648 dflt) && connCheck (level13.getD 1648 dflt) &&
    !graphPlanarDecision (level13.getD 1648 dflt)) = true := by
  decide +kernel

theorem props13_1649 : (graphEndpointDecision (level13.getD 1649 dflt) && connCheck (level13.getD 1649 dflt) &&
    !graphPlanarDecision (level13.getD 1649 dflt)) = true := by
  decide +kernel

theorem props13_chunk164 : ∀ i ∈ List.range' 1640 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1640 ∨ i = 1641 ∨ i = 1642 ∨ i = 1643 ∨ i = 1644 ∨ i = 1645 ∨ i = 1646 ∨ i = 1647 ∨ i = 1648 ∨ i = 1649 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1640, props13_1641, props13_1642, props13_1643, props13_1644, props13_1645, props13_1646, props13_1647, props13_1648, props13_1649]

end SymPlGH.Paper.Census
