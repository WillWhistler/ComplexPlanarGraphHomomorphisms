module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1680 : (graphEndpointDecision (level13.getD 1680 dflt) && connCheck (level13.getD 1680 dflt) &&
    !graphPlanarDecision (level13.getD 1680 dflt)) = true := by
  decide +kernel

theorem props13_1681 : (graphEndpointDecision (level13.getD 1681 dflt) && connCheck (level13.getD 1681 dflt) &&
    !graphPlanarDecision (level13.getD 1681 dflt)) = true := by
  decide +kernel

theorem props13_1682 : (graphEndpointDecision (level13.getD 1682 dflt) && connCheck (level13.getD 1682 dflt) &&
    !graphPlanarDecision (level13.getD 1682 dflt)) = true := by
  decide +kernel

theorem props13_1683 : (graphEndpointDecision (level13.getD 1683 dflt) && connCheck (level13.getD 1683 dflt) &&
    !graphPlanarDecision (level13.getD 1683 dflt)) = true := by
  decide +kernel

theorem props13_1684 : (graphEndpointDecision (level13.getD 1684 dflt) && connCheck (level13.getD 1684 dflt) &&
    !graphPlanarDecision (level13.getD 1684 dflt)) = true := by
  decide +kernel

theorem props13_1685 : (graphEndpointDecision (level13.getD 1685 dflt) && connCheck (level13.getD 1685 dflt) &&
    !graphPlanarDecision (level13.getD 1685 dflt)) = true := by
  decide +kernel

theorem props13_1686 : (graphEndpointDecision (level13.getD 1686 dflt) && connCheck (level13.getD 1686 dflt) &&
    !graphPlanarDecision (level13.getD 1686 dflt)) = true := by
  decide +kernel

theorem props13_1687 : (graphEndpointDecision (level13.getD 1687 dflt) && connCheck (level13.getD 1687 dflt) &&
    !graphPlanarDecision (level13.getD 1687 dflt)) = true := by
  decide +kernel

theorem props13_1688 : (graphEndpointDecision (level13.getD 1688 dflt) && connCheck (level13.getD 1688 dflt) &&
    !graphPlanarDecision (level13.getD 1688 dflt)) = true := by
  decide +kernel

theorem props13_1689 : (graphEndpointDecision (level13.getD 1689 dflt) && connCheck (level13.getD 1689 dflt) &&
    !graphPlanarDecision (level13.getD 1689 dflt)) = true := by
  decide +kernel

theorem props13_chunk168 : ∀ i ∈ List.range' 1680 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1680 ∨ i = 1681 ∨ i = 1682 ∨ i = 1683 ∨ i = 1684 ∨ i = 1685 ∨ i = 1686 ∨ i = 1687 ∨ i = 1688 ∨ i = 1689 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1680, props13_1681, props13_1682, props13_1683, props13_1684, props13_1685, props13_1686, props13_1687, props13_1688, props13_1689]

end SymPlGH.Paper.Census
