module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1700 : (graphEndpointDecision (level13.getD 1700 dflt) && connCheck (level13.getD 1700 dflt) &&
    !graphPlanarDecision (level13.getD 1700 dflt)) = true := by
  decide +kernel

theorem props13_1701 : (graphEndpointDecision (level13.getD 1701 dflt) && connCheck (level13.getD 1701 dflt) &&
    !graphPlanarDecision (level13.getD 1701 dflt)) = true := by
  decide +kernel

theorem props13_1702 : (graphEndpointDecision (level13.getD 1702 dflt) && connCheck (level13.getD 1702 dflt) &&
    !graphPlanarDecision (level13.getD 1702 dflt)) = true := by
  decide +kernel

theorem props13_1703 : (graphEndpointDecision (level13.getD 1703 dflt) && connCheck (level13.getD 1703 dflt) &&
    !graphPlanarDecision (level13.getD 1703 dflt)) = true := by
  decide +kernel

theorem props13_1704 : (graphEndpointDecision (level13.getD 1704 dflt) && connCheck (level13.getD 1704 dflt) &&
    !graphPlanarDecision (level13.getD 1704 dflt)) = true := by
  decide +kernel

theorem props13_1705 : (graphEndpointDecision (level13.getD 1705 dflt) && connCheck (level13.getD 1705 dflt) &&
    !graphPlanarDecision (level13.getD 1705 dflt)) = true := by
  decide +kernel

theorem props13_1706 : (graphEndpointDecision (level13.getD 1706 dflt) && connCheck (level13.getD 1706 dflt) &&
    !graphPlanarDecision (level13.getD 1706 dflt)) = true := by
  decide +kernel

theorem props13_1707 : (graphEndpointDecision (level13.getD 1707 dflt) && connCheck (level13.getD 1707 dflt) &&
    !graphPlanarDecision (level13.getD 1707 dflt)) = true := by
  decide +kernel

theorem props13_1708 : (graphEndpointDecision (level13.getD 1708 dflt) && connCheck (level13.getD 1708 dflt) &&
    !graphPlanarDecision (level13.getD 1708 dflt)) = true := by
  decide +kernel

theorem props13_1709 : (graphEndpointDecision (level13.getD 1709 dflt) && connCheck (level13.getD 1709 dflt) &&
    !graphPlanarDecision (level13.getD 1709 dflt)) = true := by
  decide +kernel

theorem props13_chunk170 : ∀ i ∈ List.range' 1700 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1700 ∨ i = 1701 ∨ i = 1702 ∨ i = 1703 ∨ i = 1704 ∨ i = 1705 ∨ i = 1706 ∨ i = 1707 ∨ i = 1708 ∨ i = 1709 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1700, props13_1701, props13_1702, props13_1703, props13_1704, props13_1705, props13_1706, props13_1707, props13_1708, props13_1709]

end SymPlGH.Paper.Census
