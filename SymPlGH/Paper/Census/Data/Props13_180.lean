module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1800 : (graphEndpointDecision (level13.getD 1800 dflt) && connCheck (level13.getD 1800 dflt) &&
    !graphPlanarDecision (level13.getD 1800 dflt)) = true := by
  decide +kernel

theorem props13_1801 : (graphEndpointDecision (level13.getD 1801 dflt) && connCheck (level13.getD 1801 dflt) &&
    !graphPlanarDecision (level13.getD 1801 dflt)) = true := by
  decide +kernel

theorem props13_1802 : (graphEndpointDecision (level13.getD 1802 dflt) && connCheck (level13.getD 1802 dflt) &&
    !graphPlanarDecision (level13.getD 1802 dflt)) = true := by
  decide +kernel

theorem props13_1803 : (graphEndpointDecision (level13.getD 1803 dflt) && connCheck (level13.getD 1803 dflt) &&
    !graphPlanarDecision (level13.getD 1803 dflt)) = true := by
  decide +kernel

theorem props13_1804 : (graphEndpointDecision (level13.getD 1804 dflt) && connCheck (level13.getD 1804 dflt) &&
    !graphPlanarDecision (level13.getD 1804 dflt)) = true := by
  decide +kernel

theorem props13_1805 : (graphEndpointDecision (level13.getD 1805 dflt) && connCheck (level13.getD 1805 dflt) &&
    !graphPlanarDecision (level13.getD 1805 dflt)) = true := by
  decide +kernel

theorem props13_1806 : (graphEndpointDecision (level13.getD 1806 dflt) && connCheck (level13.getD 1806 dflt) &&
    !graphPlanarDecision (level13.getD 1806 dflt)) = true := by
  decide +kernel

theorem props13_1807 : (graphEndpointDecision (level13.getD 1807 dflt) && connCheck (level13.getD 1807 dflt) &&
    !graphPlanarDecision (level13.getD 1807 dflt)) = true := by
  decide +kernel

theorem props13_1808 : (graphEndpointDecision (level13.getD 1808 dflt) && connCheck (level13.getD 1808 dflt) &&
    !graphPlanarDecision (level13.getD 1808 dflt)) = true := by
  decide +kernel

theorem props13_1809 : (graphEndpointDecision (level13.getD 1809 dflt) && connCheck (level13.getD 1809 dflt) &&
    !graphPlanarDecision (level13.getD 1809 dflt)) = true := by
  decide +kernel

theorem props13_chunk180 : ∀ i ∈ List.range' 1800 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1800 ∨ i = 1801 ∨ i = 1802 ∨ i = 1803 ∨ i = 1804 ∨ i = 1805 ∨ i = 1806 ∨ i = 1807 ∨ i = 1808 ∨ i = 1809 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1800, props13_1801, props13_1802, props13_1803, props13_1804, props13_1805, props13_1806, props13_1807, props13_1808, props13_1809]

end SymPlGH.Paper.Census
