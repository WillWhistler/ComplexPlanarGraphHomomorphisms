module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1790 : (graphEndpointDecision (level13.getD 1790 dflt) && connCheck (level13.getD 1790 dflt) &&
    !graphPlanarDecision (level13.getD 1790 dflt)) = true := by
  decide +kernel

theorem props13_1791 : (graphEndpointDecision (level13.getD 1791 dflt) && connCheck (level13.getD 1791 dflt) &&
    !graphPlanarDecision (level13.getD 1791 dflt)) = true := by
  decide +kernel

theorem props13_1792 : (graphEndpointDecision (level13.getD 1792 dflt) && connCheck (level13.getD 1792 dflt) &&
    !graphPlanarDecision (level13.getD 1792 dflt)) = true := by
  decide +kernel

theorem props13_1793 : (graphEndpointDecision (level13.getD 1793 dflt) && connCheck (level13.getD 1793 dflt) &&
    !graphPlanarDecision (level13.getD 1793 dflt)) = true := by
  decide +kernel

theorem props13_1794 : (graphEndpointDecision (level13.getD 1794 dflt) && connCheck (level13.getD 1794 dflt) &&
    !graphPlanarDecision (level13.getD 1794 dflt)) = true := by
  decide +kernel

theorem props13_1795 : (graphEndpointDecision (level13.getD 1795 dflt) && connCheck (level13.getD 1795 dflt) &&
    !graphPlanarDecision (level13.getD 1795 dflt)) = true := by
  decide +kernel

theorem props13_1796 : (graphEndpointDecision (level13.getD 1796 dflt) && connCheck (level13.getD 1796 dflt) &&
    !graphPlanarDecision (level13.getD 1796 dflt)) = true := by
  decide +kernel

theorem props13_1797 : (graphEndpointDecision (level13.getD 1797 dflt) && connCheck (level13.getD 1797 dflt) &&
    !graphPlanarDecision (level13.getD 1797 dflt)) = true := by
  decide +kernel

theorem props13_1798 : (graphEndpointDecision (level13.getD 1798 dflt) && connCheck (level13.getD 1798 dflt) &&
    !graphPlanarDecision (level13.getD 1798 dflt)) = true := by
  decide +kernel

theorem props13_1799 : (graphEndpointDecision (level13.getD 1799 dflt) && connCheck (level13.getD 1799 dflt) &&
    !graphPlanarDecision (level13.getD 1799 dflt)) = true := by
  decide +kernel

theorem props13_chunk179 : ∀ i ∈ List.range' 1790 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1790 ∨ i = 1791 ∨ i = 1792 ∨ i = 1793 ∨ i = 1794 ∨ i = 1795 ∨ i = 1796 ∨ i = 1797 ∨ i = 1798 ∨ i = 1799 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1790, props13_1791, props13_1792, props13_1793, props13_1794, props13_1795, props13_1796, props13_1797, props13_1798, props13_1799]

end SymPlGH.Paper.Census
