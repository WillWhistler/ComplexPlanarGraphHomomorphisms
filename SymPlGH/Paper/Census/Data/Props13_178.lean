module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1780 : (graphEndpointDecision (level13.getD 1780 dflt) && connCheck (level13.getD 1780 dflt) &&
    !graphPlanarDecision (level13.getD 1780 dflt)) = true := by
  decide +kernel

theorem props13_1781 : (graphEndpointDecision (level13.getD 1781 dflt) && connCheck (level13.getD 1781 dflt) &&
    !graphPlanarDecision (level13.getD 1781 dflt)) = true := by
  decide +kernel

theorem props13_1782 : (graphEndpointDecision (level13.getD 1782 dflt) && connCheck (level13.getD 1782 dflt) &&
    !graphPlanarDecision (level13.getD 1782 dflt)) = true := by
  decide +kernel

theorem props13_1783 : (graphEndpointDecision (level13.getD 1783 dflt) && connCheck (level13.getD 1783 dflt) &&
    !graphPlanarDecision (level13.getD 1783 dflt)) = true := by
  decide +kernel

theorem props13_1784 : (graphEndpointDecision (level13.getD 1784 dflt) && connCheck (level13.getD 1784 dflt) &&
    !graphPlanarDecision (level13.getD 1784 dflt)) = true := by
  decide +kernel

theorem props13_1785 : (graphEndpointDecision (level13.getD 1785 dflt) && connCheck (level13.getD 1785 dflt) &&
    !graphPlanarDecision (level13.getD 1785 dflt)) = true := by
  decide +kernel

theorem props13_1786 : (graphEndpointDecision (level13.getD 1786 dflt) && connCheck (level13.getD 1786 dflt) &&
    !graphPlanarDecision (level13.getD 1786 dflt)) = true := by
  decide +kernel

theorem props13_1787 : (graphEndpointDecision (level13.getD 1787 dflt) && connCheck (level13.getD 1787 dflt) &&
    !graphPlanarDecision (level13.getD 1787 dflt)) = true := by
  decide +kernel

theorem props13_1788 : (graphEndpointDecision (level13.getD 1788 dflt) && connCheck (level13.getD 1788 dflt) &&
    !graphPlanarDecision (level13.getD 1788 dflt)) = true := by
  decide +kernel

theorem props13_1789 : (graphEndpointDecision (level13.getD 1789 dflt) && connCheck (level13.getD 1789 dflt) &&
    !graphPlanarDecision (level13.getD 1789 dflt)) = true := by
  decide +kernel

theorem props13_chunk178 : ∀ i ∈ List.range' 1780 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1780 ∨ i = 1781 ∨ i = 1782 ∨ i = 1783 ∨ i = 1784 ∨ i = 1785 ∨ i = 1786 ∨ i = 1787 ∨ i = 1788 ∨ i = 1789 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1780, props13_1781, props13_1782, props13_1783, props13_1784, props13_1785, props13_1786, props13_1787, props13_1788, props13_1789]

end SymPlGH.Paper.Census
