module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1810 : (graphEndpointDecision (level13.getD 1810 dflt) && connCheck (level13.getD 1810 dflt) &&
    !graphPlanarDecision (level13.getD 1810 dflt)) = true := by
  decide +kernel

theorem props13_1811 : (graphEndpointDecision (level13.getD 1811 dflt) && connCheck (level13.getD 1811 dflt) &&
    !graphPlanarDecision (level13.getD 1811 dflt)) = true := by
  decide +kernel

theorem props13_1812 : (graphEndpointDecision (level13.getD 1812 dflt) && connCheck (level13.getD 1812 dflt) &&
    !graphPlanarDecision (level13.getD 1812 dflt)) = true := by
  decide +kernel

theorem props13_1813 : (graphEndpointDecision (level13.getD 1813 dflt) && connCheck (level13.getD 1813 dflt) &&
    !graphPlanarDecision (level13.getD 1813 dflt)) = true := by
  decide +kernel

theorem props13_1814 : (graphEndpointDecision (level13.getD 1814 dflt) && connCheck (level13.getD 1814 dflt) &&
    !graphPlanarDecision (level13.getD 1814 dflt)) = true := by
  decide +kernel

theorem props13_1815 : (graphEndpointDecision (level13.getD 1815 dflt) && connCheck (level13.getD 1815 dflt) &&
    !graphPlanarDecision (level13.getD 1815 dflt)) = true := by
  decide +kernel

theorem props13_1816 : (graphEndpointDecision (level13.getD 1816 dflt) && connCheck (level13.getD 1816 dflt) &&
    !graphPlanarDecision (level13.getD 1816 dflt)) = true := by
  decide +kernel

theorem props13_1817 : (graphEndpointDecision (level13.getD 1817 dflt) && connCheck (level13.getD 1817 dflt) &&
    !graphPlanarDecision (level13.getD 1817 dflt)) = true := by
  decide +kernel

theorem props13_1818 : (graphEndpointDecision (level13.getD 1818 dflt) && connCheck (level13.getD 1818 dflt) &&
    !graphPlanarDecision (level13.getD 1818 dflt)) = true := by
  decide +kernel

theorem props13_1819 : (graphEndpointDecision (level13.getD 1819 dflt) && connCheck (level13.getD 1819 dflt) &&
    !graphPlanarDecision (level13.getD 1819 dflt)) = true := by
  decide +kernel

theorem props13_chunk181 : ∀ i ∈ List.range' 1810 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1810 ∨ i = 1811 ∨ i = 1812 ∨ i = 1813 ∨ i = 1814 ∨ i = 1815 ∨ i = 1816 ∨ i = 1817 ∨ i = 1818 ∨ i = 1819 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1810, props13_1811, props13_1812, props13_1813, props13_1814, props13_1815, props13_1816, props13_1817, props13_1818, props13_1819]

end SymPlGH.Paper.Census
