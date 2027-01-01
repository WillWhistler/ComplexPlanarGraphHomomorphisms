module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1900 : (graphEndpointDecision (level13.getD 1900 dflt) && connCheck (level13.getD 1900 dflt) &&
    !graphPlanarDecision (level13.getD 1900 dflt)) = true := by
  decide +kernel

theorem props13_1901 : (graphEndpointDecision (level13.getD 1901 dflt) && connCheck (level13.getD 1901 dflt) &&
    !graphPlanarDecision (level13.getD 1901 dflt)) = true := by
  decide +kernel

theorem props13_1902 : (graphEndpointDecision (level13.getD 1902 dflt) && connCheck (level13.getD 1902 dflt) &&
    !graphPlanarDecision (level13.getD 1902 dflt)) = true := by
  decide +kernel

theorem props13_1903 : (graphEndpointDecision (level13.getD 1903 dflt) && connCheck (level13.getD 1903 dflt) &&
    !graphPlanarDecision (level13.getD 1903 dflt)) = true := by
  decide +kernel

theorem props13_1904 : (graphEndpointDecision (level13.getD 1904 dflt) && connCheck (level13.getD 1904 dflt) &&
    !graphPlanarDecision (level13.getD 1904 dflt)) = true := by
  decide +kernel

theorem props13_1905 : (graphEndpointDecision (level13.getD 1905 dflt) && connCheck (level13.getD 1905 dflt) &&
    !graphPlanarDecision (level13.getD 1905 dflt)) = true := by
  decide +kernel

theorem props13_1906 : (graphEndpointDecision (level13.getD 1906 dflt) && connCheck (level13.getD 1906 dflt) &&
    !graphPlanarDecision (level13.getD 1906 dflt)) = true := by
  decide +kernel

theorem props13_1907 : (graphEndpointDecision (level13.getD 1907 dflt) && connCheck (level13.getD 1907 dflt) &&
    !graphPlanarDecision (level13.getD 1907 dflt)) = true := by
  decide +kernel

theorem props13_1908 : (graphEndpointDecision (level13.getD 1908 dflt) && connCheck (level13.getD 1908 dflt) &&
    !graphPlanarDecision (level13.getD 1908 dflt)) = true := by
  decide +kernel

theorem props13_1909 : (graphEndpointDecision (level13.getD 1909 dflt) && connCheck (level13.getD 1909 dflt) &&
    !graphPlanarDecision (level13.getD 1909 dflt)) = true := by
  decide +kernel

theorem props13_chunk190 : ∀ i ∈ List.range' 1900 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1900 ∨ i = 1901 ∨ i = 1902 ∨ i = 1903 ∨ i = 1904 ∨ i = 1905 ∨ i = 1906 ∨ i = 1907 ∨ i = 1908 ∨ i = 1909 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1900, props13_1901, props13_1902, props13_1903, props13_1904, props13_1905, props13_1906, props13_1907, props13_1908, props13_1909]

end SymPlGH.Paper.Census
