module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1910 : (graphEndpointDecision (level13.getD 1910 dflt) && connCheck (level13.getD 1910 dflt) &&
    !graphPlanarDecision (level13.getD 1910 dflt)) = true := by
  decide +kernel

theorem props13_1911 : (graphEndpointDecision (level13.getD 1911 dflt) && connCheck (level13.getD 1911 dflt) &&
    !graphPlanarDecision (level13.getD 1911 dflt)) = true := by
  decide +kernel

theorem props13_1912 : (graphEndpointDecision (level13.getD 1912 dflt) && connCheck (level13.getD 1912 dflt) &&
    !graphPlanarDecision (level13.getD 1912 dflt)) = true := by
  decide +kernel

theorem props13_1913 : (graphEndpointDecision (level13.getD 1913 dflt) && connCheck (level13.getD 1913 dflt) &&
    !graphPlanarDecision (level13.getD 1913 dflt)) = true := by
  decide +kernel

theorem props13_1914 : (graphEndpointDecision (level13.getD 1914 dflt) && connCheck (level13.getD 1914 dflt) &&
    !graphPlanarDecision (level13.getD 1914 dflt)) = true := by
  decide +kernel

theorem props13_1915 : (graphEndpointDecision (level13.getD 1915 dflt) && connCheck (level13.getD 1915 dflt) &&
    !graphPlanarDecision (level13.getD 1915 dflt)) = true := by
  decide +kernel

theorem props13_1916 : (graphEndpointDecision (level13.getD 1916 dflt) && connCheck (level13.getD 1916 dflt) &&
    !graphPlanarDecision (level13.getD 1916 dflt)) = true := by
  decide +kernel

theorem props13_1917 : (graphEndpointDecision (level13.getD 1917 dflt) && connCheck (level13.getD 1917 dflt) &&
    !graphPlanarDecision (level13.getD 1917 dflt)) = true := by
  decide +kernel

theorem props13_1918 : (graphEndpointDecision (level13.getD 1918 dflt) && connCheck (level13.getD 1918 dflt) &&
    !graphPlanarDecision (level13.getD 1918 dflt)) = true := by
  decide +kernel

theorem props13_1919 : (graphEndpointDecision (level13.getD 1919 dflt) && connCheck (level13.getD 1919 dflt) &&
    !graphPlanarDecision (level13.getD 1919 dflt)) = true := by
  decide +kernel

theorem props13_chunk191 : ∀ i ∈ List.range' 1910 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1910 ∨ i = 1911 ∨ i = 1912 ∨ i = 1913 ∨ i = 1914 ∨ i = 1915 ∨ i = 1916 ∨ i = 1917 ∨ i = 1918 ∨ i = 1919 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1910, props13_1911, props13_1912, props13_1913, props13_1914, props13_1915, props13_1916, props13_1917, props13_1918, props13_1919]

end SymPlGH.Paper.Census
