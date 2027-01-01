module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1920 : (graphEndpointDecision (level13.getD 1920 dflt) && connCheck (level13.getD 1920 dflt) &&
    !graphPlanarDecision (level13.getD 1920 dflt)) = true := by
  decide +kernel

theorem props13_1921 : (graphEndpointDecision (level13.getD 1921 dflt) && connCheck (level13.getD 1921 dflt) &&
    !graphPlanarDecision (level13.getD 1921 dflt)) = true := by
  decide +kernel

theorem props13_1922 : (graphEndpointDecision (level13.getD 1922 dflt) && connCheck (level13.getD 1922 dflt) &&
    !graphPlanarDecision (level13.getD 1922 dflt)) = true := by
  decide +kernel

theorem props13_1923 : (graphEndpointDecision (level13.getD 1923 dflt) && connCheck (level13.getD 1923 dflt) &&
    !graphPlanarDecision (level13.getD 1923 dflt)) = true := by
  decide +kernel

theorem props13_1924 : (graphEndpointDecision (level13.getD 1924 dflt) && connCheck (level13.getD 1924 dflt) &&
    !graphPlanarDecision (level13.getD 1924 dflt)) = true := by
  decide +kernel

theorem props13_1925 : (graphEndpointDecision (level13.getD 1925 dflt) && connCheck (level13.getD 1925 dflt) &&
    !graphPlanarDecision (level13.getD 1925 dflt)) = true := by
  decide +kernel

theorem props13_1926 : (graphEndpointDecision (level13.getD 1926 dflt) && connCheck (level13.getD 1926 dflt) &&
    !graphPlanarDecision (level13.getD 1926 dflt)) = true := by
  decide +kernel

theorem props13_1927 : (graphEndpointDecision (level13.getD 1927 dflt) && connCheck (level13.getD 1927 dflt) &&
    !graphPlanarDecision (level13.getD 1927 dflt)) = true := by
  decide +kernel

theorem props13_1928 : (graphEndpointDecision (level13.getD 1928 dflt) && connCheck (level13.getD 1928 dflt) &&
    !graphPlanarDecision (level13.getD 1928 dflt)) = true := by
  decide +kernel

theorem props13_1929 : (graphEndpointDecision (level13.getD 1929 dflt) && connCheck (level13.getD 1929 dflt) &&
    !graphPlanarDecision (level13.getD 1929 dflt)) = true := by
  decide +kernel

theorem props13_chunk192 : ∀ i ∈ List.range' 1920 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1920 ∨ i = 1921 ∨ i = 1922 ∨ i = 1923 ∨ i = 1924 ∨ i = 1925 ∨ i = 1926 ∨ i = 1927 ∨ i = 1928 ∨ i = 1929 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1920, props13_1921, props13_1922, props13_1923, props13_1924, props13_1925, props13_1926, props13_1927, props13_1928, props13_1929]

end SymPlGH.Paper.Census
