module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1930 : (graphEndpointDecision (level13.getD 1930 dflt) && connCheck (level13.getD 1930 dflt) &&
    !graphPlanarDecision (level13.getD 1930 dflt)) = true := by
  decide +kernel

theorem props13_1931 : (graphEndpointDecision (level13.getD 1931 dflt) && connCheck (level13.getD 1931 dflt) &&
    !graphPlanarDecision (level13.getD 1931 dflt)) = true := by
  decide +kernel

theorem props13_1932 : (graphEndpointDecision (level13.getD 1932 dflt) && connCheck (level13.getD 1932 dflt) &&
    !graphPlanarDecision (level13.getD 1932 dflt)) = true := by
  decide +kernel

theorem props13_1933 : (graphEndpointDecision (level13.getD 1933 dflt) && connCheck (level13.getD 1933 dflt) &&
    !graphPlanarDecision (level13.getD 1933 dflt)) = true := by
  decide +kernel

theorem props13_1934 : (graphEndpointDecision (level13.getD 1934 dflt) && connCheck (level13.getD 1934 dflt) &&
    !graphPlanarDecision (level13.getD 1934 dflt)) = true := by
  decide +kernel

theorem props13_1935 : (graphEndpointDecision (level13.getD 1935 dflt) && connCheck (level13.getD 1935 dflt) &&
    !graphPlanarDecision (level13.getD 1935 dflt)) = true := by
  decide +kernel

theorem props13_1936 : (graphEndpointDecision (level13.getD 1936 dflt) && connCheck (level13.getD 1936 dflt) &&
    !graphPlanarDecision (level13.getD 1936 dflt)) = true := by
  decide +kernel

theorem props13_1937 : (graphEndpointDecision (level13.getD 1937 dflt) && connCheck (level13.getD 1937 dflt) &&
    !graphPlanarDecision (level13.getD 1937 dflt)) = true := by
  decide +kernel

theorem props13_1938 : (graphEndpointDecision (level13.getD 1938 dflt) && connCheck (level13.getD 1938 dflt) &&
    !graphPlanarDecision (level13.getD 1938 dflt)) = true := by
  decide +kernel

theorem props13_1939 : (graphEndpointDecision (level13.getD 1939 dflt) && connCheck (level13.getD 1939 dflt) &&
    !graphPlanarDecision (level13.getD 1939 dflt)) = true := by
  decide +kernel

theorem props13_chunk193 : ∀ i ∈ List.range' 1930 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1930 ∨ i = 1931 ∨ i = 1932 ∨ i = 1933 ∨ i = 1934 ∨ i = 1935 ∨ i = 1936 ∨ i = 1937 ∨ i = 1938 ∨ i = 1939 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1930, props13_1931, props13_1932, props13_1933, props13_1934, props13_1935, props13_1936, props13_1937, props13_1938, props13_1939]

end SymPlGH.Paper.Census
