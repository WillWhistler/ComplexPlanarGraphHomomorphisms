module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1940 : (graphEndpointDecision (level13.getD 1940 dflt) && connCheck (level13.getD 1940 dflt) &&
    !graphPlanarDecision (level13.getD 1940 dflt)) = true := by
  decide +kernel

theorem props13_1941 : (graphEndpointDecision (level13.getD 1941 dflt) && connCheck (level13.getD 1941 dflt) &&
    !graphPlanarDecision (level13.getD 1941 dflt)) = true := by
  decide +kernel

theorem props13_1942 : (graphEndpointDecision (level13.getD 1942 dflt) && connCheck (level13.getD 1942 dflt) &&
    !graphPlanarDecision (level13.getD 1942 dflt)) = true := by
  decide +kernel

theorem props13_1943 : (graphEndpointDecision (level13.getD 1943 dflt) && connCheck (level13.getD 1943 dflt) &&
    !graphPlanarDecision (level13.getD 1943 dflt)) = true := by
  decide +kernel

theorem props13_1944 : (graphEndpointDecision (level13.getD 1944 dflt) && connCheck (level13.getD 1944 dflt) &&
    !graphPlanarDecision (level13.getD 1944 dflt)) = true := by
  decide +kernel

theorem props13_1945 : (graphEndpointDecision (level13.getD 1945 dflt) && connCheck (level13.getD 1945 dflt) &&
    !graphPlanarDecision (level13.getD 1945 dflt)) = true := by
  decide +kernel

theorem props13_1946 : (graphEndpointDecision (level13.getD 1946 dflt) && connCheck (level13.getD 1946 dflt) &&
    !graphPlanarDecision (level13.getD 1946 dflt)) = true := by
  decide +kernel

theorem props13_1947 : (graphEndpointDecision (level13.getD 1947 dflt) && connCheck (level13.getD 1947 dflt) &&
    !graphPlanarDecision (level13.getD 1947 dflt)) = true := by
  decide +kernel

theorem props13_1948 : (graphEndpointDecision (level13.getD 1948 dflt) && connCheck (level13.getD 1948 dflt) &&
    !graphPlanarDecision (level13.getD 1948 dflt)) = true := by
  decide +kernel

theorem props13_1949 : (graphEndpointDecision (level13.getD 1949 dflt) && connCheck (level13.getD 1949 dflt) &&
    !graphPlanarDecision (level13.getD 1949 dflt)) = true := by
  decide +kernel

theorem props13_chunk194 : ∀ i ∈ List.range' 1940 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1940 ∨ i = 1941 ∨ i = 1942 ∨ i = 1943 ∨ i = 1944 ∨ i = 1945 ∨ i = 1946 ∨ i = 1947 ∨ i = 1948 ∨ i = 1949 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1940, props13_1941, props13_1942, props13_1943, props13_1944, props13_1945, props13_1946, props13_1947, props13_1948, props13_1949]

end SymPlGH.Paper.Census
