module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1950 : (graphEndpointDecision (level13.getD 1950 dflt) && connCheck (level13.getD 1950 dflt) &&
    !graphPlanarDecision (level13.getD 1950 dflt)) = true := by
  decide +kernel

theorem props13_1951 : (graphEndpointDecision (level13.getD 1951 dflt) && connCheck (level13.getD 1951 dflt) &&
    !graphPlanarDecision (level13.getD 1951 dflt)) = true := by
  decide +kernel

theorem props13_1952 : (graphEndpointDecision (level13.getD 1952 dflt) && connCheck (level13.getD 1952 dflt) &&
    !graphPlanarDecision (level13.getD 1952 dflt)) = true := by
  decide +kernel

theorem props13_1953 : (graphEndpointDecision (level13.getD 1953 dflt) && connCheck (level13.getD 1953 dflt) &&
    !graphPlanarDecision (level13.getD 1953 dflt)) = true := by
  decide +kernel

theorem props13_1954 : (graphEndpointDecision (level13.getD 1954 dflt) && connCheck (level13.getD 1954 dflt) &&
    !graphPlanarDecision (level13.getD 1954 dflt)) = true := by
  decide +kernel

theorem props13_1955 : (graphEndpointDecision (level13.getD 1955 dflt) && connCheck (level13.getD 1955 dflt) &&
    !graphPlanarDecision (level13.getD 1955 dflt)) = true := by
  decide +kernel

theorem props13_1956 : (graphEndpointDecision (level13.getD 1956 dflt) && connCheck (level13.getD 1956 dflt) &&
    !graphPlanarDecision (level13.getD 1956 dflt)) = true := by
  decide +kernel

theorem props13_1957 : (graphEndpointDecision (level13.getD 1957 dflt) && connCheck (level13.getD 1957 dflt) &&
    !graphPlanarDecision (level13.getD 1957 dflt)) = true := by
  decide +kernel

theorem props13_1958 : (graphEndpointDecision (level13.getD 1958 dflt) && connCheck (level13.getD 1958 dflt) &&
    !graphPlanarDecision (level13.getD 1958 dflt)) = true := by
  decide +kernel

theorem props13_1959 : (graphEndpointDecision (level13.getD 1959 dflt) && connCheck (level13.getD 1959 dflt) &&
    !graphPlanarDecision (level13.getD 1959 dflt)) = true := by
  decide +kernel

theorem props13_chunk195 : ∀ i ∈ List.range' 1950 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1950 ∨ i = 1951 ∨ i = 1952 ∨ i = 1953 ∨ i = 1954 ∨ i = 1955 ∨ i = 1956 ∨ i = 1957 ∨ i = 1958 ∨ i = 1959 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1950, props13_1951, props13_1952, props13_1953, props13_1954, props13_1955, props13_1956, props13_1957, props13_1958, props13_1959]

end SymPlGH.Paper.Census
