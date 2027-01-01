module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2080 : (graphEndpointDecision (level13.getD 2080 dflt) && connCheck (level13.getD 2080 dflt) &&
    !graphPlanarDecision (level13.getD 2080 dflt)) = true := by
  decide +kernel

theorem props13_2081 : (graphEndpointDecision (level13.getD 2081 dflt) && connCheck (level13.getD 2081 dflt) &&
    !graphPlanarDecision (level13.getD 2081 dflt)) = true := by
  decide +kernel

theorem props13_2082 : (graphEndpointDecision (level13.getD 2082 dflt) && connCheck (level13.getD 2082 dflt) &&
    !graphPlanarDecision (level13.getD 2082 dflt)) = true := by
  decide +kernel

theorem props13_2083 : (graphEndpointDecision (level13.getD 2083 dflt) && connCheck (level13.getD 2083 dflt) &&
    !graphPlanarDecision (level13.getD 2083 dflt)) = true := by
  decide +kernel

theorem props13_2084 : (graphEndpointDecision (level13.getD 2084 dflt) && connCheck (level13.getD 2084 dflt) &&
    !graphPlanarDecision (level13.getD 2084 dflt)) = true := by
  decide +kernel

theorem props13_2085 : (graphEndpointDecision (level13.getD 2085 dflt) && connCheck (level13.getD 2085 dflt) &&
    !graphPlanarDecision (level13.getD 2085 dflt)) = true := by
  decide +kernel

theorem props13_2086 : (graphEndpointDecision (level13.getD 2086 dflt) && connCheck (level13.getD 2086 dflt) &&
    !graphPlanarDecision (level13.getD 2086 dflt)) = true := by
  decide +kernel

theorem props13_2087 : (graphEndpointDecision (level13.getD 2087 dflt) && connCheck (level13.getD 2087 dflt) &&
    !graphPlanarDecision (level13.getD 2087 dflt)) = true := by
  decide +kernel

theorem props13_2088 : (graphEndpointDecision (level13.getD 2088 dflt) && connCheck (level13.getD 2088 dflt) &&
    !graphPlanarDecision (level13.getD 2088 dflt)) = true := by
  decide +kernel

theorem props13_2089 : (graphEndpointDecision (level13.getD 2089 dflt) && connCheck (level13.getD 2089 dflt) &&
    !graphPlanarDecision (level13.getD 2089 dflt)) = true := by
  decide +kernel

theorem props13_chunk208 : ∀ i ∈ List.range' 2080 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2080 ∨ i = 2081 ∨ i = 2082 ∨ i = 2083 ∨ i = 2084 ∨ i = 2085 ∨ i = 2086 ∨ i = 2087 ∨ i = 2088 ∨ i = 2089 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2080, props13_2081, props13_2082, props13_2083, props13_2084, props13_2085, props13_2086, props13_2087, props13_2088, props13_2089]

end SymPlGH.Paper.Census
