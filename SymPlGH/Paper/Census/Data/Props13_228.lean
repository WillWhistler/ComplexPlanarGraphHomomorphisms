module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2280 : (graphEndpointDecision (level13.getD 2280 dflt) && connCheck (level13.getD 2280 dflt) &&
    !graphPlanarDecision (level13.getD 2280 dflt)) = true := by
  decide +kernel

theorem props13_2281 : (graphEndpointDecision (level13.getD 2281 dflt) && connCheck (level13.getD 2281 dflt) &&
    !graphPlanarDecision (level13.getD 2281 dflt)) = true := by
  decide +kernel

theorem props13_2282 : (graphEndpointDecision (level13.getD 2282 dflt) && connCheck (level13.getD 2282 dflt) &&
    !graphPlanarDecision (level13.getD 2282 dflt)) = true := by
  decide +kernel

theorem props13_2283 : (graphEndpointDecision (level13.getD 2283 dflt) && connCheck (level13.getD 2283 dflt) &&
    !graphPlanarDecision (level13.getD 2283 dflt)) = true := by
  decide +kernel

theorem props13_2284 : (graphEndpointDecision (level13.getD 2284 dflt) && connCheck (level13.getD 2284 dflt) &&
    !graphPlanarDecision (level13.getD 2284 dflt)) = true := by
  decide +kernel

theorem props13_2285 : (graphEndpointDecision (level13.getD 2285 dflt) && connCheck (level13.getD 2285 dflt) &&
    !graphPlanarDecision (level13.getD 2285 dflt)) = true := by
  decide +kernel

theorem props13_2286 : (graphEndpointDecision (level13.getD 2286 dflt) && connCheck (level13.getD 2286 dflt) &&
    !graphPlanarDecision (level13.getD 2286 dflt)) = true := by
  decide +kernel

theorem props13_2287 : (graphEndpointDecision (level13.getD 2287 dflt) && connCheck (level13.getD 2287 dflt) &&
    !graphPlanarDecision (level13.getD 2287 dflt)) = true := by
  decide +kernel

theorem props13_2288 : (graphEndpointDecision (level13.getD 2288 dflt) && connCheck (level13.getD 2288 dflt) &&
    !graphPlanarDecision (level13.getD 2288 dflt)) = true := by
  decide +kernel

theorem props13_2289 : (graphEndpointDecision (level13.getD 2289 dflt) && connCheck (level13.getD 2289 dflt) &&
    !graphPlanarDecision (level13.getD 2289 dflt)) = true := by
  decide +kernel

theorem props13_chunk228 : ∀ i ∈ List.range' 2280 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2280 ∨ i = 2281 ∨ i = 2282 ∨ i = 2283 ∨ i = 2284 ∨ i = 2285 ∨ i = 2286 ∨ i = 2287 ∨ i = 2288 ∨ i = 2289 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2280, props13_2281, props13_2282, props13_2283, props13_2284, props13_2285, props13_2286, props13_2287, props13_2288, props13_2289]

end SymPlGH.Paper.Census
