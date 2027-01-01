module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2350 : (graphEndpointDecision (level13.getD 2350 dflt) && connCheck (level13.getD 2350 dflt) &&
    !graphPlanarDecision (level13.getD 2350 dflt)) = true := by
  decide +kernel

theorem props13_2351 : (graphEndpointDecision (level13.getD 2351 dflt) && connCheck (level13.getD 2351 dflt) &&
    !graphPlanarDecision (level13.getD 2351 dflt)) = true := by
  decide +kernel

theorem props13_2352 : (graphEndpointDecision (level13.getD 2352 dflt) && connCheck (level13.getD 2352 dflt) &&
    !graphPlanarDecision (level13.getD 2352 dflt)) = true := by
  decide +kernel

theorem props13_2353 : (graphEndpointDecision (level13.getD 2353 dflt) && connCheck (level13.getD 2353 dflt) &&
    !graphPlanarDecision (level13.getD 2353 dflt)) = true := by
  decide +kernel

theorem props13_2354 : (graphEndpointDecision (level13.getD 2354 dflt) && connCheck (level13.getD 2354 dflt) &&
    !graphPlanarDecision (level13.getD 2354 dflt)) = true := by
  decide +kernel

theorem props13_2355 : (graphEndpointDecision (level13.getD 2355 dflt) && connCheck (level13.getD 2355 dflt) &&
    !graphPlanarDecision (level13.getD 2355 dflt)) = true := by
  decide +kernel

theorem props13_2356 : (graphEndpointDecision (level13.getD 2356 dflt) && connCheck (level13.getD 2356 dflt) &&
    !graphPlanarDecision (level13.getD 2356 dflt)) = true := by
  decide +kernel

theorem props13_2357 : (graphEndpointDecision (level13.getD 2357 dflt) && connCheck (level13.getD 2357 dflt) &&
    !graphPlanarDecision (level13.getD 2357 dflt)) = true := by
  decide +kernel

theorem props13_2358 : (graphEndpointDecision (level13.getD 2358 dflt) && connCheck (level13.getD 2358 dflt) &&
    !graphPlanarDecision (level13.getD 2358 dflt)) = true := by
  decide +kernel

theorem props13_2359 : (graphEndpointDecision (level13.getD 2359 dflt) && connCheck (level13.getD 2359 dflt) &&
    !graphPlanarDecision (level13.getD 2359 dflt)) = true := by
  decide +kernel

theorem props13_chunk235 : ∀ i ∈ List.range' 2350 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2350 ∨ i = 2351 ∨ i = 2352 ∨ i = 2353 ∨ i = 2354 ∨ i = 2355 ∨ i = 2356 ∨ i = 2357 ∨ i = 2358 ∨ i = 2359 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2350, props13_2351, props13_2352, props13_2353, props13_2354, props13_2355, props13_2356, props13_2357, props13_2358, props13_2359]

end SymPlGH.Paper.Census
