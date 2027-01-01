module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2370 : (graphEndpointDecision (level13.getD 2370 dflt) && connCheck (level13.getD 2370 dflt) &&
    !graphPlanarDecision (level13.getD 2370 dflt)) = true := by
  decide +kernel

theorem props13_2371 : (graphEndpointDecision (level13.getD 2371 dflt) && connCheck (level13.getD 2371 dflt) &&
    !graphPlanarDecision (level13.getD 2371 dflt)) = true := by
  decide +kernel

theorem props13_2372 : (graphEndpointDecision (level13.getD 2372 dflt) && connCheck (level13.getD 2372 dflt) &&
    !graphPlanarDecision (level13.getD 2372 dflt)) = true := by
  decide +kernel

theorem props13_2373 : (graphEndpointDecision (level13.getD 2373 dflt) && connCheck (level13.getD 2373 dflt) &&
    !graphPlanarDecision (level13.getD 2373 dflt)) = true := by
  decide +kernel

theorem props13_2374 : (graphEndpointDecision (level13.getD 2374 dflt) && connCheck (level13.getD 2374 dflt) &&
    !graphPlanarDecision (level13.getD 2374 dflt)) = true := by
  decide +kernel

theorem props13_2375 : (graphEndpointDecision (level13.getD 2375 dflt) && connCheck (level13.getD 2375 dflt) &&
    !graphPlanarDecision (level13.getD 2375 dflt)) = true := by
  decide +kernel

theorem props13_2376 : (graphEndpointDecision (level13.getD 2376 dflt) && connCheck (level13.getD 2376 dflt) &&
    !graphPlanarDecision (level13.getD 2376 dflt)) = true := by
  decide +kernel

theorem props13_2377 : (graphEndpointDecision (level13.getD 2377 dflt) && connCheck (level13.getD 2377 dflt) &&
    !graphPlanarDecision (level13.getD 2377 dflt)) = true := by
  decide +kernel

theorem props13_2378 : (graphEndpointDecision (level13.getD 2378 dflt) && connCheck (level13.getD 2378 dflt) &&
    !graphPlanarDecision (level13.getD 2378 dflt)) = true := by
  decide +kernel

theorem props13_2379 : (graphEndpointDecision (level13.getD 2379 dflt) && connCheck (level13.getD 2379 dflt) &&
    !graphPlanarDecision (level13.getD 2379 dflt)) = true := by
  decide +kernel

theorem props13_chunk237 : ∀ i ∈ List.range' 2370 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2370 ∨ i = 2371 ∨ i = 2372 ∨ i = 2373 ∨ i = 2374 ∨ i = 2375 ∨ i = 2376 ∨ i = 2377 ∨ i = 2378 ∨ i = 2379 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2370, props13_2371, props13_2372, props13_2373, props13_2374, props13_2375, props13_2376, props13_2377, props13_2378, props13_2379]

end SymPlGH.Paper.Census
