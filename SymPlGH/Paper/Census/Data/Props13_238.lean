module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2380 : (graphEndpointDecision (level13.getD 2380 dflt) && connCheck (level13.getD 2380 dflt) &&
    !graphPlanarDecision (level13.getD 2380 dflt)) = true := by
  decide +kernel

theorem props13_2381 : (graphEndpointDecision (level13.getD 2381 dflt) && connCheck (level13.getD 2381 dflt) &&
    !graphPlanarDecision (level13.getD 2381 dflt)) = true := by
  decide +kernel

theorem props13_2382 : (graphEndpointDecision (level13.getD 2382 dflt) && connCheck (level13.getD 2382 dflt) &&
    !graphPlanarDecision (level13.getD 2382 dflt)) = true := by
  decide +kernel

theorem props13_2383 : (graphEndpointDecision (level13.getD 2383 dflt) && connCheck (level13.getD 2383 dflt) &&
    !graphPlanarDecision (level13.getD 2383 dflt)) = true := by
  decide +kernel

theorem props13_2384 : (graphEndpointDecision (level13.getD 2384 dflt) && connCheck (level13.getD 2384 dflt) &&
    !graphPlanarDecision (level13.getD 2384 dflt)) = true := by
  decide +kernel

theorem props13_2385 : (graphEndpointDecision (level13.getD 2385 dflt) && connCheck (level13.getD 2385 dflt) &&
    !graphPlanarDecision (level13.getD 2385 dflt)) = true := by
  decide +kernel

theorem props13_2386 : (graphEndpointDecision (level13.getD 2386 dflt) && connCheck (level13.getD 2386 dflt) &&
    !graphPlanarDecision (level13.getD 2386 dflt)) = true := by
  decide +kernel

theorem props13_2387 : (graphEndpointDecision (level13.getD 2387 dflt) && connCheck (level13.getD 2387 dflt) &&
    !graphPlanarDecision (level13.getD 2387 dflt)) = true := by
  decide +kernel

theorem props13_2388 : (graphEndpointDecision (level13.getD 2388 dflt) && connCheck (level13.getD 2388 dflt) &&
    !graphPlanarDecision (level13.getD 2388 dflt)) = true := by
  decide +kernel

theorem props13_2389 : (graphEndpointDecision (level13.getD 2389 dflt) && connCheck (level13.getD 2389 dflt) &&
    !graphPlanarDecision (level13.getD 2389 dflt)) = true := by
  decide +kernel

theorem props13_chunk238 : ∀ i ∈ List.range' 2380 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2380 ∨ i = 2381 ∨ i = 2382 ∨ i = 2383 ∨ i = 2384 ∨ i = 2385 ∨ i = 2386 ∨ i = 2387 ∨ i = 2388 ∨ i = 2389 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2380, props13_2381, props13_2382, props13_2383, props13_2384, props13_2385, props13_2386, props13_2387, props13_2388, props13_2389]

end SymPlGH.Paper.Census
