module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2490 : (graphEndpointDecision (level13.getD 2490 dflt) && connCheck (level13.getD 2490 dflt) &&
    !graphPlanarDecision (level13.getD 2490 dflt)) = true := by
  decide +kernel

theorem props13_2491 : (graphEndpointDecision (level13.getD 2491 dflt) && connCheck (level13.getD 2491 dflt) &&
    !graphPlanarDecision (level13.getD 2491 dflt)) = true := by
  decide +kernel

theorem props13_2492 : (graphEndpointDecision (level13.getD 2492 dflt) && connCheck (level13.getD 2492 dflt) &&
    !graphPlanarDecision (level13.getD 2492 dflt)) = true := by
  decide +kernel

theorem props13_2493 : (graphEndpointDecision (level13.getD 2493 dflt) && connCheck (level13.getD 2493 dflt) &&
    !graphPlanarDecision (level13.getD 2493 dflt)) = true := by
  decide +kernel

theorem props13_2494 : (graphEndpointDecision (level13.getD 2494 dflt) && connCheck (level13.getD 2494 dflt) &&
    !graphPlanarDecision (level13.getD 2494 dflt)) = true := by
  decide +kernel

theorem props13_2495 : (graphEndpointDecision (level13.getD 2495 dflt) && connCheck (level13.getD 2495 dflt) &&
    !graphPlanarDecision (level13.getD 2495 dflt)) = true := by
  decide +kernel

theorem props13_2496 : (graphEndpointDecision (level13.getD 2496 dflt) && connCheck (level13.getD 2496 dflt) &&
    !graphPlanarDecision (level13.getD 2496 dflt)) = true := by
  decide +kernel

theorem props13_2497 : (graphEndpointDecision (level13.getD 2497 dflt) && connCheck (level13.getD 2497 dflt) &&
    !graphPlanarDecision (level13.getD 2497 dflt)) = true := by
  decide +kernel

theorem props13_2498 : (graphEndpointDecision (level13.getD 2498 dflt) && connCheck (level13.getD 2498 dflt) &&
    !graphPlanarDecision (level13.getD 2498 dflt)) = true := by
  decide +kernel

theorem props13_2499 : (graphEndpointDecision (level13.getD 2499 dflt) && connCheck (level13.getD 2499 dflt) &&
    !graphPlanarDecision (level13.getD 2499 dflt)) = true := by
  decide +kernel

theorem props13_chunk249 : ∀ i ∈ List.range' 2490 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2490 ∨ i = 2491 ∨ i = 2492 ∨ i = 2493 ∨ i = 2494 ∨ i = 2495 ∨ i = 2496 ∨ i = 2497 ∨ i = 2498 ∨ i = 2499 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2490, props13_2491, props13_2492, props13_2493, props13_2494, props13_2495, props13_2496, props13_2497, props13_2498, props13_2499]

end SymPlGH.Paper.Census
