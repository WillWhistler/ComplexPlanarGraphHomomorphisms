module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2590 : (graphEndpointDecision (level13.getD 2590 dflt) && connCheck (level13.getD 2590 dflt) &&
    !graphPlanarDecision (level13.getD 2590 dflt)) = true := by
  decide +kernel

theorem props13_2591 : (graphEndpointDecision (level13.getD 2591 dflt) && connCheck (level13.getD 2591 dflt) &&
    !graphPlanarDecision (level13.getD 2591 dflt)) = true := by
  decide +kernel

theorem props13_2592 : (graphEndpointDecision (level13.getD 2592 dflt) && connCheck (level13.getD 2592 dflt) &&
    !graphPlanarDecision (level13.getD 2592 dflt)) = true := by
  decide +kernel

theorem props13_2593 : (graphEndpointDecision (level13.getD 2593 dflt) && connCheck (level13.getD 2593 dflt) &&
    !graphPlanarDecision (level13.getD 2593 dflt)) = true := by
  decide +kernel

theorem props13_2594 : (graphEndpointDecision (level13.getD 2594 dflt) && connCheck (level13.getD 2594 dflt) &&
    !graphPlanarDecision (level13.getD 2594 dflt)) = true := by
  decide +kernel

theorem props13_2595 : (graphEndpointDecision (level13.getD 2595 dflt) && connCheck (level13.getD 2595 dflt) &&
    !graphPlanarDecision (level13.getD 2595 dflt)) = true := by
  decide +kernel

theorem props13_2596 : (graphEndpointDecision (level13.getD 2596 dflt) && connCheck (level13.getD 2596 dflt) &&
    !graphPlanarDecision (level13.getD 2596 dflt)) = true := by
  decide +kernel

theorem props13_2597 : (graphEndpointDecision (level13.getD 2597 dflt) && connCheck (level13.getD 2597 dflt) &&
    !graphPlanarDecision (level13.getD 2597 dflt)) = true := by
  decide +kernel

theorem props13_2598 : (graphEndpointDecision (level13.getD 2598 dflt) && connCheck (level13.getD 2598 dflt) &&
    !graphPlanarDecision (level13.getD 2598 dflt)) = true := by
  decide +kernel

theorem props13_2599 : (graphEndpointDecision (level13.getD 2599 dflt) && connCheck (level13.getD 2599 dflt) &&
    !graphPlanarDecision (level13.getD 2599 dflt)) = true := by
  decide +kernel

theorem props13_chunk259 : ∀ i ∈ List.range' 2590 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2590 ∨ i = 2591 ∨ i = 2592 ∨ i = 2593 ∨ i = 2594 ∨ i = 2595 ∨ i = 2596 ∨ i = 2597 ∨ i = 2598 ∨ i = 2599 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2590, props13_2591, props13_2592, props13_2593, props13_2594, props13_2595, props13_2596, props13_2597, props13_2598, props13_2599]

end SymPlGH.Paper.Census
