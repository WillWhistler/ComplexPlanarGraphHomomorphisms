module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2570 : (graphEndpointDecision (level13.getD 2570 dflt) && connCheck (level13.getD 2570 dflt) &&
    !graphPlanarDecision (level13.getD 2570 dflt)) = true := by
  decide +kernel

theorem props13_2571 : (graphEndpointDecision (level13.getD 2571 dflt) && connCheck (level13.getD 2571 dflt) &&
    !graphPlanarDecision (level13.getD 2571 dflt)) = true := by
  decide +kernel

theorem props13_2572 : (graphEndpointDecision (level13.getD 2572 dflt) && connCheck (level13.getD 2572 dflt) &&
    !graphPlanarDecision (level13.getD 2572 dflt)) = true := by
  decide +kernel

theorem props13_2573 : (graphEndpointDecision (level13.getD 2573 dflt) && connCheck (level13.getD 2573 dflt) &&
    !graphPlanarDecision (level13.getD 2573 dflt)) = true := by
  decide +kernel

theorem props13_2574 : (graphEndpointDecision (level13.getD 2574 dflt) && connCheck (level13.getD 2574 dflt) &&
    !graphPlanarDecision (level13.getD 2574 dflt)) = true := by
  decide +kernel

theorem props13_2575 : (graphEndpointDecision (level13.getD 2575 dflt) && connCheck (level13.getD 2575 dflt) &&
    !graphPlanarDecision (level13.getD 2575 dflt)) = true := by
  decide +kernel

theorem props13_2576 : (graphEndpointDecision (level13.getD 2576 dflt) && connCheck (level13.getD 2576 dflt) &&
    !graphPlanarDecision (level13.getD 2576 dflt)) = true := by
  decide +kernel

theorem props13_2577 : (graphEndpointDecision (level13.getD 2577 dflt) && connCheck (level13.getD 2577 dflt) &&
    !graphPlanarDecision (level13.getD 2577 dflt)) = true := by
  decide +kernel

theorem props13_2578 : (graphEndpointDecision (level13.getD 2578 dflt) && connCheck (level13.getD 2578 dflt) &&
    !graphPlanarDecision (level13.getD 2578 dflt)) = true := by
  decide +kernel

theorem props13_2579 : (graphEndpointDecision (level13.getD 2579 dflt) && connCheck (level13.getD 2579 dflt) &&
    !graphPlanarDecision (level13.getD 2579 dflt)) = true := by
  decide +kernel

theorem props13_chunk257 : ∀ i ∈ List.range' 2570 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2570 ∨ i = 2571 ∨ i = 2572 ∨ i = 2573 ∨ i = 2574 ∨ i = 2575 ∨ i = 2576 ∨ i = 2577 ∨ i = 2578 ∨ i = 2579 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2570, props13_2571, props13_2572, props13_2573, props13_2574, props13_2575, props13_2576, props13_2577, props13_2578, props13_2579]

end SymPlGH.Paper.Census
