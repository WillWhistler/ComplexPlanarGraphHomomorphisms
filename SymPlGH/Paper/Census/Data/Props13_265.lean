module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2650 : (graphEndpointDecision (level13.getD 2650 dflt) && connCheck (level13.getD 2650 dflt) &&
    !graphPlanarDecision (level13.getD 2650 dflt)) = true := by
  decide +kernel

theorem props13_2651 : (graphEndpointDecision (level13.getD 2651 dflt) && connCheck (level13.getD 2651 dflt) &&
    !graphPlanarDecision (level13.getD 2651 dflt)) = true := by
  decide +kernel

theorem props13_2652 : (graphEndpointDecision (level13.getD 2652 dflt) && connCheck (level13.getD 2652 dflt) &&
    !graphPlanarDecision (level13.getD 2652 dflt)) = true := by
  decide +kernel

theorem props13_2653 : (graphEndpointDecision (level13.getD 2653 dflt) && connCheck (level13.getD 2653 dflt) &&
    !graphPlanarDecision (level13.getD 2653 dflt)) = true := by
  decide +kernel

theorem props13_2654 : (graphEndpointDecision (level13.getD 2654 dflt) && connCheck (level13.getD 2654 dflt) &&
    !graphPlanarDecision (level13.getD 2654 dflt)) = true := by
  decide +kernel

theorem props13_2655 : (graphEndpointDecision (level13.getD 2655 dflt) && connCheck (level13.getD 2655 dflt) &&
    !graphPlanarDecision (level13.getD 2655 dflt)) = true := by
  decide +kernel

theorem props13_2656 : (graphEndpointDecision (level13.getD 2656 dflt) && connCheck (level13.getD 2656 dflt) &&
    !graphPlanarDecision (level13.getD 2656 dflt)) = true := by
  decide +kernel

theorem props13_2657 : (graphEndpointDecision (level13.getD 2657 dflt) && connCheck (level13.getD 2657 dflt) &&
    !graphPlanarDecision (level13.getD 2657 dflt)) = true := by
  decide +kernel

theorem props13_2658 : (graphEndpointDecision (level13.getD 2658 dflt) && connCheck (level13.getD 2658 dflt) &&
    !graphPlanarDecision (level13.getD 2658 dflt)) = true := by
  decide +kernel

theorem props13_2659 : (graphEndpointDecision (level13.getD 2659 dflt) && connCheck (level13.getD 2659 dflt) &&
    !graphPlanarDecision (level13.getD 2659 dflt)) = true := by
  decide +kernel

theorem props13_chunk265 : ∀ i ∈ List.range' 2650 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2650 ∨ i = 2651 ∨ i = 2652 ∨ i = 2653 ∨ i = 2654 ∨ i = 2655 ∨ i = 2656 ∨ i = 2657 ∨ i = 2658 ∨ i = 2659 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2650, props13_2651, props13_2652, props13_2653, props13_2654, props13_2655, props13_2656, props13_2657, props13_2658, props13_2659]

end SymPlGH.Paper.Census
