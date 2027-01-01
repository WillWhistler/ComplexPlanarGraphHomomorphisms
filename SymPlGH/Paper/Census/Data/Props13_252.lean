module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2520 : (graphEndpointDecision (level13.getD 2520 dflt) && connCheck (level13.getD 2520 dflt) &&
    !graphPlanarDecision (level13.getD 2520 dflt)) = true := by
  decide +kernel

theorem props13_2521 : (graphEndpointDecision (level13.getD 2521 dflt) && connCheck (level13.getD 2521 dflt) &&
    !graphPlanarDecision (level13.getD 2521 dflt)) = true := by
  decide +kernel

theorem props13_2522 : (graphEndpointDecision (level13.getD 2522 dflt) && connCheck (level13.getD 2522 dflt) &&
    !graphPlanarDecision (level13.getD 2522 dflt)) = true := by
  decide +kernel

theorem props13_2523 : (graphEndpointDecision (level13.getD 2523 dflt) && connCheck (level13.getD 2523 dflt) &&
    !graphPlanarDecision (level13.getD 2523 dflt)) = true := by
  decide +kernel

theorem props13_2524 : (graphEndpointDecision (level13.getD 2524 dflt) && connCheck (level13.getD 2524 dflt) &&
    !graphPlanarDecision (level13.getD 2524 dflt)) = true := by
  decide +kernel

theorem props13_2525 : (graphEndpointDecision (level13.getD 2525 dflt) && connCheck (level13.getD 2525 dflt) &&
    !graphPlanarDecision (level13.getD 2525 dflt)) = true := by
  decide +kernel

theorem props13_2526 : (graphEndpointDecision (level13.getD 2526 dflt) && connCheck (level13.getD 2526 dflt) &&
    !graphPlanarDecision (level13.getD 2526 dflt)) = true := by
  decide +kernel

theorem props13_2527 : (graphEndpointDecision (level13.getD 2527 dflt) && connCheck (level13.getD 2527 dflt) &&
    !graphPlanarDecision (level13.getD 2527 dflt)) = true := by
  decide +kernel

theorem props13_2528 : (graphEndpointDecision (level13.getD 2528 dflt) && connCheck (level13.getD 2528 dflt) &&
    !graphPlanarDecision (level13.getD 2528 dflt)) = true := by
  decide +kernel

theorem props13_2529 : (graphEndpointDecision (level13.getD 2529 dflt) && connCheck (level13.getD 2529 dflt) &&
    !graphPlanarDecision (level13.getD 2529 dflt)) = true := by
  decide +kernel

theorem props13_chunk252 : ∀ i ∈ List.range' 2520 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2520 ∨ i = 2521 ∨ i = 2522 ∨ i = 2523 ∨ i = 2524 ∨ i = 2525 ∨ i = 2526 ∨ i = 2527 ∨ i = 2528 ∨ i = 2529 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2520, props13_2521, props13_2522, props13_2523, props13_2524, props13_2525, props13_2526, props13_2527, props13_2528, props13_2529]

end SymPlGH.Paper.Census
