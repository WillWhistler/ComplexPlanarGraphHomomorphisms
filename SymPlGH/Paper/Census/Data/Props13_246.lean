module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2460 : (graphEndpointDecision (level13.getD 2460 dflt) && connCheck (level13.getD 2460 dflt) &&
    !graphPlanarDecision (level13.getD 2460 dflt)) = true := by
  decide +kernel

theorem props13_2461 : (graphEndpointDecision (level13.getD 2461 dflt) && connCheck (level13.getD 2461 dflt) &&
    !graphPlanarDecision (level13.getD 2461 dflt)) = true := by
  decide +kernel

theorem props13_2462 : (graphEndpointDecision (level13.getD 2462 dflt) && connCheck (level13.getD 2462 dflt) &&
    !graphPlanarDecision (level13.getD 2462 dflt)) = true := by
  decide +kernel

theorem props13_2463 : (graphEndpointDecision (level13.getD 2463 dflt) && connCheck (level13.getD 2463 dflt) &&
    !graphPlanarDecision (level13.getD 2463 dflt)) = true := by
  decide +kernel

theorem props13_2464 : (graphEndpointDecision (level13.getD 2464 dflt) && connCheck (level13.getD 2464 dflt) &&
    !graphPlanarDecision (level13.getD 2464 dflt)) = true := by
  decide +kernel

theorem props13_2465 : (graphEndpointDecision (level13.getD 2465 dflt) && connCheck (level13.getD 2465 dflt) &&
    !graphPlanarDecision (level13.getD 2465 dflt)) = true := by
  decide +kernel

theorem props13_2466 : (graphEndpointDecision (level13.getD 2466 dflt) && connCheck (level13.getD 2466 dflt) &&
    !graphPlanarDecision (level13.getD 2466 dflt)) = true := by
  decide +kernel

theorem props13_2467 : (graphEndpointDecision (level13.getD 2467 dflt) && connCheck (level13.getD 2467 dflt) &&
    !graphPlanarDecision (level13.getD 2467 dflt)) = true := by
  decide +kernel

theorem props13_2468 : (graphEndpointDecision (level13.getD 2468 dflt) && connCheck (level13.getD 2468 dflt) &&
    !graphPlanarDecision (level13.getD 2468 dflt)) = true := by
  decide +kernel

theorem props13_2469 : (graphEndpointDecision (level13.getD 2469 dflt) && connCheck (level13.getD 2469 dflt) &&
    !graphPlanarDecision (level13.getD 2469 dflt)) = true := by
  decide +kernel

theorem props13_chunk246 : ∀ i ∈ List.range' 2460 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2460 ∨ i = 2461 ∨ i = 2462 ∨ i = 2463 ∨ i = 2464 ∨ i = 2465 ∨ i = 2466 ∨ i = 2467 ∨ i = 2468 ∨ i = 2469 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2460, props13_2461, props13_2462, props13_2463, props13_2464, props13_2465, props13_2466, props13_2467, props13_2468, props13_2469]

end SymPlGH.Paper.Census
