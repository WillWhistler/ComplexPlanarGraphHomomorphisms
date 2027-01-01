module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_490 : (graphEndpointDecision (level13.getD 490 dflt) && connCheck (level13.getD 490 dflt) &&
    !graphPlanarDecision (level13.getD 490 dflt)) = true := by
  decide +kernel

theorem props13_491 : (graphEndpointDecision (level13.getD 491 dflt) && connCheck (level13.getD 491 dflt) &&
    !graphPlanarDecision (level13.getD 491 dflt)) = true := by
  decide +kernel

theorem props13_492 : (graphEndpointDecision (level13.getD 492 dflt) && connCheck (level13.getD 492 dflt) &&
    !graphPlanarDecision (level13.getD 492 dflt)) = true := by
  decide +kernel

theorem props13_493 : (graphEndpointDecision (level13.getD 493 dflt) && connCheck (level13.getD 493 dflt) &&
    !graphPlanarDecision (level13.getD 493 dflt)) = true := by
  decide +kernel

theorem props13_494 : (graphEndpointDecision (level13.getD 494 dflt) && connCheck (level13.getD 494 dflt) &&
    !graphPlanarDecision (level13.getD 494 dflt)) = true := by
  decide +kernel

theorem props13_495 : (graphEndpointDecision (level13.getD 495 dflt) && connCheck (level13.getD 495 dflt) &&
    !graphPlanarDecision (level13.getD 495 dflt)) = true := by
  decide +kernel

theorem props13_496 : (graphEndpointDecision (level13.getD 496 dflt) && connCheck (level13.getD 496 dflt) &&
    !graphPlanarDecision (level13.getD 496 dflt)) = true := by
  decide +kernel

theorem props13_497 : (graphEndpointDecision (level13.getD 497 dflt) && connCheck (level13.getD 497 dflt) &&
    !graphPlanarDecision (level13.getD 497 dflt)) = true := by
  decide +kernel

theorem props13_498 : (graphEndpointDecision (level13.getD 498 dflt) && connCheck (level13.getD 498 dflt) &&
    !graphPlanarDecision (level13.getD 498 dflt)) = true := by
  decide +kernel

theorem props13_499 : (graphEndpointDecision (level13.getD 499 dflt) && connCheck (level13.getD 499 dflt) &&
    !graphPlanarDecision (level13.getD 499 dflt)) = true := by
  decide +kernel

theorem props13_chunk49 : ∀ i ∈ List.range' 490 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 490 ∨ i = 491 ∨ i = 492 ∨ i = 493 ∨ i = 494 ∨ i = 495 ∨ i = 496 ∨ i = 497 ∨ i = 498 ∨ i = 499 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_490, props13_491, props13_492, props13_493, props13_494, props13_495, props13_496, props13_497, props13_498, props13_499]

end SymPlGH.Paper.Census
