module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2580 : (graphEndpointDecision (level13.getD 2580 dflt) && connCheck (level13.getD 2580 dflt) &&
    !graphPlanarDecision (level13.getD 2580 dflt)) = true := by
  decide +kernel

theorem props13_2581 : (graphEndpointDecision (level13.getD 2581 dflt) && connCheck (level13.getD 2581 dflt) &&
    !graphPlanarDecision (level13.getD 2581 dflt)) = true := by
  decide +kernel

theorem props13_2582 : (graphEndpointDecision (level13.getD 2582 dflt) && connCheck (level13.getD 2582 dflt) &&
    !graphPlanarDecision (level13.getD 2582 dflt)) = true := by
  decide +kernel

theorem props13_2583 : (graphEndpointDecision (level13.getD 2583 dflt) && connCheck (level13.getD 2583 dflt) &&
    !graphPlanarDecision (level13.getD 2583 dflt)) = true := by
  decide +kernel

theorem props13_2584 : (graphEndpointDecision (level13.getD 2584 dflt) && connCheck (level13.getD 2584 dflt) &&
    !graphPlanarDecision (level13.getD 2584 dflt)) = true := by
  decide +kernel

theorem props13_2585 : (graphEndpointDecision (level13.getD 2585 dflt) && connCheck (level13.getD 2585 dflt) &&
    !graphPlanarDecision (level13.getD 2585 dflt)) = true := by
  decide +kernel

theorem props13_2586 : (graphEndpointDecision (level13.getD 2586 dflt) && connCheck (level13.getD 2586 dflt) &&
    !graphPlanarDecision (level13.getD 2586 dflt)) = true := by
  decide +kernel

theorem props13_2587 : (graphEndpointDecision (level13.getD 2587 dflt) && connCheck (level13.getD 2587 dflt) &&
    !graphPlanarDecision (level13.getD 2587 dflt)) = true := by
  decide +kernel

theorem props13_2588 : (graphEndpointDecision (level13.getD 2588 dflt) && connCheck (level13.getD 2588 dflt) &&
    !graphPlanarDecision (level13.getD 2588 dflt)) = true := by
  decide +kernel

theorem props13_2589 : (graphEndpointDecision (level13.getD 2589 dflt) && connCheck (level13.getD 2589 dflt) &&
    !graphPlanarDecision (level13.getD 2589 dflt)) = true := by
  decide +kernel

theorem props13_chunk258 : ∀ i ∈ List.range' 2580 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2580 ∨ i = 2581 ∨ i = 2582 ∨ i = 2583 ∨ i = 2584 ∨ i = 2585 ∨ i = 2586 ∨ i = 2587 ∨ i = 2588 ∨ i = 2589 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2580, props13_2581, props13_2582, props13_2583, props13_2584, props13_2585, props13_2586, props13_2587, props13_2588, props13_2589]

end SymPlGH.Paper.Census
