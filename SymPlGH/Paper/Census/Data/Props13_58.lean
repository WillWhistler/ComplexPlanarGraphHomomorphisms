module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_580 : (graphEndpointDecision (level13.getD 580 dflt) && connCheck (level13.getD 580 dflt) &&
    !graphPlanarDecision (level13.getD 580 dflt)) = true := by
  decide +kernel

theorem props13_581 : (graphEndpointDecision (level13.getD 581 dflt) && connCheck (level13.getD 581 dflt) &&
    !graphPlanarDecision (level13.getD 581 dflt)) = true := by
  decide +kernel

theorem props13_582 : (graphEndpointDecision (level13.getD 582 dflt) && connCheck (level13.getD 582 dflt) &&
    !graphPlanarDecision (level13.getD 582 dflt)) = true := by
  decide +kernel

theorem props13_583 : (graphEndpointDecision (level13.getD 583 dflt) && connCheck (level13.getD 583 dflt) &&
    !graphPlanarDecision (level13.getD 583 dflt)) = true := by
  decide +kernel

theorem props13_584 : (graphEndpointDecision (level13.getD 584 dflt) && connCheck (level13.getD 584 dflt) &&
    !graphPlanarDecision (level13.getD 584 dflt)) = true := by
  decide +kernel

theorem props13_585 : (graphEndpointDecision (level13.getD 585 dflt) && connCheck (level13.getD 585 dflt) &&
    !graphPlanarDecision (level13.getD 585 dflt)) = true := by
  decide +kernel

theorem props13_586 : (graphEndpointDecision (level13.getD 586 dflt) && connCheck (level13.getD 586 dflt) &&
    !graphPlanarDecision (level13.getD 586 dflt)) = true := by
  decide +kernel

theorem props13_587 : (graphEndpointDecision (level13.getD 587 dflt) && connCheck (level13.getD 587 dflt) &&
    !graphPlanarDecision (level13.getD 587 dflt)) = true := by
  decide +kernel

theorem props13_588 : (graphEndpointDecision (level13.getD 588 dflt) && connCheck (level13.getD 588 dflt) &&
    !graphPlanarDecision (level13.getD 588 dflt)) = true := by
  decide +kernel

theorem props13_589 : (graphEndpointDecision (level13.getD 589 dflt) && connCheck (level13.getD 589 dflt) &&
    !graphPlanarDecision (level13.getD 589 dflt)) = true := by
  decide +kernel

theorem props13_chunk58 : ∀ i ∈ List.range' 580 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 580 ∨ i = 581 ∨ i = 582 ∨ i = 583 ∨ i = 584 ∨ i = 585 ∨ i = 586 ∨ i = 587 ∨ i = 588 ∨ i = 589 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_580, props13_581, props13_582, props13_583, props13_584, props13_585, props13_586, props13_587, props13_588, props13_589]

end SymPlGH.Paper.Census
