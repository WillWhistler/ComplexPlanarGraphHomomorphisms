module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_470 : (graphEndpointDecision (level13.getD 470 dflt) && connCheck (level13.getD 470 dflt) &&
    !graphPlanarDecision (level13.getD 470 dflt)) = true := by
  decide +kernel

theorem props13_471 : (graphEndpointDecision (level13.getD 471 dflt) && connCheck (level13.getD 471 dflt) &&
    !graphPlanarDecision (level13.getD 471 dflt)) = true := by
  decide +kernel

theorem props13_472 : (graphEndpointDecision (level13.getD 472 dflt) && connCheck (level13.getD 472 dflt) &&
    !graphPlanarDecision (level13.getD 472 dflt)) = true := by
  decide +kernel

theorem props13_473 : (graphEndpointDecision (level13.getD 473 dflt) && connCheck (level13.getD 473 dflt) &&
    !graphPlanarDecision (level13.getD 473 dflt)) = true := by
  decide +kernel

theorem props13_474 : (graphEndpointDecision (level13.getD 474 dflt) && connCheck (level13.getD 474 dflt) &&
    !graphPlanarDecision (level13.getD 474 dflt)) = true := by
  decide +kernel

theorem props13_475 : (graphEndpointDecision (level13.getD 475 dflt) && connCheck (level13.getD 475 dflt) &&
    !graphPlanarDecision (level13.getD 475 dflt)) = true := by
  decide +kernel

theorem props13_476 : (graphEndpointDecision (level13.getD 476 dflt) && connCheck (level13.getD 476 dflt) &&
    !graphPlanarDecision (level13.getD 476 dflt)) = true := by
  decide +kernel

theorem props13_477 : (graphEndpointDecision (level13.getD 477 dflt) && connCheck (level13.getD 477 dflt) &&
    !graphPlanarDecision (level13.getD 477 dflt)) = true := by
  decide +kernel

theorem props13_478 : (graphEndpointDecision (level13.getD 478 dflt) && connCheck (level13.getD 478 dflt) &&
    !graphPlanarDecision (level13.getD 478 dflt)) = true := by
  decide +kernel

theorem props13_479 : (graphEndpointDecision (level13.getD 479 dflt) && connCheck (level13.getD 479 dflt) &&
    !graphPlanarDecision (level13.getD 479 dflt)) = true := by
  decide +kernel

theorem props13_chunk47 : ∀ i ∈ List.range' 470 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 470 ∨ i = 471 ∨ i = 472 ∨ i = 473 ∨ i = 474 ∨ i = 475 ∨ i = 476 ∨ i = 477 ∨ i = 478 ∨ i = 479 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_470, props13_471, props13_472, props13_473, props13_474, props13_475, props13_476, props13_477, props13_478, props13_479]

end SymPlGH.Paper.Census
