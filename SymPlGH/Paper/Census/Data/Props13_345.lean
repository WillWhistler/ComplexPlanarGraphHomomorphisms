module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3450 : (graphEndpointDecision (level13.getD 3450 dflt) && connCheck (level13.getD 3450 dflt) &&
    !graphPlanarDecision (level13.getD 3450 dflt)) = true := by
  decide +kernel

theorem props13_3451 : (graphEndpointDecision (level13.getD 3451 dflt) && connCheck (level13.getD 3451 dflt) &&
    !graphPlanarDecision (level13.getD 3451 dflt)) = true := by
  decide +kernel

theorem props13_3452 : (graphEndpointDecision (level13.getD 3452 dflt) && connCheck (level13.getD 3452 dflt) &&
    !graphPlanarDecision (level13.getD 3452 dflt)) = true := by
  decide +kernel

theorem props13_3453 : (graphEndpointDecision (level13.getD 3453 dflt) && connCheck (level13.getD 3453 dflt) &&
    !graphPlanarDecision (level13.getD 3453 dflt)) = true := by
  decide +kernel

theorem props13_3454 : (graphEndpointDecision (level13.getD 3454 dflt) && connCheck (level13.getD 3454 dflt) &&
    !graphPlanarDecision (level13.getD 3454 dflt)) = true := by
  decide +kernel

theorem props13_3455 : (graphEndpointDecision (level13.getD 3455 dflt) && connCheck (level13.getD 3455 dflt) &&
    !graphPlanarDecision (level13.getD 3455 dflt)) = true := by
  decide +kernel

theorem props13_3456 : (graphEndpointDecision (level13.getD 3456 dflt) && connCheck (level13.getD 3456 dflt) &&
    !graphPlanarDecision (level13.getD 3456 dflt)) = true := by
  decide +kernel

theorem props13_3457 : (graphEndpointDecision (level13.getD 3457 dflt) && connCheck (level13.getD 3457 dflt) &&
    !graphPlanarDecision (level13.getD 3457 dflt)) = true := by
  decide +kernel

theorem props13_3458 : (graphEndpointDecision (level13.getD 3458 dflt) && connCheck (level13.getD 3458 dflt) &&
    !graphPlanarDecision (level13.getD 3458 dflt)) = true := by
  decide +kernel

theorem props13_3459 : (graphEndpointDecision (level13.getD 3459 dflt) && connCheck (level13.getD 3459 dflt) &&
    !graphPlanarDecision (level13.getD 3459 dflt)) = true := by
  decide +kernel

theorem props13_chunk345 : ∀ i ∈ List.range' 3450 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3450 ∨ i = 3451 ∨ i = 3452 ∨ i = 3453 ∨ i = 3454 ∨ i = 3455 ∨ i = 3456 ∨ i = 3457 ∨ i = 3458 ∨ i = 3459 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3450, props13_3451, props13_3452, props13_3453, props13_3454, props13_3455, props13_3456, props13_3457, props13_3458, props13_3459]

end SymPlGH.Paper.Census
