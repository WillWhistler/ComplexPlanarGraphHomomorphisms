module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_450 : (graphEndpointDecision (level13.getD 450 dflt) && connCheck (level13.getD 450 dflt) &&
    !graphPlanarDecision (level13.getD 450 dflt)) = true := by
  decide +kernel

theorem props13_451 : (graphEndpointDecision (level13.getD 451 dflt) && connCheck (level13.getD 451 dflt) &&
    !graphPlanarDecision (level13.getD 451 dflt)) = true := by
  decide +kernel

theorem props13_452 : (graphEndpointDecision (level13.getD 452 dflt) && connCheck (level13.getD 452 dflt) &&
    !graphPlanarDecision (level13.getD 452 dflt)) = true := by
  decide +kernel

theorem props13_453 : (graphEndpointDecision (level13.getD 453 dflt) && connCheck (level13.getD 453 dflt) &&
    !graphPlanarDecision (level13.getD 453 dflt)) = true := by
  decide +kernel

theorem props13_454 : (graphEndpointDecision (level13.getD 454 dflt) && connCheck (level13.getD 454 dflt) &&
    !graphPlanarDecision (level13.getD 454 dflt)) = true := by
  decide +kernel

theorem props13_455 : (graphEndpointDecision (level13.getD 455 dflt) && connCheck (level13.getD 455 dflt) &&
    !graphPlanarDecision (level13.getD 455 dflt)) = true := by
  decide +kernel

theorem props13_456 : (graphEndpointDecision (level13.getD 456 dflt) && connCheck (level13.getD 456 dflt) &&
    !graphPlanarDecision (level13.getD 456 dflt)) = true := by
  decide +kernel

theorem props13_457 : (graphEndpointDecision (level13.getD 457 dflt) && connCheck (level13.getD 457 dflt) &&
    !graphPlanarDecision (level13.getD 457 dflt)) = true := by
  decide +kernel

theorem props13_458 : (graphEndpointDecision (level13.getD 458 dflt) && connCheck (level13.getD 458 dflt) &&
    !graphPlanarDecision (level13.getD 458 dflt)) = true := by
  decide +kernel

theorem props13_459 : (graphEndpointDecision (level13.getD 459 dflt) && connCheck (level13.getD 459 dflt) &&
    !graphPlanarDecision (level13.getD 459 dflt)) = true := by
  decide +kernel

theorem props13_chunk45 : ∀ i ∈ List.range' 450 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 450 ∨ i = 451 ∨ i = 452 ∨ i = 453 ∨ i = 454 ∨ i = 455 ∨ i = 456 ∨ i = 457 ∨ i = 458 ∨ i = 459 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_450, props13_451, props13_452, props13_453, props13_454, props13_455, props13_456, props13_457, props13_458, props13_459]

end SymPlGH.Paper.Census
