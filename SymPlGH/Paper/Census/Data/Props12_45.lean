module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props12_450 : (graphEndpointDecision (level12.getD 450 dflt) && connCheck (level12.getD 450 dflt) &&
    !graphPlanarDecision (level12.getD 450 dflt)) = true := by
  decide +kernel

theorem props12_451 : (graphEndpointDecision (level12.getD 451 dflt) && connCheck (level12.getD 451 dflt) &&
    !graphPlanarDecision (level12.getD 451 dflt)) = true := by
  decide +kernel

theorem props12_452 : (graphEndpointDecision (level12.getD 452 dflt) && connCheck (level12.getD 452 dflt) &&
    !graphPlanarDecision (level12.getD 452 dflt)) = true := by
  decide +kernel

theorem props12_453 : (graphEndpointDecision (level12.getD 453 dflt) && connCheck (level12.getD 453 dflt) &&
    !graphPlanarDecision (level12.getD 453 dflt)) = true := by
  decide +kernel

theorem props12_454 : (graphEndpointDecision (level12.getD 454 dflt) && connCheck (level12.getD 454 dflt) &&
    !graphPlanarDecision (level12.getD 454 dflt)) = true := by
  decide +kernel

theorem props12_455 : (graphEndpointDecision (level12.getD 455 dflt) && connCheck (level12.getD 455 dflt) &&
    !graphPlanarDecision (level12.getD 455 dflt)) = true := by
  decide +kernel

theorem props12_456 : (graphEndpointDecision (level12.getD 456 dflt) && connCheck (level12.getD 456 dflt) &&
    !graphPlanarDecision (level12.getD 456 dflt)) = true := by
  decide +kernel

theorem props12_457 : (graphEndpointDecision (level12.getD 457 dflt) && connCheck (level12.getD 457 dflt) &&
    !graphPlanarDecision (level12.getD 457 dflt)) = true := by
  decide +kernel

theorem props12_458 : (graphEndpointDecision (level12.getD 458 dflt) && connCheck (level12.getD 458 dflt) &&
    !graphPlanarDecision (level12.getD 458 dflt)) = true := by
  decide +kernel

theorem props12_459 : (graphEndpointDecision (level12.getD 459 dflt) && connCheck (level12.getD 459 dflt) &&
    !graphPlanarDecision (level12.getD 459 dflt)) = true := by
  decide +kernel

theorem props12_chunk45 : ∀ i ∈ List.range' 450 10, (graphEndpointDecision (level12.getD i dflt) && connCheck (level12.getD i dflt) &&
    !graphPlanarDecision (level12.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 450 ∨ i = 451 ∨ i = 452 ∨ i = 453 ∨ i = 454 ∨ i = 455 ∨ i = 456 ∨ i = 457 ∨ i = 458 ∨ i = 459 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props12_450, props12_451, props12_452, props12_453, props12_454, props12_455, props12_456, props12_457, props12_458, props12_459]

end SymPlGH.Paper.Census
