module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props12_430 : (graphEndpointDecision (level12.getD 430 dflt) && connCheck (level12.getD 430 dflt) &&
    !graphPlanarDecision (level12.getD 430 dflt)) = true := by
  decide +kernel

theorem props12_431 : (graphEndpointDecision (level12.getD 431 dflt) && connCheck (level12.getD 431 dflt) &&
    !graphPlanarDecision (level12.getD 431 dflt)) = true := by
  decide +kernel

theorem props12_432 : (graphEndpointDecision (level12.getD 432 dflt) && connCheck (level12.getD 432 dflt) &&
    !graphPlanarDecision (level12.getD 432 dflt)) = true := by
  decide +kernel

theorem props12_433 : (graphEndpointDecision (level12.getD 433 dflt) && connCheck (level12.getD 433 dflt) &&
    !graphPlanarDecision (level12.getD 433 dflt)) = true := by
  decide +kernel

theorem props12_434 : (graphEndpointDecision (level12.getD 434 dflt) && connCheck (level12.getD 434 dflt) &&
    !graphPlanarDecision (level12.getD 434 dflt)) = true := by
  decide +kernel

theorem props12_435 : (graphEndpointDecision (level12.getD 435 dflt) && connCheck (level12.getD 435 dflt) &&
    !graphPlanarDecision (level12.getD 435 dflt)) = true := by
  decide +kernel

theorem props12_436 : (graphEndpointDecision (level12.getD 436 dflt) && connCheck (level12.getD 436 dflt) &&
    !graphPlanarDecision (level12.getD 436 dflt)) = true := by
  decide +kernel

theorem props12_437 : (graphEndpointDecision (level12.getD 437 dflt) && connCheck (level12.getD 437 dflt) &&
    !graphPlanarDecision (level12.getD 437 dflt)) = true := by
  decide +kernel

theorem props12_438 : (graphEndpointDecision (level12.getD 438 dflt) && connCheck (level12.getD 438 dflt) &&
    !graphPlanarDecision (level12.getD 438 dflt)) = true := by
  decide +kernel

theorem props12_439 : (graphEndpointDecision (level12.getD 439 dflt) && connCheck (level12.getD 439 dflt) &&
    !graphPlanarDecision (level12.getD 439 dflt)) = true := by
  decide +kernel

theorem props12_chunk43 : ∀ i ∈ List.range' 430 10, (graphEndpointDecision (level12.getD i dflt) && connCheck (level12.getD i dflt) &&
    !graphPlanarDecision (level12.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 430 ∨ i = 431 ∨ i = 432 ∨ i = 433 ∨ i = 434 ∨ i = 435 ∨ i = 436 ∨ i = 437 ∨ i = 438 ∨ i = 439 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props12_430, props12_431, props12_432, props12_433, props12_434, props12_435, props12_436, props12_437, props12_438, props12_439]

end SymPlGH.Paper.Census
