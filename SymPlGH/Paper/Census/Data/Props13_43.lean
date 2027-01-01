module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_430 : (graphEndpointDecision (level13.getD 430 dflt) && connCheck (level13.getD 430 dflt) &&
    !graphPlanarDecision (level13.getD 430 dflt)) = true := by
  decide +kernel

theorem props13_431 : (graphEndpointDecision (level13.getD 431 dflt) && connCheck (level13.getD 431 dflt) &&
    !graphPlanarDecision (level13.getD 431 dflt)) = true := by
  decide +kernel

theorem props13_432 : (graphEndpointDecision (level13.getD 432 dflt) && connCheck (level13.getD 432 dflt) &&
    !graphPlanarDecision (level13.getD 432 dflt)) = true := by
  decide +kernel

theorem props13_433 : (graphEndpointDecision (level13.getD 433 dflt) && connCheck (level13.getD 433 dflt) &&
    !graphPlanarDecision (level13.getD 433 dflt)) = true := by
  decide +kernel

theorem props13_434 : (graphEndpointDecision (level13.getD 434 dflt) && connCheck (level13.getD 434 dflt) &&
    !graphPlanarDecision (level13.getD 434 dflt)) = true := by
  decide +kernel

theorem props13_435 : (graphEndpointDecision (level13.getD 435 dflt) && connCheck (level13.getD 435 dflt) &&
    !graphPlanarDecision (level13.getD 435 dflt)) = true := by
  decide +kernel

theorem props13_436 : (graphEndpointDecision (level13.getD 436 dflt) && connCheck (level13.getD 436 dflt) &&
    !graphPlanarDecision (level13.getD 436 dflt)) = true := by
  decide +kernel

theorem props13_437 : (graphEndpointDecision (level13.getD 437 dflt) && connCheck (level13.getD 437 dflt) &&
    !graphPlanarDecision (level13.getD 437 dflt)) = true := by
  decide +kernel

theorem props13_438 : (graphEndpointDecision (level13.getD 438 dflt) && connCheck (level13.getD 438 dflt) &&
    !graphPlanarDecision (level13.getD 438 dflt)) = true := by
  decide +kernel

theorem props13_439 : (graphEndpointDecision (level13.getD 439 dflt) && connCheck (level13.getD 439 dflt) &&
    !graphPlanarDecision (level13.getD 439 dflt)) = true := by
  decide +kernel

theorem props13_chunk43 : ∀ i ∈ List.range' 430 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 430 ∨ i = 431 ∨ i = 432 ∨ i = 433 ∨ i = 434 ∨ i = 435 ∨ i = 436 ∨ i = 437 ∨ i = 438 ∨ i = 439 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_430, props13_431, props13_432, props13_433, props13_434, props13_435, props13_436, props13_437, props13_438, props13_439]

end SymPlGH.Paper.Census
