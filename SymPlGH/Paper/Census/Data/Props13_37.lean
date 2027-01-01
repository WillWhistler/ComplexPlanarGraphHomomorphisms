module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_370 : (graphEndpointDecision (level13.getD 370 dflt) && connCheck (level13.getD 370 dflt) &&
    !graphPlanarDecision (level13.getD 370 dflt)) = true := by
  decide +kernel

theorem props13_371 : (graphEndpointDecision (level13.getD 371 dflt) && connCheck (level13.getD 371 dflt) &&
    !graphPlanarDecision (level13.getD 371 dflt)) = true := by
  decide +kernel

theorem props13_372 : (graphEndpointDecision (level13.getD 372 dflt) && connCheck (level13.getD 372 dflt) &&
    !graphPlanarDecision (level13.getD 372 dflt)) = true := by
  decide +kernel

theorem props13_373 : (graphEndpointDecision (level13.getD 373 dflt) && connCheck (level13.getD 373 dflt) &&
    !graphPlanarDecision (level13.getD 373 dflt)) = true := by
  decide +kernel

theorem props13_374 : (graphEndpointDecision (level13.getD 374 dflt) && connCheck (level13.getD 374 dflt) &&
    !graphPlanarDecision (level13.getD 374 dflt)) = true := by
  decide +kernel

theorem props13_375 : (graphEndpointDecision (level13.getD 375 dflt) && connCheck (level13.getD 375 dflt) &&
    !graphPlanarDecision (level13.getD 375 dflt)) = true := by
  decide +kernel

theorem props13_376 : (graphEndpointDecision (level13.getD 376 dflt) && connCheck (level13.getD 376 dflt) &&
    !graphPlanarDecision (level13.getD 376 dflt)) = true := by
  decide +kernel

theorem props13_377 : (graphEndpointDecision (level13.getD 377 dflt) && connCheck (level13.getD 377 dflt) &&
    !graphPlanarDecision (level13.getD 377 dflt)) = true := by
  decide +kernel

theorem props13_378 : (graphEndpointDecision (level13.getD 378 dflt) && connCheck (level13.getD 378 dflt) &&
    !graphPlanarDecision (level13.getD 378 dflt)) = true := by
  decide +kernel

theorem props13_379 : (graphEndpointDecision (level13.getD 379 dflt) && connCheck (level13.getD 379 dflt) &&
    !graphPlanarDecision (level13.getD 379 dflt)) = true := by
  decide +kernel

theorem props13_chunk37 : ∀ i ∈ List.range' 370 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 370 ∨ i = 371 ∨ i = 372 ∨ i = 373 ∨ i = 374 ∨ i = 375 ∨ i = 376 ∨ i = 377 ∨ i = 378 ∨ i = 379 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_370, props13_371, props13_372, props13_373, props13_374, props13_375, props13_376, props13_377, props13_378, props13_379]

end SymPlGH.Paper.Census
