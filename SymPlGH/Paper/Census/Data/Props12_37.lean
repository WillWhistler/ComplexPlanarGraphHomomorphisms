module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props12_370 : (graphEndpointDecision (level12.getD 370 dflt) && connCheck (level12.getD 370 dflt) &&
    !graphPlanarDecision (level12.getD 370 dflt)) = true := by
  decide +kernel

theorem props12_371 : (graphEndpointDecision (level12.getD 371 dflt) && connCheck (level12.getD 371 dflt) &&
    !graphPlanarDecision (level12.getD 371 dflt)) = true := by
  decide +kernel

theorem props12_372 : (graphEndpointDecision (level12.getD 372 dflt) && connCheck (level12.getD 372 dflt) &&
    !graphPlanarDecision (level12.getD 372 dflt)) = true := by
  decide +kernel

theorem props12_373 : (graphEndpointDecision (level12.getD 373 dflt) && connCheck (level12.getD 373 dflt) &&
    !graphPlanarDecision (level12.getD 373 dflt)) = true := by
  decide +kernel

theorem props12_374 : (graphEndpointDecision (level12.getD 374 dflt) && connCheck (level12.getD 374 dflt) &&
    !graphPlanarDecision (level12.getD 374 dflt)) = true := by
  decide +kernel

theorem props12_375 : (graphEndpointDecision (level12.getD 375 dflt) && connCheck (level12.getD 375 dflt) &&
    !graphPlanarDecision (level12.getD 375 dflt)) = true := by
  decide +kernel

theorem props12_376 : (graphEndpointDecision (level12.getD 376 dflt) && connCheck (level12.getD 376 dflt) &&
    !graphPlanarDecision (level12.getD 376 dflt)) = true := by
  decide +kernel

theorem props12_377 : (graphEndpointDecision (level12.getD 377 dflt) && connCheck (level12.getD 377 dflt) &&
    !graphPlanarDecision (level12.getD 377 dflt)) = true := by
  decide +kernel

theorem props12_378 : (graphEndpointDecision (level12.getD 378 dflt) && connCheck (level12.getD 378 dflt) &&
    !graphPlanarDecision (level12.getD 378 dflt)) = true := by
  decide +kernel

theorem props12_379 : (graphEndpointDecision (level12.getD 379 dflt) && connCheck (level12.getD 379 dflt) &&
    !graphPlanarDecision (level12.getD 379 dflt)) = true := by
  decide +kernel

theorem props12_chunk37 : ∀ i ∈ List.range' 370 10, (graphEndpointDecision (level12.getD i dflt) && connCheck (level12.getD i dflt) &&
    !graphPlanarDecision (level12.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 370 ∨ i = 371 ∨ i = 372 ∨ i = 373 ∨ i = 374 ∨ i = 375 ∨ i = 376 ∨ i = 377 ∨ i = 378 ∨ i = 379 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props12_370, props12_371, props12_372, props12_373, props12_374, props12_375, props12_376, props12_377, props12_378, props12_379]

end SymPlGH.Paper.Census
