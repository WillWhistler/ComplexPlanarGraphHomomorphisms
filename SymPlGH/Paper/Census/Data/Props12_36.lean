module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props12_360 : (graphEndpointDecision (level12.getD 360 dflt) && connCheck (level12.getD 360 dflt) &&
    !graphPlanarDecision (level12.getD 360 dflt)) = true := by
  decide +kernel

theorem props12_361 : (graphEndpointDecision (level12.getD 361 dflt) && connCheck (level12.getD 361 dflt) &&
    !graphPlanarDecision (level12.getD 361 dflt)) = true := by
  decide +kernel

theorem props12_362 : (graphEndpointDecision (level12.getD 362 dflt) && connCheck (level12.getD 362 dflt) &&
    !graphPlanarDecision (level12.getD 362 dflt)) = true := by
  decide +kernel

theorem props12_363 : (graphEndpointDecision (level12.getD 363 dflt) && connCheck (level12.getD 363 dflt) &&
    !graphPlanarDecision (level12.getD 363 dflt)) = true := by
  decide +kernel

theorem props12_364 : (graphEndpointDecision (level12.getD 364 dflt) && connCheck (level12.getD 364 dflt) &&
    !graphPlanarDecision (level12.getD 364 dflt)) = true := by
  decide +kernel

theorem props12_365 : (graphEndpointDecision (level12.getD 365 dflt) && connCheck (level12.getD 365 dflt) &&
    !graphPlanarDecision (level12.getD 365 dflt)) = true := by
  decide +kernel

theorem props12_366 : (graphEndpointDecision (level12.getD 366 dflt) && connCheck (level12.getD 366 dflt) &&
    !graphPlanarDecision (level12.getD 366 dflt)) = true := by
  decide +kernel

theorem props12_367 : (graphEndpointDecision (level12.getD 367 dflt) && connCheck (level12.getD 367 dflt) &&
    !graphPlanarDecision (level12.getD 367 dflt)) = true := by
  decide +kernel

theorem props12_368 : (graphEndpointDecision (level12.getD 368 dflt) && connCheck (level12.getD 368 dflt) &&
    !graphPlanarDecision (level12.getD 368 dflt)) = true := by
  decide +kernel

theorem props12_369 : (graphEndpointDecision (level12.getD 369 dflt) && connCheck (level12.getD 369 dflt) &&
    !graphPlanarDecision (level12.getD 369 dflt)) = true := by
  decide +kernel

theorem props12_chunk36 : ∀ i ∈ List.range' 360 10, (graphEndpointDecision (level12.getD i dflt) && connCheck (level12.getD i dflt) &&
    !graphPlanarDecision (level12.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 360 ∨ i = 361 ∨ i = 362 ∨ i = 363 ∨ i = 364 ∨ i = 365 ∨ i = 366 ∨ i = 367 ∨ i = 368 ∨ i = 369 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props12_360, props12_361, props12_362, props12_363, props12_364, props12_365, props12_366, props12_367, props12_368, props12_369]

end SymPlGH.Paper.Census
