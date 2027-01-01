module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_360 : (graphEndpointDecision (level13.getD 360 dflt) && connCheck (level13.getD 360 dflt) &&
    !graphPlanarDecision (level13.getD 360 dflt)) = true := by
  decide +kernel

theorem props13_361 : (graphEndpointDecision (level13.getD 361 dflt) && connCheck (level13.getD 361 dflt) &&
    !graphPlanarDecision (level13.getD 361 dflt)) = true := by
  decide +kernel

theorem props13_362 : (graphEndpointDecision (level13.getD 362 dflt) && connCheck (level13.getD 362 dflt) &&
    !graphPlanarDecision (level13.getD 362 dflt)) = true := by
  decide +kernel

theorem props13_363 : (graphEndpointDecision (level13.getD 363 dflt) && connCheck (level13.getD 363 dflt) &&
    !graphPlanarDecision (level13.getD 363 dflt)) = true := by
  decide +kernel

theorem props13_364 : (graphEndpointDecision (level13.getD 364 dflt) && connCheck (level13.getD 364 dflt) &&
    !graphPlanarDecision (level13.getD 364 dflt)) = true := by
  decide +kernel

theorem props13_365 : (graphEndpointDecision (level13.getD 365 dflt) && connCheck (level13.getD 365 dflt) &&
    !graphPlanarDecision (level13.getD 365 dflt)) = true := by
  decide +kernel

theorem props13_366 : (graphEndpointDecision (level13.getD 366 dflt) && connCheck (level13.getD 366 dflt) &&
    !graphPlanarDecision (level13.getD 366 dflt)) = true := by
  decide +kernel

theorem props13_367 : (graphEndpointDecision (level13.getD 367 dflt) && connCheck (level13.getD 367 dflt) &&
    !graphPlanarDecision (level13.getD 367 dflt)) = true := by
  decide +kernel

theorem props13_368 : (graphEndpointDecision (level13.getD 368 dflt) && connCheck (level13.getD 368 dflt) &&
    !graphPlanarDecision (level13.getD 368 dflt)) = true := by
  decide +kernel

theorem props13_369 : (graphEndpointDecision (level13.getD 369 dflt) && connCheck (level13.getD 369 dflt) &&
    !graphPlanarDecision (level13.getD 369 dflt)) = true := by
  decide +kernel

theorem props13_chunk36 : ∀ i ∈ List.range' 360 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 360 ∨ i = 361 ∨ i = 362 ∨ i = 363 ∨ i = 364 ∨ i = 365 ∨ i = 366 ∨ i = 367 ∨ i = 368 ∨ i = 369 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_360, props13_361, props13_362, props13_363, props13_364, props13_365, props13_366, props13_367, props13_368, props13_369]

end SymPlGH.Paper.Census
