module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_340 : (graphEndpointDecision (level13.getD 340 dflt) && connCheck (level13.getD 340 dflt) &&
    !graphPlanarDecision (level13.getD 340 dflt)) = true := by
  decide +kernel

theorem props13_341 : (graphEndpointDecision (level13.getD 341 dflt) && connCheck (level13.getD 341 dflt) &&
    !graphPlanarDecision (level13.getD 341 dflt)) = true := by
  decide +kernel

theorem props13_342 : (graphEndpointDecision (level13.getD 342 dflt) && connCheck (level13.getD 342 dflt) &&
    !graphPlanarDecision (level13.getD 342 dflt)) = true := by
  decide +kernel

theorem props13_343 : (graphEndpointDecision (level13.getD 343 dflt) && connCheck (level13.getD 343 dflt) &&
    !graphPlanarDecision (level13.getD 343 dflt)) = true := by
  decide +kernel

theorem props13_344 : (graphEndpointDecision (level13.getD 344 dflt) && connCheck (level13.getD 344 dflt) &&
    !graphPlanarDecision (level13.getD 344 dflt)) = true := by
  decide +kernel

theorem props13_345 : (graphEndpointDecision (level13.getD 345 dflt) && connCheck (level13.getD 345 dflt) &&
    !graphPlanarDecision (level13.getD 345 dflt)) = true := by
  decide +kernel

theorem props13_346 : (graphEndpointDecision (level13.getD 346 dflt) && connCheck (level13.getD 346 dflt) &&
    !graphPlanarDecision (level13.getD 346 dflt)) = true := by
  decide +kernel

theorem props13_347 : (graphEndpointDecision (level13.getD 347 dflt) && connCheck (level13.getD 347 dflt) &&
    !graphPlanarDecision (level13.getD 347 dflt)) = true := by
  decide +kernel

theorem props13_348 : (graphEndpointDecision (level13.getD 348 dflt) && connCheck (level13.getD 348 dflt) &&
    !graphPlanarDecision (level13.getD 348 dflt)) = true := by
  decide +kernel

theorem props13_349 : (graphEndpointDecision (level13.getD 349 dflt) && connCheck (level13.getD 349 dflt) &&
    !graphPlanarDecision (level13.getD 349 dflt)) = true := by
  decide +kernel

theorem props13_chunk34 : ∀ i ∈ List.range' 340 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 340 ∨ i = 341 ∨ i = 342 ∨ i = 343 ∨ i = 344 ∨ i = 345 ∨ i = 346 ∨ i = 347 ∨ i = 348 ∨ i = 349 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_340, props13_341, props13_342, props13_343, props13_344, props13_345, props13_346, props13_347, props13_348, props13_349]

end SymPlGH.Paper.Census
