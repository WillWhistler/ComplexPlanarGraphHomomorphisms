module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props12_340 : (graphEndpointDecision (level12.getD 340 dflt) && connCheck (level12.getD 340 dflt) &&
    !graphPlanarDecision (level12.getD 340 dflt)) = true := by
  decide +kernel

theorem props12_341 : (graphEndpointDecision (level12.getD 341 dflt) && connCheck (level12.getD 341 dflt) &&
    !graphPlanarDecision (level12.getD 341 dflt)) = true := by
  decide +kernel

theorem props12_342 : (graphEndpointDecision (level12.getD 342 dflt) && connCheck (level12.getD 342 dflt) &&
    !graphPlanarDecision (level12.getD 342 dflt)) = true := by
  decide +kernel

theorem props12_343 : (graphEndpointDecision (level12.getD 343 dflt) && connCheck (level12.getD 343 dflt) &&
    !graphPlanarDecision (level12.getD 343 dflt)) = true := by
  decide +kernel

theorem props12_344 : (graphEndpointDecision (level12.getD 344 dflt) && connCheck (level12.getD 344 dflt) &&
    !graphPlanarDecision (level12.getD 344 dflt)) = true := by
  decide +kernel

theorem props12_345 : (graphEndpointDecision (level12.getD 345 dflt) && connCheck (level12.getD 345 dflt) &&
    !graphPlanarDecision (level12.getD 345 dflt)) = true := by
  decide +kernel

theorem props12_346 : (graphEndpointDecision (level12.getD 346 dflt) && connCheck (level12.getD 346 dflt) &&
    !graphPlanarDecision (level12.getD 346 dflt)) = true := by
  decide +kernel

theorem props12_347 : (graphEndpointDecision (level12.getD 347 dflt) && connCheck (level12.getD 347 dflt) &&
    !graphPlanarDecision (level12.getD 347 dflt)) = true := by
  decide +kernel

theorem props12_348 : (graphEndpointDecision (level12.getD 348 dflt) && connCheck (level12.getD 348 dflt) &&
    !graphPlanarDecision (level12.getD 348 dflt)) = true := by
  decide +kernel

theorem props12_349 : (graphEndpointDecision (level12.getD 349 dflt) && connCheck (level12.getD 349 dflt) &&
    !graphPlanarDecision (level12.getD 349 dflt)) = true := by
  decide +kernel

theorem props12_chunk34 : ∀ i ∈ List.range' 340 10, (graphEndpointDecision (level12.getD i dflt) && connCheck (level12.getD i dflt) &&
    !graphPlanarDecision (level12.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 340 ∨ i = 341 ∨ i = 342 ∨ i = 343 ∨ i = 344 ∨ i = 345 ∨ i = 346 ∨ i = 347 ∨ i = 348 ∨ i = 349 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props12_340, props12_341, props12_342, props12_343, props12_344, props12_345, props12_346, props12_347, props12_348, props12_349]

end SymPlGH.Paper.Census
