module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_380 : (graphEndpointDecision (level13.getD 380 dflt) && connCheck (level13.getD 380 dflt) &&
    !graphPlanarDecision (level13.getD 380 dflt)) = true := by
  decide +kernel

theorem props13_381 : (graphEndpointDecision (level13.getD 381 dflt) && connCheck (level13.getD 381 dflt) &&
    !graphPlanarDecision (level13.getD 381 dflt)) = true := by
  decide +kernel

theorem props13_382 : (graphEndpointDecision (level13.getD 382 dflt) && connCheck (level13.getD 382 dflt) &&
    !graphPlanarDecision (level13.getD 382 dflt)) = true := by
  decide +kernel

theorem props13_383 : (graphEndpointDecision (level13.getD 383 dflt) && connCheck (level13.getD 383 dflt) &&
    !graphPlanarDecision (level13.getD 383 dflt)) = true := by
  decide +kernel

theorem props13_384 : (graphEndpointDecision (level13.getD 384 dflt) && connCheck (level13.getD 384 dflt) &&
    !graphPlanarDecision (level13.getD 384 dflt)) = true := by
  decide +kernel

theorem props13_385 : (graphEndpointDecision (level13.getD 385 dflt) && connCheck (level13.getD 385 dflt) &&
    !graphPlanarDecision (level13.getD 385 dflt)) = true := by
  decide +kernel

theorem props13_386 : (graphEndpointDecision (level13.getD 386 dflt) && connCheck (level13.getD 386 dflt) &&
    !graphPlanarDecision (level13.getD 386 dflt)) = true := by
  decide +kernel

theorem props13_387 : (graphEndpointDecision (level13.getD 387 dflt) && connCheck (level13.getD 387 dflt) &&
    !graphPlanarDecision (level13.getD 387 dflt)) = true := by
  decide +kernel

theorem props13_388 : (graphEndpointDecision (level13.getD 388 dflt) && connCheck (level13.getD 388 dflt) &&
    !graphPlanarDecision (level13.getD 388 dflt)) = true := by
  decide +kernel

theorem props13_389 : (graphEndpointDecision (level13.getD 389 dflt) && connCheck (level13.getD 389 dflt) &&
    !graphPlanarDecision (level13.getD 389 dflt)) = true := by
  decide +kernel

theorem props13_chunk38 : ∀ i ∈ List.range' 380 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 380 ∨ i = 381 ∨ i = 382 ∨ i = 383 ∨ i = 384 ∨ i = 385 ∨ i = 386 ∨ i = 387 ∨ i = 388 ∨ i = 389 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_380, props13_381, props13_382, props13_383, props13_384, props13_385, props13_386, props13_387, props13_388, props13_389]

end SymPlGH.Paper.Census
