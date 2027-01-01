module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props12_380 : (graphEndpointDecision (level12.getD 380 dflt) && connCheck (level12.getD 380 dflt) &&
    !graphPlanarDecision (level12.getD 380 dflt)) = true := by
  decide +kernel

theorem props12_381 : (graphEndpointDecision (level12.getD 381 dflt) && connCheck (level12.getD 381 dflt) &&
    !graphPlanarDecision (level12.getD 381 dflt)) = true := by
  decide +kernel

theorem props12_382 : (graphEndpointDecision (level12.getD 382 dflt) && connCheck (level12.getD 382 dflt) &&
    !graphPlanarDecision (level12.getD 382 dflt)) = true := by
  decide +kernel

theorem props12_383 : (graphEndpointDecision (level12.getD 383 dflt) && connCheck (level12.getD 383 dflt) &&
    !graphPlanarDecision (level12.getD 383 dflt)) = true := by
  decide +kernel

theorem props12_384 : (graphEndpointDecision (level12.getD 384 dflt) && connCheck (level12.getD 384 dflt) &&
    !graphPlanarDecision (level12.getD 384 dflt)) = true := by
  decide +kernel

theorem props12_385 : (graphEndpointDecision (level12.getD 385 dflt) && connCheck (level12.getD 385 dflt) &&
    !graphPlanarDecision (level12.getD 385 dflt)) = true := by
  decide +kernel

theorem props12_386 : (graphEndpointDecision (level12.getD 386 dflt) && connCheck (level12.getD 386 dflt) &&
    !graphPlanarDecision (level12.getD 386 dflt)) = true := by
  decide +kernel

theorem props12_387 : (graphEndpointDecision (level12.getD 387 dflt) && connCheck (level12.getD 387 dflt) &&
    !graphPlanarDecision (level12.getD 387 dflt)) = true := by
  decide +kernel

theorem props12_388 : (graphEndpointDecision (level12.getD 388 dflt) && connCheck (level12.getD 388 dflt) &&
    !graphPlanarDecision (level12.getD 388 dflt)) = true := by
  decide +kernel

theorem props12_389 : (graphEndpointDecision (level12.getD 389 dflt) && connCheck (level12.getD 389 dflt) &&
    !graphPlanarDecision (level12.getD 389 dflt)) = true := by
  decide +kernel

theorem props12_chunk38 : ∀ i ∈ List.range' 380 10, (graphEndpointDecision (level12.getD i dflt) && connCheck (level12.getD i dflt) &&
    !graphPlanarDecision (level12.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 380 ∨ i = 381 ∨ i = 382 ∨ i = 383 ∨ i = 384 ∨ i = 385 ∨ i = 386 ∨ i = 387 ∨ i = 388 ∨ i = 389 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props12_380, props12_381, props12_382, props12_383, props12_384, props12_385, props12_386, props12_387, props12_388, props12_389]

end SymPlGH.Paper.Census
