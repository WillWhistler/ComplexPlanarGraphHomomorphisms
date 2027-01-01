module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props12_390 : (graphEndpointDecision (level12.getD 390 dflt) && connCheck (level12.getD 390 dflt) &&
    !graphPlanarDecision (level12.getD 390 dflt)) = true := by
  decide +kernel

theorem props12_391 : (graphEndpointDecision (level12.getD 391 dflt) && connCheck (level12.getD 391 dflt) &&
    !graphPlanarDecision (level12.getD 391 dflt)) = true := by
  decide +kernel

theorem props12_392 : (graphEndpointDecision (level12.getD 392 dflt) && connCheck (level12.getD 392 dflt) &&
    !graphPlanarDecision (level12.getD 392 dflt)) = true := by
  decide +kernel

theorem props12_393 : (graphEndpointDecision (level12.getD 393 dflt) && connCheck (level12.getD 393 dflt) &&
    !graphPlanarDecision (level12.getD 393 dflt)) = true := by
  decide +kernel

theorem props12_394 : (graphEndpointDecision (level12.getD 394 dflt) && connCheck (level12.getD 394 dflt) &&
    !graphPlanarDecision (level12.getD 394 dflt)) = true := by
  decide +kernel

theorem props12_395 : (graphEndpointDecision (level12.getD 395 dflt) && connCheck (level12.getD 395 dflt) &&
    !graphPlanarDecision (level12.getD 395 dflt)) = true := by
  decide +kernel

theorem props12_396 : (graphEndpointDecision (level12.getD 396 dflt) && connCheck (level12.getD 396 dflt) &&
    !graphPlanarDecision (level12.getD 396 dflt)) = true := by
  decide +kernel

theorem props12_397 : (graphEndpointDecision (level12.getD 397 dflt) && connCheck (level12.getD 397 dflt) &&
    !graphPlanarDecision (level12.getD 397 dflt)) = true := by
  decide +kernel

theorem props12_398 : (graphEndpointDecision (level12.getD 398 dflt) && connCheck (level12.getD 398 dflt) &&
    !graphPlanarDecision (level12.getD 398 dflt)) = true := by
  decide +kernel

theorem props12_399 : (graphEndpointDecision (level12.getD 399 dflt) && connCheck (level12.getD 399 dflt) &&
    !graphPlanarDecision (level12.getD 399 dflt)) = true := by
  decide +kernel

theorem props12_chunk39 : ∀ i ∈ List.range' 390 10, (graphEndpointDecision (level12.getD i dflt) && connCheck (level12.getD i dflt) &&
    !graphPlanarDecision (level12.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 390 ∨ i = 391 ∨ i = 392 ∨ i = 393 ∨ i = 394 ∨ i = 395 ∨ i = 396 ∨ i = 397 ∨ i = 398 ∨ i = 399 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props12_390, props12_391, props12_392, props12_393, props12_394, props12_395, props12_396, props12_397, props12_398, props12_399]

end SymPlGH.Paper.Census
