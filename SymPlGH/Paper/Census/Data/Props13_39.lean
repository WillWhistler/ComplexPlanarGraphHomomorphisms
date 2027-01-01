module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_390 : (graphEndpointDecision (level13.getD 390 dflt) && connCheck (level13.getD 390 dflt) &&
    !graphPlanarDecision (level13.getD 390 dflt)) = true := by
  decide +kernel

theorem props13_391 : (graphEndpointDecision (level13.getD 391 dflt) && connCheck (level13.getD 391 dflt) &&
    !graphPlanarDecision (level13.getD 391 dflt)) = true := by
  decide +kernel

theorem props13_392 : (graphEndpointDecision (level13.getD 392 dflt) && connCheck (level13.getD 392 dflt) &&
    !graphPlanarDecision (level13.getD 392 dflt)) = true := by
  decide +kernel

theorem props13_393 : (graphEndpointDecision (level13.getD 393 dflt) && connCheck (level13.getD 393 dflt) &&
    !graphPlanarDecision (level13.getD 393 dflt)) = true := by
  decide +kernel

theorem props13_394 : (graphEndpointDecision (level13.getD 394 dflt) && connCheck (level13.getD 394 dflt) &&
    !graphPlanarDecision (level13.getD 394 dflt)) = true := by
  decide +kernel

theorem props13_395 : (graphEndpointDecision (level13.getD 395 dflt) && connCheck (level13.getD 395 dflt) &&
    !graphPlanarDecision (level13.getD 395 dflt)) = true := by
  decide +kernel

theorem props13_396 : (graphEndpointDecision (level13.getD 396 dflt) && connCheck (level13.getD 396 dflt) &&
    !graphPlanarDecision (level13.getD 396 dflt)) = true := by
  decide +kernel

theorem props13_397 : (graphEndpointDecision (level13.getD 397 dflt) && connCheck (level13.getD 397 dflt) &&
    !graphPlanarDecision (level13.getD 397 dflt)) = true := by
  decide +kernel

theorem props13_398 : (graphEndpointDecision (level13.getD 398 dflt) && connCheck (level13.getD 398 dflt) &&
    !graphPlanarDecision (level13.getD 398 dflt)) = true := by
  decide +kernel

theorem props13_399 : (graphEndpointDecision (level13.getD 399 dflt) && connCheck (level13.getD 399 dflt) &&
    !graphPlanarDecision (level13.getD 399 dflt)) = true := by
  decide +kernel

theorem props13_chunk39 : ∀ i ∈ List.range' 390 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 390 ∨ i = 391 ∨ i = 392 ∨ i = 393 ∨ i = 394 ∨ i = 395 ∨ i = 396 ∨ i = 397 ∨ i = 398 ∨ i = 399 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_390, props13_391, props13_392, props13_393, props13_394, props13_395, props13_396, props13_397, props13_398, props13_399]

end SymPlGH.Paper.Census
