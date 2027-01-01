module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_410 : (graphEndpointDecision (level13.getD 410 dflt) && connCheck (level13.getD 410 dflt) &&
    !graphPlanarDecision (level13.getD 410 dflt)) = true := by
  decide +kernel

theorem props13_411 : (graphEndpointDecision (level13.getD 411 dflt) && connCheck (level13.getD 411 dflt) &&
    !graphPlanarDecision (level13.getD 411 dflt)) = true := by
  decide +kernel

theorem props13_412 : (graphEndpointDecision (level13.getD 412 dflt) && connCheck (level13.getD 412 dflt) &&
    !graphPlanarDecision (level13.getD 412 dflt)) = true := by
  decide +kernel

theorem props13_413 : (graphEndpointDecision (level13.getD 413 dflt) && connCheck (level13.getD 413 dflt) &&
    !graphPlanarDecision (level13.getD 413 dflt)) = true := by
  decide +kernel

theorem props13_414 : (graphEndpointDecision (level13.getD 414 dflt) && connCheck (level13.getD 414 dflt) &&
    !graphPlanarDecision (level13.getD 414 dflt)) = true := by
  decide +kernel

theorem props13_415 : (graphEndpointDecision (level13.getD 415 dflt) && connCheck (level13.getD 415 dflt) &&
    !graphPlanarDecision (level13.getD 415 dflt)) = true := by
  decide +kernel

theorem props13_416 : (graphEndpointDecision (level13.getD 416 dflt) && connCheck (level13.getD 416 dflt) &&
    !graphPlanarDecision (level13.getD 416 dflt)) = true := by
  decide +kernel

theorem props13_417 : (graphEndpointDecision (level13.getD 417 dflt) && connCheck (level13.getD 417 dflt) &&
    !graphPlanarDecision (level13.getD 417 dflt)) = true := by
  decide +kernel

theorem props13_418 : (graphEndpointDecision (level13.getD 418 dflt) && connCheck (level13.getD 418 dflt) &&
    !graphPlanarDecision (level13.getD 418 dflt)) = true := by
  decide +kernel

theorem props13_419 : (graphEndpointDecision (level13.getD 419 dflt) && connCheck (level13.getD 419 dflt) &&
    !graphPlanarDecision (level13.getD 419 dflt)) = true := by
  decide +kernel

theorem props13_chunk41 : ∀ i ∈ List.range' 410 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 410 ∨ i = 411 ∨ i = 412 ∨ i = 413 ∨ i = 414 ∨ i = 415 ∨ i = 416 ∨ i = 417 ∨ i = 418 ∨ i = 419 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_410, props13_411, props13_412, props13_413, props13_414, props13_415, props13_416, props13_417, props13_418, props13_419]

end SymPlGH.Paper.Census
