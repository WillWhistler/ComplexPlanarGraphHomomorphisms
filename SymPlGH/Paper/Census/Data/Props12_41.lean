module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props12_410 : (graphEndpointDecision (level12.getD 410 dflt) && connCheck (level12.getD 410 dflt) &&
    !graphPlanarDecision (level12.getD 410 dflt)) = true := by
  decide +kernel

theorem props12_411 : (graphEndpointDecision (level12.getD 411 dflt) && connCheck (level12.getD 411 dflt) &&
    !graphPlanarDecision (level12.getD 411 dflt)) = true := by
  decide +kernel

theorem props12_412 : (graphEndpointDecision (level12.getD 412 dflt) && connCheck (level12.getD 412 dflt) &&
    !graphPlanarDecision (level12.getD 412 dflt)) = true := by
  decide +kernel

theorem props12_413 : (graphEndpointDecision (level12.getD 413 dflt) && connCheck (level12.getD 413 dflt) &&
    !graphPlanarDecision (level12.getD 413 dflt)) = true := by
  decide +kernel

theorem props12_414 : (graphEndpointDecision (level12.getD 414 dflt) && connCheck (level12.getD 414 dflt) &&
    !graphPlanarDecision (level12.getD 414 dflt)) = true := by
  decide +kernel

theorem props12_415 : (graphEndpointDecision (level12.getD 415 dflt) && connCheck (level12.getD 415 dflt) &&
    !graphPlanarDecision (level12.getD 415 dflt)) = true := by
  decide +kernel

theorem props12_416 : (graphEndpointDecision (level12.getD 416 dflt) && connCheck (level12.getD 416 dflt) &&
    !graphPlanarDecision (level12.getD 416 dflt)) = true := by
  decide +kernel

theorem props12_417 : (graphEndpointDecision (level12.getD 417 dflt) && connCheck (level12.getD 417 dflt) &&
    !graphPlanarDecision (level12.getD 417 dflt)) = true := by
  decide +kernel

theorem props12_418 : (graphEndpointDecision (level12.getD 418 dflt) && connCheck (level12.getD 418 dflt) &&
    !graphPlanarDecision (level12.getD 418 dflt)) = true := by
  decide +kernel

theorem props12_419 : (graphEndpointDecision (level12.getD 419 dflt) && connCheck (level12.getD 419 dflt) &&
    !graphPlanarDecision (level12.getD 419 dflt)) = true := by
  decide +kernel

theorem props12_chunk41 : ∀ i ∈ List.range' 410 10, (graphEndpointDecision (level12.getD i dflt) && connCheck (level12.getD i dflt) &&
    !graphPlanarDecision (level12.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 410 ∨ i = 411 ∨ i = 412 ∨ i = 413 ∨ i = 414 ∨ i = 415 ∨ i = 416 ∨ i = 417 ∨ i = 418 ∨ i = 419 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props12_410, props12_411, props12_412, props12_413, props12_414, props12_415, props12_416, props12_417, props12_418, props12_419]

end SymPlGH.Paper.Census
