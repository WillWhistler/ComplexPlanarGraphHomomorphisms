module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3400 : (graphEndpointDecision (level13.getD 3400 dflt) && connCheck (level13.getD 3400 dflt) &&
    !graphPlanarDecision (level13.getD 3400 dflt)) = true := by
  decide +kernel

theorem props13_3401 : (graphEndpointDecision (level13.getD 3401 dflt) && connCheck (level13.getD 3401 dflt) &&
    !graphPlanarDecision (level13.getD 3401 dflt)) = true := by
  decide +kernel

theorem props13_3402 : (graphEndpointDecision (level13.getD 3402 dflt) && connCheck (level13.getD 3402 dflt) &&
    !graphPlanarDecision (level13.getD 3402 dflt)) = true := by
  decide +kernel

theorem props13_3403 : (graphEndpointDecision (level13.getD 3403 dflt) && connCheck (level13.getD 3403 dflt) &&
    !graphPlanarDecision (level13.getD 3403 dflt)) = true := by
  decide +kernel

theorem props13_3404 : (graphEndpointDecision (level13.getD 3404 dflt) && connCheck (level13.getD 3404 dflt) &&
    !graphPlanarDecision (level13.getD 3404 dflt)) = true := by
  decide +kernel

theorem props13_3405 : (graphEndpointDecision (level13.getD 3405 dflt) && connCheck (level13.getD 3405 dflt) &&
    !graphPlanarDecision (level13.getD 3405 dflt)) = true := by
  decide +kernel

theorem props13_3406 : (graphEndpointDecision (level13.getD 3406 dflt) && connCheck (level13.getD 3406 dflt) &&
    !graphPlanarDecision (level13.getD 3406 dflt)) = true := by
  decide +kernel

theorem props13_3407 : (graphEndpointDecision (level13.getD 3407 dflt) && connCheck (level13.getD 3407 dflt) &&
    !graphPlanarDecision (level13.getD 3407 dflt)) = true := by
  decide +kernel

theorem props13_3408 : (graphEndpointDecision (level13.getD 3408 dflt) && connCheck (level13.getD 3408 dflt) &&
    !graphPlanarDecision (level13.getD 3408 dflt)) = true := by
  decide +kernel

theorem props13_3409 : (graphEndpointDecision (level13.getD 3409 dflt) && connCheck (level13.getD 3409 dflt) &&
    !graphPlanarDecision (level13.getD 3409 dflt)) = true := by
  decide +kernel

theorem props13_chunk340 : ∀ i ∈ List.range' 3400 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3400 ∨ i = 3401 ∨ i = 3402 ∨ i = 3403 ∨ i = 3404 ∨ i = 3405 ∨ i = 3406 ∨ i = 3407 ∨ i = 3408 ∨ i = 3409 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3400, props13_3401, props13_3402, props13_3403, props13_3404, props13_3405, props13_3406, props13_3407, props13_3408, props13_3409]

end SymPlGH.Paper.Census
