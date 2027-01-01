module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3370 : (graphEndpointDecision (level13.getD 3370 dflt) && connCheck (level13.getD 3370 dflt) &&
    !graphPlanarDecision (level13.getD 3370 dflt)) = true := by
  decide +kernel

theorem props13_3371 : (graphEndpointDecision (level13.getD 3371 dflt) && connCheck (level13.getD 3371 dflt) &&
    !graphPlanarDecision (level13.getD 3371 dflt)) = true := by
  decide +kernel

theorem props13_3372 : (graphEndpointDecision (level13.getD 3372 dflt) && connCheck (level13.getD 3372 dflt) &&
    !graphPlanarDecision (level13.getD 3372 dflt)) = true := by
  decide +kernel

theorem props13_3373 : (graphEndpointDecision (level13.getD 3373 dflt) && connCheck (level13.getD 3373 dflt) &&
    !graphPlanarDecision (level13.getD 3373 dflt)) = true := by
  decide +kernel

theorem props13_3374 : (graphEndpointDecision (level13.getD 3374 dflt) && connCheck (level13.getD 3374 dflt) &&
    !graphPlanarDecision (level13.getD 3374 dflt)) = true := by
  decide +kernel

theorem props13_3375 : (graphEndpointDecision (level13.getD 3375 dflt) && connCheck (level13.getD 3375 dflt) &&
    !graphPlanarDecision (level13.getD 3375 dflt)) = true := by
  decide +kernel

theorem props13_3376 : (graphEndpointDecision (level13.getD 3376 dflt) && connCheck (level13.getD 3376 dflt) &&
    !graphPlanarDecision (level13.getD 3376 dflt)) = true := by
  decide +kernel

theorem props13_3377 : (graphEndpointDecision (level13.getD 3377 dflt) && connCheck (level13.getD 3377 dflt) &&
    !graphPlanarDecision (level13.getD 3377 dflt)) = true := by
  decide +kernel

theorem props13_3378 : (graphEndpointDecision (level13.getD 3378 dflt) && connCheck (level13.getD 3378 dflt) &&
    !graphPlanarDecision (level13.getD 3378 dflt)) = true := by
  decide +kernel

theorem props13_3379 : (graphEndpointDecision (level13.getD 3379 dflt) && connCheck (level13.getD 3379 dflt) &&
    !graphPlanarDecision (level13.getD 3379 dflt)) = true := by
  decide +kernel

theorem props13_chunk337 : ∀ i ∈ List.range' 3370 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3370 ∨ i = 3371 ∨ i = 3372 ∨ i = 3373 ∨ i = 3374 ∨ i = 3375 ∨ i = 3376 ∨ i = 3377 ∨ i = 3378 ∨ i = 3379 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3370, props13_3371, props13_3372, props13_3373, props13_3374, props13_3375, props13_3376, props13_3377, props13_3378, props13_3379]

end SymPlGH.Paper.Census
