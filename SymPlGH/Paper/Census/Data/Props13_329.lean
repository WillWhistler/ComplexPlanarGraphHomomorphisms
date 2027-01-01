module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3290 : (graphEndpointDecision (level13.getD 3290 dflt) && connCheck (level13.getD 3290 dflt) &&
    !graphPlanarDecision (level13.getD 3290 dflt)) = true := by
  decide +kernel

theorem props13_3291 : (graphEndpointDecision (level13.getD 3291 dflt) && connCheck (level13.getD 3291 dflt) &&
    !graphPlanarDecision (level13.getD 3291 dflt)) = true := by
  decide +kernel

theorem props13_3292 : (graphEndpointDecision (level13.getD 3292 dflt) && connCheck (level13.getD 3292 dflt) &&
    !graphPlanarDecision (level13.getD 3292 dflt)) = true := by
  decide +kernel

theorem props13_3293 : (graphEndpointDecision (level13.getD 3293 dflt) && connCheck (level13.getD 3293 dflt) &&
    !graphPlanarDecision (level13.getD 3293 dflt)) = true := by
  decide +kernel

theorem props13_3294 : (graphEndpointDecision (level13.getD 3294 dflt) && connCheck (level13.getD 3294 dflt) &&
    !graphPlanarDecision (level13.getD 3294 dflt)) = true := by
  decide +kernel

theorem props13_3295 : (graphEndpointDecision (level13.getD 3295 dflt) && connCheck (level13.getD 3295 dflt) &&
    !graphPlanarDecision (level13.getD 3295 dflt)) = true := by
  decide +kernel

theorem props13_3296 : (graphEndpointDecision (level13.getD 3296 dflt) && connCheck (level13.getD 3296 dflt) &&
    !graphPlanarDecision (level13.getD 3296 dflt)) = true := by
  decide +kernel

theorem props13_3297 : (graphEndpointDecision (level13.getD 3297 dflt) && connCheck (level13.getD 3297 dflt) &&
    !graphPlanarDecision (level13.getD 3297 dflt)) = true := by
  decide +kernel

theorem props13_3298 : (graphEndpointDecision (level13.getD 3298 dflt) && connCheck (level13.getD 3298 dflt) &&
    !graphPlanarDecision (level13.getD 3298 dflt)) = true := by
  decide +kernel

theorem props13_3299 : (graphEndpointDecision (level13.getD 3299 dflt) && connCheck (level13.getD 3299 dflt) &&
    !graphPlanarDecision (level13.getD 3299 dflt)) = true := by
  decide +kernel

theorem props13_chunk329 : ∀ i ∈ List.range' 3290 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3290 ∨ i = 3291 ∨ i = 3292 ∨ i = 3293 ∨ i = 3294 ∨ i = 3295 ∨ i = 3296 ∨ i = 3297 ∨ i = 3298 ∨ i = 3299 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3290, props13_3291, props13_3292, props13_3293, props13_3294, props13_3295, props13_3296, props13_3297, props13_3298, props13_3299]

end SymPlGH.Paper.Census
