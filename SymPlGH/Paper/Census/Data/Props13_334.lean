module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3340 : (graphEndpointDecision (level13.getD 3340 dflt) && connCheck (level13.getD 3340 dflt) &&
    !graphPlanarDecision (level13.getD 3340 dflt)) = true := by
  decide +kernel

theorem props13_3341 : (graphEndpointDecision (level13.getD 3341 dflt) && connCheck (level13.getD 3341 dflt) &&
    !graphPlanarDecision (level13.getD 3341 dflt)) = true := by
  decide +kernel

theorem props13_3342 : (graphEndpointDecision (level13.getD 3342 dflt) && connCheck (level13.getD 3342 dflt) &&
    !graphPlanarDecision (level13.getD 3342 dflt)) = true := by
  decide +kernel

theorem props13_3343 : (graphEndpointDecision (level13.getD 3343 dflt) && connCheck (level13.getD 3343 dflt) &&
    !graphPlanarDecision (level13.getD 3343 dflt)) = true := by
  decide +kernel

theorem props13_3344 : (graphEndpointDecision (level13.getD 3344 dflt) && connCheck (level13.getD 3344 dflt) &&
    !graphPlanarDecision (level13.getD 3344 dflt)) = true := by
  decide +kernel

theorem props13_3345 : (graphEndpointDecision (level13.getD 3345 dflt) && connCheck (level13.getD 3345 dflt) &&
    !graphPlanarDecision (level13.getD 3345 dflt)) = true := by
  decide +kernel

theorem props13_3346 : (graphEndpointDecision (level13.getD 3346 dflt) && connCheck (level13.getD 3346 dflt) &&
    !graphPlanarDecision (level13.getD 3346 dflt)) = true := by
  decide +kernel

theorem props13_3347 : (graphEndpointDecision (level13.getD 3347 dflt) && connCheck (level13.getD 3347 dflt) &&
    !graphPlanarDecision (level13.getD 3347 dflt)) = true := by
  decide +kernel

theorem props13_3348 : (graphEndpointDecision (level13.getD 3348 dflt) && connCheck (level13.getD 3348 dflt) &&
    !graphPlanarDecision (level13.getD 3348 dflt)) = true := by
  decide +kernel

theorem props13_3349 : (graphEndpointDecision (level13.getD 3349 dflt) && connCheck (level13.getD 3349 dflt) &&
    !graphPlanarDecision (level13.getD 3349 dflt)) = true := by
  decide +kernel

theorem props13_chunk334 : ∀ i ∈ List.range' 3340 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3340 ∨ i = 3341 ∨ i = 3342 ∨ i = 3343 ∨ i = 3344 ∨ i = 3345 ∨ i = 3346 ∨ i = 3347 ∨ i = 3348 ∨ i = 3349 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3340, props13_3341, props13_3342, props13_3343, props13_3344, props13_3345, props13_3346, props13_3347, props13_3348, props13_3349]

end SymPlGH.Paper.Census
