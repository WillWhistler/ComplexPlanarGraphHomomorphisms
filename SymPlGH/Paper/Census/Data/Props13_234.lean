module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2340 : (graphEndpointDecision (level13.getD 2340 dflt) && connCheck (level13.getD 2340 dflt) &&
    !graphPlanarDecision (level13.getD 2340 dflt)) = true := by
  decide +kernel

theorem props13_2341 : (graphEndpointDecision (level13.getD 2341 dflt) && connCheck (level13.getD 2341 dflt) &&
    !graphPlanarDecision (level13.getD 2341 dflt)) = true := by
  decide +kernel

theorem props13_2342 : (graphEndpointDecision (level13.getD 2342 dflt) && connCheck (level13.getD 2342 dflt) &&
    !graphPlanarDecision (level13.getD 2342 dflt)) = true := by
  decide +kernel

theorem props13_2343 : (graphEndpointDecision (level13.getD 2343 dflt) && connCheck (level13.getD 2343 dflt) &&
    !graphPlanarDecision (level13.getD 2343 dflt)) = true := by
  decide +kernel

theorem props13_2344 : (graphEndpointDecision (level13.getD 2344 dflt) && connCheck (level13.getD 2344 dflt) &&
    !graphPlanarDecision (level13.getD 2344 dflt)) = true := by
  decide +kernel

theorem props13_2345 : (graphEndpointDecision (level13.getD 2345 dflt) && connCheck (level13.getD 2345 dflt) &&
    !graphPlanarDecision (level13.getD 2345 dflt)) = true := by
  decide +kernel

theorem props13_2346 : (graphEndpointDecision (level13.getD 2346 dflt) && connCheck (level13.getD 2346 dflt) &&
    !graphPlanarDecision (level13.getD 2346 dflt)) = true := by
  decide +kernel

theorem props13_2347 : (graphEndpointDecision (level13.getD 2347 dflt) && connCheck (level13.getD 2347 dflt) &&
    !graphPlanarDecision (level13.getD 2347 dflt)) = true := by
  decide +kernel

theorem props13_2348 : (graphEndpointDecision (level13.getD 2348 dflt) && connCheck (level13.getD 2348 dflt) &&
    !graphPlanarDecision (level13.getD 2348 dflt)) = true := by
  decide +kernel

theorem props13_2349 : (graphEndpointDecision (level13.getD 2349 dflt) && connCheck (level13.getD 2349 dflt) &&
    !graphPlanarDecision (level13.getD 2349 dflt)) = true := by
  decide +kernel

theorem props13_chunk234 : ∀ i ∈ List.range' 2340 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2340 ∨ i = 2341 ∨ i = 2342 ∨ i = 2343 ∨ i = 2344 ∨ i = 2345 ∨ i = 2346 ∨ i = 2347 ∨ i = 2348 ∨ i = 2349 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2340, props13_2341, props13_2342, props13_2343, props13_2344, props13_2345, props13_2346, props13_2347, props13_2348, props13_2349]

end SymPlGH.Paper.Census
