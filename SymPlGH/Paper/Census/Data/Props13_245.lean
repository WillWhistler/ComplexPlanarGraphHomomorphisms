module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2450 : (graphEndpointDecision (level13.getD 2450 dflt) && connCheck (level13.getD 2450 dflt) &&
    !graphPlanarDecision (level13.getD 2450 dflt)) = true := by
  decide +kernel

theorem props13_2451 : (graphEndpointDecision (level13.getD 2451 dflt) && connCheck (level13.getD 2451 dflt) &&
    !graphPlanarDecision (level13.getD 2451 dflt)) = true := by
  decide +kernel

theorem props13_2452 : (graphEndpointDecision (level13.getD 2452 dflt) && connCheck (level13.getD 2452 dflt) &&
    !graphPlanarDecision (level13.getD 2452 dflt)) = true := by
  decide +kernel

theorem props13_2453 : (graphEndpointDecision (level13.getD 2453 dflt) && connCheck (level13.getD 2453 dflt) &&
    !graphPlanarDecision (level13.getD 2453 dflt)) = true := by
  decide +kernel

theorem props13_2454 : (graphEndpointDecision (level13.getD 2454 dflt) && connCheck (level13.getD 2454 dflt) &&
    !graphPlanarDecision (level13.getD 2454 dflt)) = true := by
  decide +kernel

theorem props13_2455 : (graphEndpointDecision (level13.getD 2455 dflt) && connCheck (level13.getD 2455 dflt) &&
    !graphPlanarDecision (level13.getD 2455 dflt)) = true := by
  decide +kernel

theorem props13_2456 : (graphEndpointDecision (level13.getD 2456 dflt) && connCheck (level13.getD 2456 dflt) &&
    !graphPlanarDecision (level13.getD 2456 dflt)) = true := by
  decide +kernel

theorem props13_2457 : (graphEndpointDecision (level13.getD 2457 dflt) && connCheck (level13.getD 2457 dflt) &&
    !graphPlanarDecision (level13.getD 2457 dflt)) = true := by
  decide +kernel

theorem props13_2458 : (graphEndpointDecision (level13.getD 2458 dflt) && connCheck (level13.getD 2458 dflt) &&
    !graphPlanarDecision (level13.getD 2458 dflt)) = true := by
  decide +kernel

theorem props13_2459 : (graphEndpointDecision (level13.getD 2459 dflt) && connCheck (level13.getD 2459 dflt) &&
    !graphPlanarDecision (level13.getD 2459 dflt)) = true := by
  decide +kernel

theorem props13_chunk245 : ∀ i ∈ List.range' 2450 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2450 ∨ i = 2451 ∨ i = 2452 ∨ i = 2453 ∨ i = 2454 ∨ i = 2455 ∨ i = 2456 ∨ i = 2457 ∨ i = 2458 ∨ i = 2459 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2450, props13_2451, props13_2452, props13_2453, props13_2454, props13_2455, props13_2456, props13_2457, props13_2458, props13_2459]

end SymPlGH.Paper.Census
