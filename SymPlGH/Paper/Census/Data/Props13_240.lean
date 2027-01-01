module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2400 : (graphEndpointDecision (level13.getD 2400 dflt) && connCheck (level13.getD 2400 dflt) &&
    !graphPlanarDecision (level13.getD 2400 dflt)) = true := by
  decide +kernel

theorem props13_2401 : (graphEndpointDecision (level13.getD 2401 dflt) && connCheck (level13.getD 2401 dflt) &&
    !graphPlanarDecision (level13.getD 2401 dflt)) = true := by
  decide +kernel

theorem props13_2402 : (graphEndpointDecision (level13.getD 2402 dflt) && connCheck (level13.getD 2402 dflt) &&
    !graphPlanarDecision (level13.getD 2402 dflt)) = true := by
  decide +kernel

theorem props13_2403 : (graphEndpointDecision (level13.getD 2403 dflt) && connCheck (level13.getD 2403 dflt) &&
    !graphPlanarDecision (level13.getD 2403 dflt)) = true := by
  decide +kernel

theorem props13_2404 : (graphEndpointDecision (level13.getD 2404 dflt) && connCheck (level13.getD 2404 dflt) &&
    !graphPlanarDecision (level13.getD 2404 dflt)) = true := by
  decide +kernel

theorem props13_2405 : (graphEndpointDecision (level13.getD 2405 dflt) && connCheck (level13.getD 2405 dflt) &&
    !graphPlanarDecision (level13.getD 2405 dflt)) = true := by
  decide +kernel

theorem props13_2406 : (graphEndpointDecision (level13.getD 2406 dflt) && connCheck (level13.getD 2406 dflt) &&
    !graphPlanarDecision (level13.getD 2406 dflt)) = true := by
  decide +kernel

theorem props13_2407 : (graphEndpointDecision (level13.getD 2407 dflt) && connCheck (level13.getD 2407 dflt) &&
    !graphPlanarDecision (level13.getD 2407 dflt)) = true := by
  decide +kernel

theorem props13_2408 : (graphEndpointDecision (level13.getD 2408 dflt) && connCheck (level13.getD 2408 dflt) &&
    !graphPlanarDecision (level13.getD 2408 dflt)) = true := by
  decide +kernel

theorem props13_2409 : (graphEndpointDecision (level13.getD 2409 dflt) && connCheck (level13.getD 2409 dflt) &&
    !graphPlanarDecision (level13.getD 2409 dflt)) = true := by
  decide +kernel

theorem props13_chunk240 : ∀ i ∈ List.range' 2400 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2400 ∨ i = 2401 ∨ i = 2402 ∨ i = 2403 ∨ i = 2404 ∨ i = 2405 ∨ i = 2406 ∨ i = 2407 ∨ i = 2408 ∨ i = 2409 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2400, props13_2401, props13_2402, props13_2403, props13_2404, props13_2405, props13_2406, props13_2407, props13_2408, props13_2409]

end SymPlGH.Paper.Census
