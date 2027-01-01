module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2500 : (graphEndpointDecision (level13.getD 2500 dflt) && connCheck (level13.getD 2500 dflt) &&
    !graphPlanarDecision (level13.getD 2500 dflt)) = true := by
  decide +kernel

theorem props13_2501 : (graphEndpointDecision (level13.getD 2501 dflt) && connCheck (level13.getD 2501 dflt) &&
    !graphPlanarDecision (level13.getD 2501 dflt)) = true := by
  decide +kernel

theorem props13_2502 : (graphEndpointDecision (level13.getD 2502 dflt) && connCheck (level13.getD 2502 dflt) &&
    !graphPlanarDecision (level13.getD 2502 dflt)) = true := by
  decide +kernel

theorem props13_2503 : (graphEndpointDecision (level13.getD 2503 dflt) && connCheck (level13.getD 2503 dflt) &&
    !graphPlanarDecision (level13.getD 2503 dflt)) = true := by
  decide +kernel

theorem props13_2504 : (graphEndpointDecision (level13.getD 2504 dflt) && connCheck (level13.getD 2504 dflt) &&
    !graphPlanarDecision (level13.getD 2504 dflt)) = true := by
  decide +kernel

theorem props13_2505 : (graphEndpointDecision (level13.getD 2505 dflt) && connCheck (level13.getD 2505 dflt) &&
    !graphPlanarDecision (level13.getD 2505 dflt)) = true := by
  decide +kernel

theorem props13_2506 : (graphEndpointDecision (level13.getD 2506 dflt) && connCheck (level13.getD 2506 dflt) &&
    !graphPlanarDecision (level13.getD 2506 dflt)) = true := by
  decide +kernel

theorem props13_2507 : (graphEndpointDecision (level13.getD 2507 dflt) && connCheck (level13.getD 2507 dflt) &&
    !graphPlanarDecision (level13.getD 2507 dflt)) = true := by
  decide +kernel

theorem props13_2508 : (graphEndpointDecision (level13.getD 2508 dflt) && connCheck (level13.getD 2508 dflt) &&
    !graphPlanarDecision (level13.getD 2508 dflt)) = true := by
  decide +kernel

theorem props13_2509 : (graphEndpointDecision (level13.getD 2509 dflt) && connCheck (level13.getD 2509 dflt) &&
    !graphPlanarDecision (level13.getD 2509 dflt)) = true := by
  decide +kernel

theorem props13_chunk250 : ∀ i ∈ List.range' 2500 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2500 ∨ i = 2501 ∨ i = 2502 ∨ i = 2503 ∨ i = 2504 ∨ i = 2505 ∨ i = 2506 ∨ i = 2507 ∨ i = 2508 ∨ i = 2509 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2500, props13_2501, props13_2502, props13_2503, props13_2504, props13_2505, props13_2506, props13_2507, props13_2508, props13_2509]

end SymPlGH.Paper.Census
