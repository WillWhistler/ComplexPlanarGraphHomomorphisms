module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3500 : (graphEndpointDecision (level13.getD 3500 dflt) && connCheck (level13.getD 3500 dflt) &&
    !graphPlanarDecision (level13.getD 3500 dflt)) = true := by
  decide +kernel

theorem props13_3501 : (graphEndpointDecision (level13.getD 3501 dflt) && connCheck (level13.getD 3501 dflt) &&
    !graphPlanarDecision (level13.getD 3501 dflt)) = true := by
  decide +kernel

theorem props13_3502 : (graphEndpointDecision (level13.getD 3502 dflt) && connCheck (level13.getD 3502 dflt) &&
    !graphPlanarDecision (level13.getD 3502 dflt)) = true := by
  decide +kernel

theorem props13_3503 : (graphEndpointDecision (level13.getD 3503 dflt) && connCheck (level13.getD 3503 dflt) &&
    !graphPlanarDecision (level13.getD 3503 dflt)) = true := by
  decide +kernel

theorem props13_3504 : (graphEndpointDecision (level13.getD 3504 dflt) && connCheck (level13.getD 3504 dflt) &&
    !graphPlanarDecision (level13.getD 3504 dflt)) = true := by
  decide +kernel

theorem props13_3505 : (graphEndpointDecision (level13.getD 3505 dflt) && connCheck (level13.getD 3505 dflt) &&
    !graphPlanarDecision (level13.getD 3505 dflt)) = true := by
  decide +kernel

theorem props13_3506 : (graphEndpointDecision (level13.getD 3506 dflt) && connCheck (level13.getD 3506 dflt) &&
    !graphPlanarDecision (level13.getD 3506 dflt)) = true := by
  decide +kernel

theorem props13_3507 : (graphEndpointDecision (level13.getD 3507 dflt) && connCheck (level13.getD 3507 dflt) &&
    !graphPlanarDecision (level13.getD 3507 dflt)) = true := by
  decide +kernel

theorem props13_3508 : (graphEndpointDecision (level13.getD 3508 dflt) && connCheck (level13.getD 3508 dflt) &&
    !graphPlanarDecision (level13.getD 3508 dflt)) = true := by
  decide +kernel

theorem props13_3509 : (graphEndpointDecision (level13.getD 3509 dflt) && connCheck (level13.getD 3509 dflt) &&
    !graphPlanarDecision (level13.getD 3509 dflt)) = true := by
  decide +kernel

theorem props13_chunk350 : ∀ i ∈ List.range' 3500 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3500 ∨ i = 3501 ∨ i = 3502 ∨ i = 3503 ∨ i = 3504 ∨ i = 3505 ∨ i = 3506 ∨ i = 3507 ∨ i = 3508 ∨ i = 3509 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3500, props13_3501, props13_3502, props13_3503, props13_3504, props13_3505, props13_3506, props13_3507, props13_3508, props13_3509]

end SymPlGH.Paper.Census
