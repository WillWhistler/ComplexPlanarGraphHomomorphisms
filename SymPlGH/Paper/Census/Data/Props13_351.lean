module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3510 : (graphEndpointDecision (level13.getD 3510 dflt) && connCheck (level13.getD 3510 dflt) &&
    !graphPlanarDecision (level13.getD 3510 dflt)) = true := by
  decide +kernel

theorem props13_3511 : (graphEndpointDecision (level13.getD 3511 dflt) && connCheck (level13.getD 3511 dflt) &&
    !graphPlanarDecision (level13.getD 3511 dflt)) = true := by
  decide +kernel

theorem props13_3512 : (graphEndpointDecision (level13.getD 3512 dflt) && connCheck (level13.getD 3512 dflt) &&
    !graphPlanarDecision (level13.getD 3512 dflt)) = true := by
  decide +kernel

theorem props13_3513 : (graphEndpointDecision (level13.getD 3513 dflt) && connCheck (level13.getD 3513 dflt) &&
    !graphPlanarDecision (level13.getD 3513 dflt)) = true := by
  decide +kernel

theorem props13_3514 : (graphEndpointDecision (level13.getD 3514 dflt) && connCheck (level13.getD 3514 dflt) &&
    !graphPlanarDecision (level13.getD 3514 dflt)) = true := by
  decide +kernel

theorem props13_3515 : (graphEndpointDecision (level13.getD 3515 dflt) && connCheck (level13.getD 3515 dflt) &&
    !graphPlanarDecision (level13.getD 3515 dflt)) = true := by
  decide +kernel

theorem props13_3516 : (graphEndpointDecision (level13.getD 3516 dflt) && connCheck (level13.getD 3516 dflt) &&
    !graphPlanarDecision (level13.getD 3516 dflt)) = true := by
  decide +kernel

theorem props13_3517 : (graphEndpointDecision (level13.getD 3517 dflt) && connCheck (level13.getD 3517 dflt) &&
    !graphPlanarDecision (level13.getD 3517 dflt)) = true := by
  decide +kernel

theorem props13_3518 : (graphEndpointDecision (level13.getD 3518 dflt) && connCheck (level13.getD 3518 dflt) &&
    !graphPlanarDecision (level13.getD 3518 dflt)) = true := by
  decide +kernel

theorem props13_3519 : (graphEndpointDecision (level13.getD 3519 dflt) && connCheck (level13.getD 3519 dflt) &&
    !graphPlanarDecision (level13.getD 3519 dflt)) = true := by
  decide +kernel

theorem props13_chunk351 : ∀ i ∈ List.range' 3510 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3510 ∨ i = 3511 ∨ i = 3512 ∨ i = 3513 ∨ i = 3514 ∨ i = 3515 ∨ i = 3516 ∨ i = 3517 ∨ i = 3518 ∨ i = 3519 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3510, props13_3511, props13_3512, props13_3513, props13_3514, props13_3515, props13_3516, props13_3517, props13_3518, props13_3519]

end SymPlGH.Paper.Census
