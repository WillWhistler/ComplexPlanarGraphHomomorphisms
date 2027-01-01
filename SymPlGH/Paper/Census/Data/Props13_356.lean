module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3560 : (graphEndpointDecision (level13.getD 3560 dflt) && connCheck (level13.getD 3560 dflt) &&
    !graphPlanarDecision (level13.getD 3560 dflt)) = true := by
  decide +kernel

theorem props13_3561 : (graphEndpointDecision (level13.getD 3561 dflt) && connCheck (level13.getD 3561 dflt) &&
    !graphPlanarDecision (level13.getD 3561 dflt)) = true := by
  decide +kernel

theorem props13_3562 : (graphEndpointDecision (level13.getD 3562 dflt) && connCheck (level13.getD 3562 dflt) &&
    !graphPlanarDecision (level13.getD 3562 dflt)) = true := by
  decide +kernel

theorem props13_3563 : (graphEndpointDecision (level13.getD 3563 dflt) && connCheck (level13.getD 3563 dflt) &&
    !graphPlanarDecision (level13.getD 3563 dflt)) = true := by
  decide +kernel

theorem props13_3564 : (graphEndpointDecision (level13.getD 3564 dflt) && connCheck (level13.getD 3564 dflt) &&
    !graphPlanarDecision (level13.getD 3564 dflt)) = true := by
  decide +kernel

theorem props13_3565 : (graphEndpointDecision (level13.getD 3565 dflt) && connCheck (level13.getD 3565 dflt) &&
    !graphPlanarDecision (level13.getD 3565 dflt)) = true := by
  decide +kernel

theorem props13_3566 : (graphEndpointDecision (level13.getD 3566 dflt) && connCheck (level13.getD 3566 dflt) &&
    !graphPlanarDecision (level13.getD 3566 dflt)) = true := by
  decide +kernel

theorem props13_3567 : (graphEndpointDecision (level13.getD 3567 dflt) && connCheck (level13.getD 3567 dflt) &&
    !graphPlanarDecision (level13.getD 3567 dflt)) = true := by
  decide +kernel

theorem props13_3568 : (graphEndpointDecision (level13.getD 3568 dflt) && connCheck (level13.getD 3568 dflt) &&
    !graphPlanarDecision (level13.getD 3568 dflt)) = true := by
  decide +kernel

theorem props13_3569 : (graphEndpointDecision (level13.getD 3569 dflt) && connCheck (level13.getD 3569 dflt) &&
    !graphPlanarDecision (level13.getD 3569 dflt)) = true := by
  decide +kernel

theorem props13_chunk356 : ∀ i ∈ List.range' 3560 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3560 ∨ i = 3561 ∨ i = 3562 ∨ i = 3563 ∨ i = 3564 ∨ i = 3565 ∨ i = 3566 ∨ i = 3567 ∨ i = 3568 ∨ i = 3569 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3560, props13_3561, props13_3562, props13_3563, props13_3564, props13_3565, props13_3566, props13_3567, props13_3568, props13_3569]

end SymPlGH.Paper.Census
