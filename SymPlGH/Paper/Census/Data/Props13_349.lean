module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3490 : (graphEndpointDecision (level13.getD 3490 dflt) && connCheck (level13.getD 3490 dflt) &&
    !graphPlanarDecision (level13.getD 3490 dflt)) = true := by
  decide +kernel

theorem props13_3491 : (graphEndpointDecision (level13.getD 3491 dflt) && connCheck (level13.getD 3491 dflt) &&
    !graphPlanarDecision (level13.getD 3491 dflt)) = true := by
  decide +kernel

theorem props13_3492 : (graphEndpointDecision (level13.getD 3492 dflt) && connCheck (level13.getD 3492 dflt) &&
    !graphPlanarDecision (level13.getD 3492 dflt)) = true := by
  decide +kernel

theorem props13_3493 : (graphEndpointDecision (level13.getD 3493 dflt) && connCheck (level13.getD 3493 dflt) &&
    !graphPlanarDecision (level13.getD 3493 dflt)) = true := by
  decide +kernel

theorem props13_3494 : (graphEndpointDecision (level13.getD 3494 dflt) && connCheck (level13.getD 3494 dflt) &&
    !graphPlanarDecision (level13.getD 3494 dflt)) = true := by
  decide +kernel

theorem props13_3495 : (graphEndpointDecision (level13.getD 3495 dflt) && connCheck (level13.getD 3495 dflt) &&
    !graphPlanarDecision (level13.getD 3495 dflt)) = true := by
  decide +kernel

theorem props13_3496 : (graphEndpointDecision (level13.getD 3496 dflt) && connCheck (level13.getD 3496 dflt) &&
    !graphPlanarDecision (level13.getD 3496 dflt)) = true := by
  decide +kernel

theorem props13_3497 : (graphEndpointDecision (level13.getD 3497 dflt) && connCheck (level13.getD 3497 dflt) &&
    !graphPlanarDecision (level13.getD 3497 dflt)) = true := by
  decide +kernel

theorem props13_3498 : (graphEndpointDecision (level13.getD 3498 dflt) && connCheck (level13.getD 3498 dflt) &&
    !graphPlanarDecision (level13.getD 3498 dflt)) = true := by
  decide +kernel

theorem props13_3499 : (graphEndpointDecision (level13.getD 3499 dflt) && connCheck (level13.getD 3499 dflt) &&
    !graphPlanarDecision (level13.getD 3499 dflt)) = true := by
  decide +kernel

theorem props13_chunk349 : ∀ i ∈ List.range' 3490 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3490 ∨ i = 3491 ∨ i = 3492 ∨ i = 3493 ∨ i = 3494 ∨ i = 3495 ∨ i = 3496 ∨ i = 3497 ∨ i = 3498 ∨ i = 3499 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3490, props13_3491, props13_3492, props13_3493, props13_3494, props13_3495, props13_3496, props13_3497, props13_3498, props13_3499]

end SymPlGH.Paper.Census
