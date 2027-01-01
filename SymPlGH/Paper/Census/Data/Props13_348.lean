module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3480 : (graphEndpointDecision (level13.getD 3480 dflt) && connCheck (level13.getD 3480 dflt) &&
    !graphPlanarDecision (level13.getD 3480 dflt)) = true := by
  decide +kernel

theorem props13_3481 : (graphEndpointDecision (level13.getD 3481 dflt) && connCheck (level13.getD 3481 dflt) &&
    !graphPlanarDecision (level13.getD 3481 dflt)) = true := by
  decide +kernel

theorem props13_3482 : (graphEndpointDecision (level13.getD 3482 dflt) && connCheck (level13.getD 3482 dflt) &&
    !graphPlanarDecision (level13.getD 3482 dflt)) = true := by
  decide +kernel

theorem props13_3483 : (graphEndpointDecision (level13.getD 3483 dflt) && connCheck (level13.getD 3483 dflt) &&
    !graphPlanarDecision (level13.getD 3483 dflt)) = true := by
  decide +kernel

theorem props13_3484 : (graphEndpointDecision (level13.getD 3484 dflt) && connCheck (level13.getD 3484 dflt) &&
    !graphPlanarDecision (level13.getD 3484 dflt)) = true := by
  decide +kernel

theorem props13_3485 : (graphEndpointDecision (level13.getD 3485 dflt) && connCheck (level13.getD 3485 dflt) &&
    !graphPlanarDecision (level13.getD 3485 dflt)) = true := by
  decide +kernel

theorem props13_3486 : (graphEndpointDecision (level13.getD 3486 dflt) && connCheck (level13.getD 3486 dflt) &&
    !graphPlanarDecision (level13.getD 3486 dflt)) = true := by
  decide +kernel

theorem props13_3487 : (graphEndpointDecision (level13.getD 3487 dflt) && connCheck (level13.getD 3487 dflt) &&
    !graphPlanarDecision (level13.getD 3487 dflt)) = true := by
  decide +kernel

theorem props13_3488 : (graphEndpointDecision (level13.getD 3488 dflt) && connCheck (level13.getD 3488 dflt) &&
    !graphPlanarDecision (level13.getD 3488 dflt)) = true := by
  decide +kernel

theorem props13_3489 : (graphEndpointDecision (level13.getD 3489 dflt) && connCheck (level13.getD 3489 dflt) &&
    !graphPlanarDecision (level13.getD 3489 dflt)) = true := by
  decide +kernel

theorem props13_chunk348 : ∀ i ∈ List.range' 3480 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3480 ∨ i = 3481 ∨ i = 3482 ∨ i = 3483 ∨ i = 3484 ∨ i = 3485 ∨ i = 3486 ∨ i = 3487 ∨ i = 3488 ∨ i = 3489 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3480, props13_3481, props13_3482, props13_3483, props13_3484, props13_3485, props13_3486, props13_3487, props13_3488, props13_3489]

end SymPlGH.Paper.Census
