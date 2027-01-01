module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3570 : (graphEndpointDecision (level13.getD 3570 dflt) && connCheck (level13.getD 3570 dflt) &&
    !graphPlanarDecision (level13.getD 3570 dflt)) = true := by
  decide +kernel

theorem props13_3571 : (graphEndpointDecision (level13.getD 3571 dflt) && connCheck (level13.getD 3571 dflt) &&
    !graphPlanarDecision (level13.getD 3571 dflt)) = true := by
  decide +kernel

theorem props13_3572 : (graphEndpointDecision (level13.getD 3572 dflt) && connCheck (level13.getD 3572 dflt) &&
    !graphPlanarDecision (level13.getD 3572 dflt)) = true := by
  decide +kernel

theorem props13_3573 : (graphEndpointDecision (level13.getD 3573 dflt) && connCheck (level13.getD 3573 dflt) &&
    !graphPlanarDecision (level13.getD 3573 dflt)) = true := by
  decide +kernel

theorem props13_3574 : (graphEndpointDecision (level13.getD 3574 dflt) && connCheck (level13.getD 3574 dflt) &&
    !graphPlanarDecision (level13.getD 3574 dflt)) = true := by
  decide +kernel

theorem props13_3575 : (graphEndpointDecision (level13.getD 3575 dflt) && connCheck (level13.getD 3575 dflt) &&
    !graphPlanarDecision (level13.getD 3575 dflt)) = true := by
  decide +kernel

theorem props13_3576 : (graphEndpointDecision (level13.getD 3576 dflt) && connCheck (level13.getD 3576 dflt) &&
    !graphPlanarDecision (level13.getD 3576 dflt)) = true := by
  decide +kernel

theorem props13_3577 : (graphEndpointDecision (level13.getD 3577 dflt) && connCheck (level13.getD 3577 dflt) &&
    !graphPlanarDecision (level13.getD 3577 dflt)) = true := by
  decide +kernel

theorem props13_3578 : (graphEndpointDecision (level13.getD 3578 dflt) && connCheck (level13.getD 3578 dflt) &&
    !graphPlanarDecision (level13.getD 3578 dflt)) = true := by
  decide +kernel

theorem props13_3579 : (graphEndpointDecision (level13.getD 3579 dflt) && connCheck (level13.getD 3579 dflt) &&
    !graphPlanarDecision (level13.getD 3579 dflt)) = true := by
  decide +kernel

theorem props13_chunk357 : ∀ i ∈ List.range' 3570 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3570 ∨ i = 3571 ∨ i = 3572 ∨ i = 3573 ∨ i = 3574 ∨ i = 3575 ∨ i = 3576 ∨ i = 3577 ∨ i = 3578 ∨ i = 3579 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3570, props13_3571, props13_3572, props13_3573, props13_3574, props13_3575, props13_3576, props13_3577, props13_3578, props13_3579]

end SymPlGH.Paper.Census
