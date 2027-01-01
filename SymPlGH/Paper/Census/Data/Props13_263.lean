module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2630 : (graphEndpointDecision (level13.getD 2630 dflt) && connCheck (level13.getD 2630 dflt) &&
    !graphPlanarDecision (level13.getD 2630 dflt)) = true := by
  decide +kernel

theorem props13_2631 : (graphEndpointDecision (level13.getD 2631 dflt) && connCheck (level13.getD 2631 dflt) &&
    !graphPlanarDecision (level13.getD 2631 dflt)) = true := by
  decide +kernel

theorem props13_2632 : (graphEndpointDecision (level13.getD 2632 dflt) && connCheck (level13.getD 2632 dflt) &&
    !graphPlanarDecision (level13.getD 2632 dflt)) = true := by
  decide +kernel

theorem props13_2633 : (graphEndpointDecision (level13.getD 2633 dflt) && connCheck (level13.getD 2633 dflt) &&
    !graphPlanarDecision (level13.getD 2633 dflt)) = true := by
  decide +kernel

theorem props13_2634 : (graphEndpointDecision (level13.getD 2634 dflt) && connCheck (level13.getD 2634 dflt) &&
    !graphPlanarDecision (level13.getD 2634 dflt)) = true := by
  decide +kernel

theorem props13_2635 : (graphEndpointDecision (level13.getD 2635 dflt) && connCheck (level13.getD 2635 dflt) &&
    !graphPlanarDecision (level13.getD 2635 dflt)) = true := by
  decide +kernel

theorem props13_2636 : (graphEndpointDecision (level13.getD 2636 dflt) && connCheck (level13.getD 2636 dflt) &&
    !graphPlanarDecision (level13.getD 2636 dflt)) = true := by
  decide +kernel

theorem props13_2637 : (graphEndpointDecision (level13.getD 2637 dflt) && connCheck (level13.getD 2637 dflt) &&
    !graphPlanarDecision (level13.getD 2637 dflt)) = true := by
  decide +kernel

theorem props13_2638 : (graphEndpointDecision (level13.getD 2638 dflt) && connCheck (level13.getD 2638 dflt) &&
    !graphPlanarDecision (level13.getD 2638 dflt)) = true := by
  decide +kernel

theorem props13_2639 : (graphEndpointDecision (level13.getD 2639 dflt) && connCheck (level13.getD 2639 dflt) &&
    !graphPlanarDecision (level13.getD 2639 dflt)) = true := by
  decide +kernel

theorem props13_chunk263 : ∀ i ∈ List.range' 2630 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2630 ∨ i = 2631 ∨ i = 2632 ∨ i = 2633 ∨ i = 2634 ∨ i = 2635 ∨ i = 2636 ∨ i = 2637 ∨ i = 2638 ∨ i = 2639 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2630, props13_2631, props13_2632, props13_2633, props13_2634, props13_2635, props13_2636, props13_2637, props13_2638, props13_2639]

end SymPlGH.Paper.Census
