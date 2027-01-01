module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2690 : (graphEndpointDecision (level13.getD 2690 dflt) && connCheck (level13.getD 2690 dflt) &&
    !graphPlanarDecision (level13.getD 2690 dflt)) = true := by
  decide +kernel

theorem props13_2691 : (graphEndpointDecision (level13.getD 2691 dflt) && connCheck (level13.getD 2691 dflt) &&
    !graphPlanarDecision (level13.getD 2691 dflt)) = true := by
  decide +kernel

theorem props13_2692 : (graphEndpointDecision (level13.getD 2692 dflt) && connCheck (level13.getD 2692 dflt) &&
    !graphPlanarDecision (level13.getD 2692 dflt)) = true := by
  decide +kernel

theorem props13_2693 : (graphEndpointDecision (level13.getD 2693 dflt) && connCheck (level13.getD 2693 dflt) &&
    !graphPlanarDecision (level13.getD 2693 dflt)) = true := by
  decide +kernel

theorem props13_2694 : (graphEndpointDecision (level13.getD 2694 dflt) && connCheck (level13.getD 2694 dflt) &&
    !graphPlanarDecision (level13.getD 2694 dflt)) = true := by
  decide +kernel

theorem props13_2695 : (graphEndpointDecision (level13.getD 2695 dflt) && connCheck (level13.getD 2695 dflt) &&
    !graphPlanarDecision (level13.getD 2695 dflt)) = true := by
  decide +kernel

theorem props13_2696 : (graphEndpointDecision (level13.getD 2696 dflt) && connCheck (level13.getD 2696 dflt) &&
    !graphPlanarDecision (level13.getD 2696 dflt)) = true := by
  decide +kernel

theorem props13_2697 : (graphEndpointDecision (level13.getD 2697 dflt) && connCheck (level13.getD 2697 dflt) &&
    !graphPlanarDecision (level13.getD 2697 dflt)) = true := by
  decide +kernel

theorem props13_2698 : (graphEndpointDecision (level13.getD 2698 dflt) && connCheck (level13.getD 2698 dflt) &&
    !graphPlanarDecision (level13.getD 2698 dflt)) = true := by
  decide +kernel

theorem props13_2699 : (graphEndpointDecision (level13.getD 2699 dflt) && connCheck (level13.getD 2699 dflt) &&
    !graphPlanarDecision (level13.getD 2699 dflt)) = true := by
  decide +kernel

theorem props13_chunk269 : ∀ i ∈ List.range' 2690 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2690 ∨ i = 2691 ∨ i = 2692 ∨ i = 2693 ∨ i = 2694 ∨ i = 2695 ∨ i = 2696 ∨ i = 2697 ∨ i = 2698 ∨ i = 2699 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2690, props13_2691, props13_2692, props13_2693, props13_2694, props13_2695, props13_2696, props13_2697, props13_2698, props13_2699]

end SymPlGH.Paper.Census
