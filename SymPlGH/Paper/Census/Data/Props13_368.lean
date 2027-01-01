module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3680 : (graphEndpointDecision (level13.getD 3680 dflt) && connCheck (level13.getD 3680 dflt) &&
    !graphPlanarDecision (level13.getD 3680 dflt)) = true := by
  decide +kernel

theorem props13_3681 : (graphEndpointDecision (level13.getD 3681 dflt) && connCheck (level13.getD 3681 dflt) &&
    !graphPlanarDecision (level13.getD 3681 dflt)) = true := by
  decide +kernel

theorem props13_3682 : (graphEndpointDecision (level13.getD 3682 dflt) && connCheck (level13.getD 3682 dflt) &&
    !graphPlanarDecision (level13.getD 3682 dflt)) = true := by
  decide +kernel

theorem props13_3683 : (graphEndpointDecision (level13.getD 3683 dflt) && connCheck (level13.getD 3683 dflt) &&
    !graphPlanarDecision (level13.getD 3683 dflt)) = true := by
  decide +kernel

theorem props13_3684 : (graphEndpointDecision (level13.getD 3684 dflt) && connCheck (level13.getD 3684 dflt) &&
    !graphPlanarDecision (level13.getD 3684 dflt)) = true := by
  decide +kernel

theorem props13_3685 : (graphEndpointDecision (level13.getD 3685 dflt) && connCheck (level13.getD 3685 dflt) &&
    !graphPlanarDecision (level13.getD 3685 dflt)) = true := by
  decide +kernel

theorem props13_3686 : (graphEndpointDecision (level13.getD 3686 dflt) && connCheck (level13.getD 3686 dflt) &&
    !graphPlanarDecision (level13.getD 3686 dflt)) = true := by
  decide +kernel

theorem props13_3687 : (graphEndpointDecision (level13.getD 3687 dflt) && connCheck (level13.getD 3687 dflt) &&
    !graphPlanarDecision (level13.getD 3687 dflt)) = true := by
  decide +kernel

theorem props13_3688 : (graphEndpointDecision (level13.getD 3688 dflt) && connCheck (level13.getD 3688 dflt) &&
    !graphPlanarDecision (level13.getD 3688 dflt)) = true := by
  decide +kernel

theorem props13_3689 : (graphEndpointDecision (level13.getD 3689 dflt) && connCheck (level13.getD 3689 dflt) &&
    !graphPlanarDecision (level13.getD 3689 dflt)) = true := by
  decide +kernel

theorem props13_chunk368 : ∀ i ∈ List.range' 3680 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3680 ∨ i = 3681 ∨ i = 3682 ∨ i = 3683 ∨ i = 3684 ∨ i = 3685 ∨ i = 3686 ∨ i = 3687 ∨ i = 3688 ∨ i = 3689 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3680, props13_3681, props13_3682, props13_3683, props13_3684, props13_3685, props13_3686, props13_3687, props13_3688, props13_3689]

end SymPlGH.Paper.Census
