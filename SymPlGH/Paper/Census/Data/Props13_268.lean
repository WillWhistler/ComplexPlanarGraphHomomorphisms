module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2680 : (graphEndpointDecision (level13.getD 2680 dflt) && connCheck (level13.getD 2680 dflt) &&
    !graphPlanarDecision (level13.getD 2680 dflt)) = true := by
  decide +kernel

theorem props13_2681 : (graphEndpointDecision (level13.getD 2681 dflt) && connCheck (level13.getD 2681 dflt) &&
    !graphPlanarDecision (level13.getD 2681 dflt)) = true := by
  decide +kernel

theorem props13_2682 : (graphEndpointDecision (level13.getD 2682 dflt) && connCheck (level13.getD 2682 dflt) &&
    !graphPlanarDecision (level13.getD 2682 dflt)) = true := by
  decide +kernel

theorem props13_2683 : (graphEndpointDecision (level13.getD 2683 dflt) && connCheck (level13.getD 2683 dflt) &&
    !graphPlanarDecision (level13.getD 2683 dflt)) = true := by
  decide +kernel

theorem props13_2684 : (graphEndpointDecision (level13.getD 2684 dflt) && connCheck (level13.getD 2684 dflt) &&
    !graphPlanarDecision (level13.getD 2684 dflt)) = true := by
  decide +kernel

theorem props13_2685 : (graphEndpointDecision (level13.getD 2685 dflt) && connCheck (level13.getD 2685 dflt) &&
    !graphPlanarDecision (level13.getD 2685 dflt)) = true := by
  decide +kernel

theorem props13_2686 : (graphEndpointDecision (level13.getD 2686 dflt) && connCheck (level13.getD 2686 dflt) &&
    !graphPlanarDecision (level13.getD 2686 dflt)) = true := by
  decide +kernel

theorem props13_2687 : (graphEndpointDecision (level13.getD 2687 dflt) && connCheck (level13.getD 2687 dflt) &&
    !graphPlanarDecision (level13.getD 2687 dflt)) = true := by
  decide +kernel

theorem props13_2688 : (graphEndpointDecision (level13.getD 2688 dflt) && connCheck (level13.getD 2688 dflt) &&
    !graphPlanarDecision (level13.getD 2688 dflt)) = true := by
  decide +kernel

theorem props13_2689 : (graphEndpointDecision (level13.getD 2689 dflt) && connCheck (level13.getD 2689 dflt) &&
    !graphPlanarDecision (level13.getD 2689 dflt)) = true := by
  decide +kernel

theorem props13_chunk268 : ∀ i ∈ List.range' 2680 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2680 ∨ i = 2681 ∨ i = 2682 ∨ i = 2683 ∨ i = 2684 ∨ i = 2685 ∨ i = 2686 ∨ i = 2687 ∨ i = 2688 ∨ i = 2689 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2680, props13_2681, props13_2682, props13_2683, props13_2684, props13_2685, props13_2686, props13_2687, props13_2688, props13_2689]

end SymPlGH.Paper.Census
