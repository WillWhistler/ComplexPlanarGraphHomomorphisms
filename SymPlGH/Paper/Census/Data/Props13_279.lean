module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2790 : (graphEndpointDecision (level13.getD 2790 dflt) && connCheck (level13.getD 2790 dflt) &&
    !graphPlanarDecision (level13.getD 2790 dflt)) = true := by
  decide +kernel

theorem props13_2791 : (graphEndpointDecision (level13.getD 2791 dflt) && connCheck (level13.getD 2791 dflt) &&
    !graphPlanarDecision (level13.getD 2791 dflt)) = true := by
  decide +kernel

theorem props13_2792 : (graphEndpointDecision (level13.getD 2792 dflt) && connCheck (level13.getD 2792 dflt) &&
    !graphPlanarDecision (level13.getD 2792 dflt)) = true := by
  decide +kernel

theorem props13_2793 : (graphEndpointDecision (level13.getD 2793 dflt) && connCheck (level13.getD 2793 dflt) &&
    !graphPlanarDecision (level13.getD 2793 dflt)) = true := by
  decide +kernel

theorem props13_2794 : (graphEndpointDecision (level13.getD 2794 dflt) && connCheck (level13.getD 2794 dflt) &&
    !graphPlanarDecision (level13.getD 2794 dflt)) = true := by
  decide +kernel

theorem props13_2795 : (graphEndpointDecision (level13.getD 2795 dflt) && connCheck (level13.getD 2795 dflt) &&
    !graphPlanarDecision (level13.getD 2795 dflt)) = true := by
  decide +kernel

theorem props13_2796 : (graphEndpointDecision (level13.getD 2796 dflt) && connCheck (level13.getD 2796 dflt) &&
    !graphPlanarDecision (level13.getD 2796 dflt)) = true := by
  decide +kernel

theorem props13_2797 : (graphEndpointDecision (level13.getD 2797 dflt) && connCheck (level13.getD 2797 dflt) &&
    !graphPlanarDecision (level13.getD 2797 dflt)) = true := by
  decide +kernel

theorem props13_2798 : (graphEndpointDecision (level13.getD 2798 dflt) && connCheck (level13.getD 2798 dflt) &&
    !graphPlanarDecision (level13.getD 2798 dflt)) = true := by
  decide +kernel

theorem props13_2799 : (graphEndpointDecision (level13.getD 2799 dflt) && connCheck (level13.getD 2799 dflt) &&
    !graphPlanarDecision (level13.getD 2799 dflt)) = true := by
  decide +kernel

theorem props13_chunk279 : ∀ i ∈ List.range' 2790 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2790 ∨ i = 2791 ∨ i = 2792 ∨ i = 2793 ∨ i = 2794 ∨ i = 2795 ∨ i = 2796 ∨ i = 2797 ∨ i = 2798 ∨ i = 2799 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2790, props13_2791, props13_2792, props13_2793, props13_2794, props13_2795, props13_2796, props13_2797, props13_2798, props13_2799]

end SymPlGH.Paper.Census
