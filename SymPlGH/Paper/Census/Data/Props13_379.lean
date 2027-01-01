module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3790 : (graphEndpointDecision (level13.getD 3790 dflt) && connCheck (level13.getD 3790 dflt) &&
    !graphPlanarDecision (level13.getD 3790 dflt)) = true := by
  decide +kernel

theorem props13_3791 : (graphEndpointDecision (level13.getD 3791 dflt) && connCheck (level13.getD 3791 dflt) &&
    !graphPlanarDecision (level13.getD 3791 dflt)) = true := by
  decide +kernel

theorem props13_3792 : (graphEndpointDecision (level13.getD 3792 dflt) && connCheck (level13.getD 3792 dflt) &&
    !graphPlanarDecision (level13.getD 3792 dflt)) = true := by
  decide +kernel

theorem props13_3793 : (graphEndpointDecision (level13.getD 3793 dflt) && connCheck (level13.getD 3793 dflt) &&
    !graphPlanarDecision (level13.getD 3793 dflt)) = true := by
  decide +kernel

theorem props13_3794 : (graphEndpointDecision (level13.getD 3794 dflt) && connCheck (level13.getD 3794 dflt) &&
    !graphPlanarDecision (level13.getD 3794 dflt)) = true := by
  decide +kernel

theorem props13_3795 : (graphEndpointDecision (level13.getD 3795 dflt) && connCheck (level13.getD 3795 dflt) &&
    !graphPlanarDecision (level13.getD 3795 dflt)) = true := by
  decide +kernel

theorem props13_3796 : (graphEndpointDecision (level13.getD 3796 dflt) && connCheck (level13.getD 3796 dflt) &&
    !graphPlanarDecision (level13.getD 3796 dflt)) = true := by
  decide +kernel

theorem props13_3797 : (graphEndpointDecision (level13.getD 3797 dflt) && connCheck (level13.getD 3797 dflt) &&
    !graphPlanarDecision (level13.getD 3797 dflt)) = true := by
  decide +kernel

theorem props13_3798 : (graphEndpointDecision (level13.getD 3798 dflt) && connCheck (level13.getD 3798 dflt) &&
    !graphPlanarDecision (level13.getD 3798 dflt)) = true := by
  decide +kernel

theorem props13_3799 : (graphEndpointDecision (level13.getD 3799 dflt) && connCheck (level13.getD 3799 dflt) &&
    !graphPlanarDecision (level13.getD 3799 dflt)) = true := by
  decide +kernel

theorem props13_chunk379 : ∀ i ∈ List.range' 3790 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3790 ∨ i = 3791 ∨ i = 3792 ∨ i = 3793 ∨ i = 3794 ∨ i = 3795 ∨ i = 3796 ∨ i = 3797 ∨ i = 3798 ∨ i = 3799 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3790, props13_3791, props13_3792, props13_3793, props13_3794, props13_3795, props13_3796, props13_3797, props13_3798, props13_3799]

end SymPlGH.Paper.Census
