module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2920 : (graphEndpointDecision (level13.getD 2920 dflt) && connCheck (level13.getD 2920 dflt) &&
    !graphPlanarDecision (level13.getD 2920 dflt)) = true := by
  decide +kernel

theorem props13_2921 : (graphEndpointDecision (level13.getD 2921 dflt) && connCheck (level13.getD 2921 dflt) &&
    !graphPlanarDecision (level13.getD 2921 dflt)) = true := by
  decide +kernel

theorem props13_2922 : (graphEndpointDecision (level13.getD 2922 dflt) && connCheck (level13.getD 2922 dflt) &&
    !graphPlanarDecision (level13.getD 2922 dflt)) = true := by
  decide +kernel

theorem props13_2923 : (graphEndpointDecision (level13.getD 2923 dflt) && connCheck (level13.getD 2923 dflt) &&
    !graphPlanarDecision (level13.getD 2923 dflt)) = true := by
  decide +kernel

theorem props13_2924 : (graphEndpointDecision (level13.getD 2924 dflt) && connCheck (level13.getD 2924 dflt) &&
    !graphPlanarDecision (level13.getD 2924 dflt)) = true := by
  decide +kernel

theorem props13_2925 : (graphEndpointDecision (level13.getD 2925 dflt) && connCheck (level13.getD 2925 dflt) &&
    !graphPlanarDecision (level13.getD 2925 dflt)) = true := by
  decide +kernel

theorem props13_2926 : (graphEndpointDecision (level13.getD 2926 dflt) && connCheck (level13.getD 2926 dflt) &&
    !graphPlanarDecision (level13.getD 2926 dflt)) = true := by
  decide +kernel

theorem props13_2927 : (graphEndpointDecision (level13.getD 2927 dflt) && connCheck (level13.getD 2927 dflt) &&
    !graphPlanarDecision (level13.getD 2927 dflt)) = true := by
  decide +kernel

theorem props13_2928 : (graphEndpointDecision (level13.getD 2928 dflt) && connCheck (level13.getD 2928 dflt) &&
    !graphPlanarDecision (level13.getD 2928 dflt)) = true := by
  decide +kernel

theorem props13_2929 : (graphEndpointDecision (level13.getD 2929 dflt) && connCheck (level13.getD 2929 dflt) &&
    !graphPlanarDecision (level13.getD 2929 dflt)) = true := by
  decide +kernel

theorem props13_chunk292 : ∀ i ∈ List.range' 2920 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2920 ∨ i = 2921 ∨ i = 2922 ∨ i = 2923 ∨ i = 2924 ∨ i = 2925 ∨ i = 2926 ∨ i = 2927 ∨ i = 2928 ∨ i = 2929 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2920, props13_2921, props13_2922, props13_2923, props13_2924, props13_2925, props13_2926, props13_2927, props13_2928, props13_2929]

end SymPlGH.Paper.Census
