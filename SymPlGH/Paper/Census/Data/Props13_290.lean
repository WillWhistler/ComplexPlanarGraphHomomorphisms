module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2900 : (graphEndpointDecision (level13.getD 2900 dflt) && connCheck (level13.getD 2900 dflt) &&
    !graphPlanarDecision (level13.getD 2900 dflt)) = true := by
  decide +kernel

theorem props13_2901 : (graphEndpointDecision (level13.getD 2901 dflt) && connCheck (level13.getD 2901 dflt) &&
    !graphPlanarDecision (level13.getD 2901 dflt)) = true := by
  decide +kernel

theorem props13_2902 : (graphEndpointDecision (level13.getD 2902 dflt) && connCheck (level13.getD 2902 dflt) &&
    !graphPlanarDecision (level13.getD 2902 dflt)) = true := by
  decide +kernel

theorem props13_2903 : (graphEndpointDecision (level13.getD 2903 dflt) && connCheck (level13.getD 2903 dflt) &&
    !graphPlanarDecision (level13.getD 2903 dflt)) = true := by
  decide +kernel

theorem props13_2904 : (graphEndpointDecision (level13.getD 2904 dflt) && connCheck (level13.getD 2904 dflt) &&
    !graphPlanarDecision (level13.getD 2904 dflt)) = true := by
  decide +kernel

theorem props13_2905 : (graphEndpointDecision (level13.getD 2905 dflt) && connCheck (level13.getD 2905 dflt) &&
    !graphPlanarDecision (level13.getD 2905 dflt)) = true := by
  decide +kernel

theorem props13_2906 : (graphEndpointDecision (level13.getD 2906 dflt) && connCheck (level13.getD 2906 dflt) &&
    !graphPlanarDecision (level13.getD 2906 dflt)) = true := by
  decide +kernel

theorem props13_2907 : (graphEndpointDecision (level13.getD 2907 dflt) && connCheck (level13.getD 2907 dflt) &&
    !graphPlanarDecision (level13.getD 2907 dflt)) = true := by
  decide +kernel

theorem props13_2908 : (graphEndpointDecision (level13.getD 2908 dflt) && connCheck (level13.getD 2908 dflt) &&
    !graphPlanarDecision (level13.getD 2908 dflt)) = true := by
  decide +kernel

theorem props13_2909 : (graphEndpointDecision (level13.getD 2909 dflt) && connCheck (level13.getD 2909 dflt) &&
    !graphPlanarDecision (level13.getD 2909 dflt)) = true := by
  decide +kernel

theorem props13_chunk290 : ∀ i ∈ List.range' 2900 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2900 ∨ i = 2901 ∨ i = 2902 ∨ i = 2903 ∨ i = 2904 ∨ i = 2905 ∨ i = 2906 ∨ i = 2907 ∨ i = 2908 ∨ i = 2909 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2900, props13_2901, props13_2902, props13_2903, props13_2904, props13_2905, props13_2906, props13_2907, props13_2908, props13_2909]

end SymPlGH.Paper.Census
