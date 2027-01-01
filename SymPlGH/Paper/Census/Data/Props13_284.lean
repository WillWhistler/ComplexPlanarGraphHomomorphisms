module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2840 : (graphEndpointDecision (level13.getD 2840 dflt) && connCheck (level13.getD 2840 dflt) &&
    !graphPlanarDecision (level13.getD 2840 dflt)) = true := by
  decide +kernel

theorem props13_2841 : (graphEndpointDecision (level13.getD 2841 dflt) && connCheck (level13.getD 2841 dflt) &&
    !graphPlanarDecision (level13.getD 2841 dflt)) = true := by
  decide +kernel

theorem props13_2842 : (graphEndpointDecision (level13.getD 2842 dflt) && connCheck (level13.getD 2842 dflt) &&
    !graphPlanarDecision (level13.getD 2842 dflt)) = true := by
  decide +kernel

theorem props13_2843 : (graphEndpointDecision (level13.getD 2843 dflt) && connCheck (level13.getD 2843 dflt) &&
    !graphPlanarDecision (level13.getD 2843 dflt)) = true := by
  decide +kernel

theorem props13_2844 : (graphEndpointDecision (level13.getD 2844 dflt) && connCheck (level13.getD 2844 dflt) &&
    !graphPlanarDecision (level13.getD 2844 dflt)) = true := by
  decide +kernel

theorem props13_2845 : (graphEndpointDecision (level13.getD 2845 dflt) && connCheck (level13.getD 2845 dflt) &&
    !graphPlanarDecision (level13.getD 2845 dflt)) = true := by
  decide +kernel

theorem props13_2846 : (graphEndpointDecision (level13.getD 2846 dflt) && connCheck (level13.getD 2846 dflt) &&
    !graphPlanarDecision (level13.getD 2846 dflt)) = true := by
  decide +kernel

theorem props13_2847 : (graphEndpointDecision (level13.getD 2847 dflt) && connCheck (level13.getD 2847 dflt) &&
    !graphPlanarDecision (level13.getD 2847 dflt)) = true := by
  decide +kernel

theorem props13_2848 : (graphEndpointDecision (level13.getD 2848 dflt) && connCheck (level13.getD 2848 dflt) &&
    !graphPlanarDecision (level13.getD 2848 dflt)) = true := by
  decide +kernel

theorem props13_2849 : (graphEndpointDecision (level13.getD 2849 dflt) && connCheck (level13.getD 2849 dflt) &&
    !graphPlanarDecision (level13.getD 2849 dflt)) = true := by
  decide +kernel

theorem props13_chunk284 : ∀ i ∈ List.range' 2840 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2840 ∨ i = 2841 ∨ i = 2842 ∨ i = 2843 ∨ i = 2844 ∨ i = 2845 ∨ i = 2846 ∨ i = 2847 ∨ i = 2848 ∨ i = 2849 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2840, props13_2841, props13_2842, props13_2843, props13_2844, props13_2845, props13_2846, props13_2847, props13_2848, props13_2849]

end SymPlGH.Paper.Census
