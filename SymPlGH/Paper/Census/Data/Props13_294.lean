module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2940 : (graphEndpointDecision (level13.getD 2940 dflt) && connCheck (level13.getD 2940 dflt) &&
    !graphPlanarDecision (level13.getD 2940 dflt)) = true := by
  decide +kernel

theorem props13_2941 : (graphEndpointDecision (level13.getD 2941 dflt) && connCheck (level13.getD 2941 dflt) &&
    !graphPlanarDecision (level13.getD 2941 dflt)) = true := by
  decide +kernel

theorem props13_2942 : (graphEndpointDecision (level13.getD 2942 dflt) && connCheck (level13.getD 2942 dflt) &&
    !graphPlanarDecision (level13.getD 2942 dflt)) = true := by
  decide +kernel

theorem props13_2943 : (graphEndpointDecision (level13.getD 2943 dflt) && connCheck (level13.getD 2943 dflt) &&
    !graphPlanarDecision (level13.getD 2943 dflt)) = true := by
  decide +kernel

theorem props13_2944 : (graphEndpointDecision (level13.getD 2944 dflt) && connCheck (level13.getD 2944 dflt) &&
    !graphPlanarDecision (level13.getD 2944 dflt)) = true := by
  decide +kernel

theorem props13_2945 : (graphEndpointDecision (level13.getD 2945 dflt) && connCheck (level13.getD 2945 dflt) &&
    !graphPlanarDecision (level13.getD 2945 dflt)) = true := by
  decide +kernel

theorem props13_2946 : (graphEndpointDecision (level13.getD 2946 dflt) && connCheck (level13.getD 2946 dflt) &&
    !graphPlanarDecision (level13.getD 2946 dflt)) = true := by
  decide +kernel

theorem props13_2947 : (graphEndpointDecision (level13.getD 2947 dflt) && connCheck (level13.getD 2947 dflt) &&
    !graphPlanarDecision (level13.getD 2947 dflt)) = true := by
  decide +kernel

theorem props13_2948 : (graphEndpointDecision (level13.getD 2948 dflt) && connCheck (level13.getD 2948 dflt) &&
    !graphPlanarDecision (level13.getD 2948 dflt)) = true := by
  decide +kernel

theorem props13_2949 : (graphEndpointDecision (level13.getD 2949 dflt) && connCheck (level13.getD 2949 dflt) &&
    !graphPlanarDecision (level13.getD 2949 dflt)) = true := by
  decide +kernel

theorem props13_chunk294 : ∀ i ∈ List.range' 2940 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2940 ∨ i = 2941 ∨ i = 2942 ∨ i = 2943 ∨ i = 2944 ∨ i = 2945 ∨ i = 2946 ∨ i = 2947 ∨ i = 2948 ∨ i = 2949 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2940, props13_2941, props13_2942, props13_2943, props13_2944, props13_2945, props13_2946, props13_2947, props13_2948, props13_2949]

end SymPlGH.Paper.Census
