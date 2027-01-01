module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3050 : (graphEndpointDecision (level13.getD 3050 dflt) && connCheck (level13.getD 3050 dflt) &&
    !graphPlanarDecision (level13.getD 3050 dflt)) = true := by
  decide +kernel

theorem props13_3051 : (graphEndpointDecision (level13.getD 3051 dflt) && connCheck (level13.getD 3051 dflt) &&
    !graphPlanarDecision (level13.getD 3051 dflt)) = true := by
  decide +kernel

theorem props13_3052 : (graphEndpointDecision (level13.getD 3052 dflt) && connCheck (level13.getD 3052 dflt) &&
    !graphPlanarDecision (level13.getD 3052 dflt)) = true := by
  decide +kernel

theorem props13_3053 : (graphEndpointDecision (level13.getD 3053 dflt) && connCheck (level13.getD 3053 dflt) &&
    !graphPlanarDecision (level13.getD 3053 dflt)) = true := by
  decide +kernel

theorem props13_3054 : (graphEndpointDecision (level13.getD 3054 dflt) && connCheck (level13.getD 3054 dflt) &&
    !graphPlanarDecision (level13.getD 3054 dflt)) = true := by
  decide +kernel

theorem props13_3055 : (graphEndpointDecision (level13.getD 3055 dflt) && connCheck (level13.getD 3055 dflt) &&
    !graphPlanarDecision (level13.getD 3055 dflt)) = true := by
  decide +kernel

theorem props13_3056 : (graphEndpointDecision (level13.getD 3056 dflt) && connCheck (level13.getD 3056 dflt) &&
    !graphPlanarDecision (level13.getD 3056 dflt)) = true := by
  decide +kernel

theorem props13_3057 : (graphEndpointDecision (level13.getD 3057 dflt) && connCheck (level13.getD 3057 dflt) &&
    !graphPlanarDecision (level13.getD 3057 dflt)) = true := by
  decide +kernel

theorem props13_3058 : (graphEndpointDecision (level13.getD 3058 dflt) && connCheck (level13.getD 3058 dflt) &&
    !graphPlanarDecision (level13.getD 3058 dflt)) = true := by
  decide +kernel

theorem props13_3059 : (graphEndpointDecision (level13.getD 3059 dflt) && connCheck (level13.getD 3059 dflt) &&
    !graphPlanarDecision (level13.getD 3059 dflt)) = true := by
  decide +kernel

theorem props13_chunk305 : ∀ i ∈ List.range' 3050 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3050 ∨ i = 3051 ∨ i = 3052 ∨ i = 3053 ∨ i = 3054 ∨ i = 3055 ∨ i = 3056 ∨ i = 3057 ∨ i = 3058 ∨ i = 3059 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3050, props13_3051, props13_3052, props13_3053, props13_3054, props13_3055, props13_3056, props13_3057, props13_3058, props13_3059]

end SymPlGH.Paper.Census
