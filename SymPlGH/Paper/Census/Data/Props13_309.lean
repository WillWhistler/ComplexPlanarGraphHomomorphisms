module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3090 : (graphEndpointDecision (level13.getD 3090 dflt) && connCheck (level13.getD 3090 dflt) &&
    !graphPlanarDecision (level13.getD 3090 dflt)) = true := by
  decide +kernel

theorem props13_3091 : (graphEndpointDecision (level13.getD 3091 dflt) && connCheck (level13.getD 3091 dflt) &&
    !graphPlanarDecision (level13.getD 3091 dflt)) = true := by
  decide +kernel

theorem props13_3092 : (graphEndpointDecision (level13.getD 3092 dflt) && connCheck (level13.getD 3092 dflt) &&
    !graphPlanarDecision (level13.getD 3092 dflt)) = true := by
  decide +kernel

theorem props13_3093 : (graphEndpointDecision (level13.getD 3093 dflt) && connCheck (level13.getD 3093 dflt) &&
    !graphPlanarDecision (level13.getD 3093 dflt)) = true := by
  decide +kernel

theorem props13_3094 : (graphEndpointDecision (level13.getD 3094 dflt) && connCheck (level13.getD 3094 dflt) &&
    !graphPlanarDecision (level13.getD 3094 dflt)) = true := by
  decide +kernel

theorem props13_3095 : (graphEndpointDecision (level13.getD 3095 dflt) && connCheck (level13.getD 3095 dflt) &&
    !graphPlanarDecision (level13.getD 3095 dflt)) = true := by
  decide +kernel

theorem props13_3096 : (graphEndpointDecision (level13.getD 3096 dflt) && connCheck (level13.getD 3096 dflt) &&
    !graphPlanarDecision (level13.getD 3096 dflt)) = true := by
  decide +kernel

theorem props13_3097 : (graphEndpointDecision (level13.getD 3097 dflt) && connCheck (level13.getD 3097 dflt) &&
    !graphPlanarDecision (level13.getD 3097 dflt)) = true := by
  decide +kernel

theorem props13_3098 : (graphEndpointDecision (level13.getD 3098 dflt) && connCheck (level13.getD 3098 dflt) &&
    !graphPlanarDecision (level13.getD 3098 dflt)) = true := by
  decide +kernel

theorem props13_3099 : (graphEndpointDecision (level13.getD 3099 dflt) && connCheck (level13.getD 3099 dflt) &&
    !graphPlanarDecision (level13.getD 3099 dflt)) = true := by
  decide +kernel

theorem props13_chunk309 : ∀ i ∈ List.range' 3090 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3090 ∨ i = 3091 ∨ i = 3092 ∨ i = 3093 ∨ i = 3094 ∨ i = 3095 ∨ i = 3096 ∨ i = 3097 ∨ i = 3098 ∨ i = 3099 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3090, props13_3091, props13_3092, props13_3093, props13_3094, props13_3095, props13_3096, props13_3097, props13_3098, props13_3099]

end SymPlGH.Paper.Census
