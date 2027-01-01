module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3080 : (graphEndpointDecision (level13.getD 3080 dflt) && connCheck (level13.getD 3080 dflt) &&
    !graphPlanarDecision (level13.getD 3080 dflt)) = true := by
  decide +kernel

theorem props13_3081 : (graphEndpointDecision (level13.getD 3081 dflt) && connCheck (level13.getD 3081 dflt) &&
    !graphPlanarDecision (level13.getD 3081 dflt)) = true := by
  decide +kernel

theorem props13_3082 : (graphEndpointDecision (level13.getD 3082 dflt) && connCheck (level13.getD 3082 dflt) &&
    !graphPlanarDecision (level13.getD 3082 dflt)) = true := by
  decide +kernel

theorem props13_3083 : (graphEndpointDecision (level13.getD 3083 dflt) && connCheck (level13.getD 3083 dflt) &&
    !graphPlanarDecision (level13.getD 3083 dflt)) = true := by
  decide +kernel

theorem props13_3084 : (graphEndpointDecision (level13.getD 3084 dflt) && connCheck (level13.getD 3084 dflt) &&
    !graphPlanarDecision (level13.getD 3084 dflt)) = true := by
  decide +kernel

theorem props13_3085 : (graphEndpointDecision (level13.getD 3085 dflt) && connCheck (level13.getD 3085 dflt) &&
    !graphPlanarDecision (level13.getD 3085 dflt)) = true := by
  decide +kernel

theorem props13_3086 : (graphEndpointDecision (level13.getD 3086 dflt) && connCheck (level13.getD 3086 dflt) &&
    !graphPlanarDecision (level13.getD 3086 dflt)) = true := by
  decide +kernel

theorem props13_3087 : (graphEndpointDecision (level13.getD 3087 dflt) && connCheck (level13.getD 3087 dflt) &&
    !graphPlanarDecision (level13.getD 3087 dflt)) = true := by
  decide +kernel

theorem props13_3088 : (graphEndpointDecision (level13.getD 3088 dflt) && connCheck (level13.getD 3088 dflt) &&
    !graphPlanarDecision (level13.getD 3088 dflt)) = true := by
  decide +kernel

theorem props13_3089 : (graphEndpointDecision (level13.getD 3089 dflt) && connCheck (level13.getD 3089 dflt) &&
    !graphPlanarDecision (level13.getD 3089 dflt)) = true := by
  decide +kernel

theorem props13_chunk308 : ∀ i ∈ List.range' 3080 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3080 ∨ i = 3081 ∨ i = 3082 ∨ i = 3083 ∨ i = 3084 ∨ i = 3085 ∨ i = 3086 ∨ i = 3087 ∨ i = 3088 ∨ i = 3089 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3080, props13_3081, props13_3082, props13_3083, props13_3084, props13_3085, props13_3086, props13_3087, props13_3088, props13_3089]

end SymPlGH.Paper.Census
