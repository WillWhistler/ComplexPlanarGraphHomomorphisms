module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3120 : (graphEndpointDecision (level13.getD 3120 dflt) && connCheck (level13.getD 3120 dflt) &&
    !graphPlanarDecision (level13.getD 3120 dflt)) = true := by
  decide +kernel

theorem props13_3121 : (graphEndpointDecision (level13.getD 3121 dflt) && connCheck (level13.getD 3121 dflt) &&
    !graphPlanarDecision (level13.getD 3121 dflt)) = true := by
  decide +kernel

theorem props13_3122 : (graphEndpointDecision (level13.getD 3122 dflt) && connCheck (level13.getD 3122 dflt) &&
    !graphPlanarDecision (level13.getD 3122 dflt)) = true := by
  decide +kernel

theorem props13_3123 : (graphEndpointDecision (level13.getD 3123 dflt) && connCheck (level13.getD 3123 dflt) &&
    !graphPlanarDecision (level13.getD 3123 dflt)) = true := by
  decide +kernel

theorem props13_3124 : (graphEndpointDecision (level13.getD 3124 dflt) && connCheck (level13.getD 3124 dflt) &&
    !graphPlanarDecision (level13.getD 3124 dflt)) = true := by
  decide +kernel

theorem props13_3125 : (graphEndpointDecision (level13.getD 3125 dflt) && connCheck (level13.getD 3125 dflt) &&
    !graphPlanarDecision (level13.getD 3125 dflt)) = true := by
  decide +kernel

theorem props13_3126 : (graphEndpointDecision (level13.getD 3126 dflt) && connCheck (level13.getD 3126 dflt) &&
    !graphPlanarDecision (level13.getD 3126 dflt)) = true := by
  decide +kernel

theorem props13_3127 : (graphEndpointDecision (level13.getD 3127 dflt) && connCheck (level13.getD 3127 dflt) &&
    !graphPlanarDecision (level13.getD 3127 dflt)) = true := by
  decide +kernel

theorem props13_3128 : (graphEndpointDecision (level13.getD 3128 dflt) && connCheck (level13.getD 3128 dflt) &&
    !graphPlanarDecision (level13.getD 3128 dflt)) = true := by
  decide +kernel

theorem props13_3129 : (graphEndpointDecision (level13.getD 3129 dflt) && connCheck (level13.getD 3129 dflt) &&
    !graphPlanarDecision (level13.getD 3129 dflt)) = true := by
  decide +kernel

theorem props13_chunk312 : ∀ i ∈ List.range' 3120 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3120 ∨ i = 3121 ∨ i = 3122 ∨ i = 3123 ∨ i = 3124 ∨ i = 3125 ∨ i = 3126 ∨ i = 3127 ∨ i = 3128 ∨ i = 3129 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3120, props13_3121, props13_3122, props13_3123, props13_3124, props13_3125, props13_3126, props13_3127, props13_3128, props13_3129]

end SymPlGH.Paper.Census
