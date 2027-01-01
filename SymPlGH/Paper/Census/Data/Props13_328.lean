module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3280 : (graphEndpointDecision (level13.getD 3280 dflt) && connCheck (level13.getD 3280 dflt) &&
    !graphPlanarDecision (level13.getD 3280 dflt)) = true := by
  decide +kernel

theorem props13_3281 : (graphEndpointDecision (level13.getD 3281 dflt) && connCheck (level13.getD 3281 dflt) &&
    !graphPlanarDecision (level13.getD 3281 dflt)) = true := by
  decide +kernel

theorem props13_3282 : (graphEndpointDecision (level13.getD 3282 dflt) && connCheck (level13.getD 3282 dflt) &&
    !graphPlanarDecision (level13.getD 3282 dflt)) = true := by
  decide +kernel

theorem props13_3283 : (graphEndpointDecision (level13.getD 3283 dflt) && connCheck (level13.getD 3283 dflt) &&
    !graphPlanarDecision (level13.getD 3283 dflt)) = true := by
  decide +kernel

theorem props13_3284 : (graphEndpointDecision (level13.getD 3284 dflt) && connCheck (level13.getD 3284 dflt) &&
    !graphPlanarDecision (level13.getD 3284 dflt)) = true := by
  decide +kernel

theorem props13_3285 : (graphEndpointDecision (level13.getD 3285 dflt) && connCheck (level13.getD 3285 dflt) &&
    !graphPlanarDecision (level13.getD 3285 dflt)) = true := by
  decide +kernel

theorem props13_3286 : (graphEndpointDecision (level13.getD 3286 dflt) && connCheck (level13.getD 3286 dflt) &&
    !graphPlanarDecision (level13.getD 3286 dflt)) = true := by
  decide +kernel

theorem props13_3287 : (graphEndpointDecision (level13.getD 3287 dflt) && connCheck (level13.getD 3287 dflt) &&
    !graphPlanarDecision (level13.getD 3287 dflt)) = true := by
  decide +kernel

theorem props13_3288 : (graphEndpointDecision (level13.getD 3288 dflt) && connCheck (level13.getD 3288 dflt) &&
    !graphPlanarDecision (level13.getD 3288 dflt)) = true := by
  decide +kernel

theorem props13_3289 : (graphEndpointDecision (level13.getD 3289 dflt) && connCheck (level13.getD 3289 dflt) &&
    !graphPlanarDecision (level13.getD 3289 dflt)) = true := by
  decide +kernel

theorem props13_chunk328 : ∀ i ∈ List.range' 3280 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3280 ∨ i = 3281 ∨ i = 3282 ∨ i = 3283 ∨ i = 3284 ∨ i = 3285 ∨ i = 3286 ∨ i = 3287 ∨ i = 3288 ∨ i = 3289 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3280, props13_3281, props13_3282, props13_3283, props13_3284, props13_3285, props13_3286, props13_3287, props13_3288, props13_3289]

end SymPlGH.Paper.Census
