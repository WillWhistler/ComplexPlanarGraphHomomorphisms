module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3270 : (graphEndpointDecision (level13.getD 3270 dflt) && connCheck (level13.getD 3270 dflt) &&
    !graphPlanarDecision (level13.getD 3270 dflt)) = true := by
  decide +kernel

theorem props13_3271 : (graphEndpointDecision (level13.getD 3271 dflt) && connCheck (level13.getD 3271 dflt) &&
    !graphPlanarDecision (level13.getD 3271 dflt)) = true := by
  decide +kernel

theorem props13_3272 : (graphEndpointDecision (level13.getD 3272 dflt) && connCheck (level13.getD 3272 dflt) &&
    !graphPlanarDecision (level13.getD 3272 dflt)) = true := by
  decide +kernel

theorem props13_3273 : (graphEndpointDecision (level13.getD 3273 dflt) && connCheck (level13.getD 3273 dflt) &&
    !graphPlanarDecision (level13.getD 3273 dflt)) = true := by
  decide +kernel

theorem props13_3274 : (graphEndpointDecision (level13.getD 3274 dflt) && connCheck (level13.getD 3274 dflt) &&
    !graphPlanarDecision (level13.getD 3274 dflt)) = true := by
  decide +kernel

theorem props13_3275 : (graphEndpointDecision (level13.getD 3275 dflt) && connCheck (level13.getD 3275 dflt) &&
    !graphPlanarDecision (level13.getD 3275 dflt)) = true := by
  decide +kernel

theorem props13_3276 : (graphEndpointDecision (level13.getD 3276 dflt) && connCheck (level13.getD 3276 dflt) &&
    !graphPlanarDecision (level13.getD 3276 dflt)) = true := by
  decide +kernel

theorem props13_3277 : (graphEndpointDecision (level13.getD 3277 dflt) && connCheck (level13.getD 3277 dflt) &&
    !graphPlanarDecision (level13.getD 3277 dflt)) = true := by
  decide +kernel

theorem props13_3278 : (graphEndpointDecision (level13.getD 3278 dflt) && connCheck (level13.getD 3278 dflt) &&
    !graphPlanarDecision (level13.getD 3278 dflt)) = true := by
  decide +kernel

theorem props13_3279 : (graphEndpointDecision (level13.getD 3279 dflt) && connCheck (level13.getD 3279 dflt) &&
    !graphPlanarDecision (level13.getD 3279 dflt)) = true := by
  decide +kernel

theorem props13_chunk327 : ∀ i ∈ List.range' 3270 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3270 ∨ i = 3271 ∨ i = 3272 ∨ i = 3273 ∨ i = 3274 ∨ i = 3275 ∨ i = 3276 ∨ i = 3277 ∨ i = 3278 ∨ i = 3279 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3270, props13_3271, props13_3272, props13_3273, props13_3274, props13_3275, props13_3276, props13_3277, props13_3278, props13_3279]

end SymPlGH.Paper.Census
