module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2270 : (graphEndpointDecision (level13.getD 2270 dflt) && connCheck (level13.getD 2270 dflt) &&
    !graphPlanarDecision (level13.getD 2270 dflt)) = true := by
  decide +kernel

theorem props13_2271 : (graphEndpointDecision (level13.getD 2271 dflt) && connCheck (level13.getD 2271 dflt) &&
    !graphPlanarDecision (level13.getD 2271 dflt)) = true := by
  decide +kernel

theorem props13_2272 : (graphEndpointDecision (level13.getD 2272 dflt) && connCheck (level13.getD 2272 dflt) &&
    !graphPlanarDecision (level13.getD 2272 dflt)) = true := by
  decide +kernel

theorem props13_2273 : (graphEndpointDecision (level13.getD 2273 dflt) && connCheck (level13.getD 2273 dflt) &&
    !graphPlanarDecision (level13.getD 2273 dflt)) = true := by
  decide +kernel

theorem props13_2274 : (graphEndpointDecision (level13.getD 2274 dflt) && connCheck (level13.getD 2274 dflt) &&
    !graphPlanarDecision (level13.getD 2274 dflt)) = true := by
  decide +kernel

theorem props13_2275 : (graphEndpointDecision (level13.getD 2275 dflt) && connCheck (level13.getD 2275 dflt) &&
    !graphPlanarDecision (level13.getD 2275 dflt)) = true := by
  decide +kernel

theorem props13_2276 : (graphEndpointDecision (level13.getD 2276 dflt) && connCheck (level13.getD 2276 dflt) &&
    !graphPlanarDecision (level13.getD 2276 dflt)) = true := by
  decide +kernel

theorem props13_2277 : (graphEndpointDecision (level13.getD 2277 dflt) && connCheck (level13.getD 2277 dflt) &&
    !graphPlanarDecision (level13.getD 2277 dflt)) = true := by
  decide +kernel

theorem props13_2278 : (graphEndpointDecision (level13.getD 2278 dflt) && connCheck (level13.getD 2278 dflt) &&
    !graphPlanarDecision (level13.getD 2278 dflt)) = true := by
  decide +kernel

theorem props13_2279 : (graphEndpointDecision (level13.getD 2279 dflt) && connCheck (level13.getD 2279 dflt) &&
    !graphPlanarDecision (level13.getD 2279 dflt)) = true := by
  decide +kernel

theorem props13_chunk227 : ∀ i ∈ List.range' 2270 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2270 ∨ i = 2271 ∨ i = 2272 ∨ i = 2273 ∨ i = 2274 ∨ i = 2275 ∨ i = 2276 ∨ i = 2277 ∨ i = 2278 ∨ i = 2279 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2270, props13_2271, props13_2272, props13_2273, props13_2274, props13_2275, props13_2276, props13_2277, props13_2278, props13_2279]

end SymPlGH.Paper.Census
