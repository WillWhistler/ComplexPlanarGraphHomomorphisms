module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2310 : (graphEndpointDecision (level13.getD 2310 dflt) && connCheck (level13.getD 2310 dflt) &&
    !graphPlanarDecision (level13.getD 2310 dflt)) = true := by
  decide +kernel

theorem props13_2311 : (graphEndpointDecision (level13.getD 2311 dflt) && connCheck (level13.getD 2311 dflt) &&
    !graphPlanarDecision (level13.getD 2311 dflt)) = true := by
  decide +kernel

theorem props13_2312 : (graphEndpointDecision (level13.getD 2312 dflt) && connCheck (level13.getD 2312 dflt) &&
    !graphPlanarDecision (level13.getD 2312 dflt)) = true := by
  decide +kernel

theorem props13_2313 : (graphEndpointDecision (level13.getD 2313 dflt) && connCheck (level13.getD 2313 dflt) &&
    !graphPlanarDecision (level13.getD 2313 dflt)) = true := by
  decide +kernel

theorem props13_2314 : (graphEndpointDecision (level13.getD 2314 dflt) && connCheck (level13.getD 2314 dflt) &&
    !graphPlanarDecision (level13.getD 2314 dflt)) = true := by
  decide +kernel

theorem props13_2315 : (graphEndpointDecision (level13.getD 2315 dflt) && connCheck (level13.getD 2315 dflt) &&
    !graphPlanarDecision (level13.getD 2315 dflt)) = true := by
  decide +kernel

theorem props13_2316 : (graphEndpointDecision (level13.getD 2316 dflt) && connCheck (level13.getD 2316 dflt) &&
    !graphPlanarDecision (level13.getD 2316 dflt)) = true := by
  decide +kernel

theorem props13_2317 : (graphEndpointDecision (level13.getD 2317 dflt) && connCheck (level13.getD 2317 dflt) &&
    !graphPlanarDecision (level13.getD 2317 dflt)) = true := by
  decide +kernel

theorem props13_2318 : (graphEndpointDecision (level13.getD 2318 dflt) && connCheck (level13.getD 2318 dflt) &&
    !graphPlanarDecision (level13.getD 2318 dflt)) = true := by
  decide +kernel

theorem props13_2319 : (graphEndpointDecision (level13.getD 2319 dflt) && connCheck (level13.getD 2319 dflt) &&
    !graphPlanarDecision (level13.getD 2319 dflt)) = true := by
  decide +kernel

theorem props13_chunk231 : ∀ i ∈ List.range' 2310 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2310 ∨ i = 2311 ∨ i = 2312 ∨ i = 2313 ∨ i = 2314 ∨ i = 2315 ∨ i = 2316 ∨ i = 2317 ∨ i = 2318 ∨ i = 2319 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2310, props13_2311, props13_2312, props13_2313, props13_2314, props13_2315, props13_2316, props13_2317, props13_2318, props13_2319]

end SymPlGH.Paper.Census
