module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2260 : (graphEndpointDecision (level13.getD 2260 dflt) && connCheck (level13.getD 2260 dflt) &&
    !graphPlanarDecision (level13.getD 2260 dflt)) = true := by
  decide +kernel

theorem props13_2261 : (graphEndpointDecision (level13.getD 2261 dflt) && connCheck (level13.getD 2261 dflt) &&
    !graphPlanarDecision (level13.getD 2261 dflt)) = true := by
  decide +kernel

theorem props13_2262 : (graphEndpointDecision (level13.getD 2262 dflt) && connCheck (level13.getD 2262 dflt) &&
    !graphPlanarDecision (level13.getD 2262 dflt)) = true := by
  decide +kernel

theorem props13_2263 : (graphEndpointDecision (level13.getD 2263 dflt) && connCheck (level13.getD 2263 dflt) &&
    !graphPlanarDecision (level13.getD 2263 dflt)) = true := by
  decide +kernel

theorem props13_2264 : (graphEndpointDecision (level13.getD 2264 dflt) && connCheck (level13.getD 2264 dflt) &&
    !graphPlanarDecision (level13.getD 2264 dflt)) = true := by
  decide +kernel

theorem props13_2265 : (graphEndpointDecision (level13.getD 2265 dflt) && connCheck (level13.getD 2265 dflt) &&
    !graphPlanarDecision (level13.getD 2265 dflt)) = true := by
  decide +kernel

theorem props13_2266 : (graphEndpointDecision (level13.getD 2266 dflt) && connCheck (level13.getD 2266 dflt) &&
    !graphPlanarDecision (level13.getD 2266 dflt)) = true := by
  decide +kernel

theorem props13_2267 : (graphEndpointDecision (level13.getD 2267 dflt) && connCheck (level13.getD 2267 dflt) &&
    !graphPlanarDecision (level13.getD 2267 dflt)) = true := by
  decide +kernel

theorem props13_2268 : (graphEndpointDecision (level13.getD 2268 dflt) && connCheck (level13.getD 2268 dflt) &&
    !graphPlanarDecision (level13.getD 2268 dflt)) = true := by
  decide +kernel

theorem props13_2269 : (graphEndpointDecision (level13.getD 2269 dflt) && connCheck (level13.getD 2269 dflt) &&
    !graphPlanarDecision (level13.getD 2269 dflt)) = true := by
  decide +kernel

theorem props13_chunk226 : ∀ i ∈ List.range' 2260 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2260 ∨ i = 2261 ∨ i = 2262 ∨ i = 2263 ∨ i = 2264 ∨ i = 2265 ∨ i = 2266 ∨ i = 2267 ∨ i = 2268 ∨ i = 2269 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2260, props13_2261, props13_2262, props13_2263, props13_2264, props13_2265, props13_2266, props13_2267, props13_2268, props13_2269]

end SymPlGH.Paper.Census
