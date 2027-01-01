module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2390 : (graphEndpointDecision (level13.getD 2390 dflt) && connCheck (level13.getD 2390 dflt) &&
    !graphPlanarDecision (level13.getD 2390 dflt)) = true := by
  decide +kernel

theorem props13_2391 : (graphEndpointDecision (level13.getD 2391 dflt) && connCheck (level13.getD 2391 dflt) &&
    !graphPlanarDecision (level13.getD 2391 dflt)) = true := by
  decide +kernel

theorem props13_2392 : (graphEndpointDecision (level13.getD 2392 dflt) && connCheck (level13.getD 2392 dflt) &&
    !graphPlanarDecision (level13.getD 2392 dflt)) = true := by
  decide +kernel

theorem props13_2393 : (graphEndpointDecision (level13.getD 2393 dflt) && connCheck (level13.getD 2393 dflt) &&
    !graphPlanarDecision (level13.getD 2393 dflt)) = true := by
  decide +kernel

theorem props13_2394 : (graphEndpointDecision (level13.getD 2394 dflt) && connCheck (level13.getD 2394 dflt) &&
    !graphPlanarDecision (level13.getD 2394 dflt)) = true := by
  decide +kernel

theorem props13_2395 : (graphEndpointDecision (level13.getD 2395 dflt) && connCheck (level13.getD 2395 dflt) &&
    !graphPlanarDecision (level13.getD 2395 dflt)) = true := by
  decide +kernel

theorem props13_2396 : (graphEndpointDecision (level13.getD 2396 dflt) && connCheck (level13.getD 2396 dflt) &&
    !graphPlanarDecision (level13.getD 2396 dflt)) = true := by
  decide +kernel

theorem props13_2397 : (graphEndpointDecision (level13.getD 2397 dflt) && connCheck (level13.getD 2397 dflt) &&
    !graphPlanarDecision (level13.getD 2397 dflt)) = true := by
  decide +kernel

theorem props13_2398 : (graphEndpointDecision (level13.getD 2398 dflt) && connCheck (level13.getD 2398 dflt) &&
    !graphPlanarDecision (level13.getD 2398 dflt)) = true := by
  decide +kernel

theorem props13_2399 : (graphEndpointDecision (level13.getD 2399 dflt) && connCheck (level13.getD 2399 dflt) &&
    !graphPlanarDecision (level13.getD 2399 dflt)) = true := by
  decide +kernel

theorem props13_chunk239 : ∀ i ∈ List.range' 2390 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2390 ∨ i = 2391 ∨ i = 2392 ∨ i = 2393 ∨ i = 2394 ∨ i = 2395 ∨ i = 2396 ∨ i = 2397 ∨ i = 2398 ∨ i = 2399 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2390, props13_2391, props13_2392, props13_2393, props13_2394, props13_2395, props13_2396, props13_2397, props13_2398, props13_2399]

end SymPlGH.Paper.Census
