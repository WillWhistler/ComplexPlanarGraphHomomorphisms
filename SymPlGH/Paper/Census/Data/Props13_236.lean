module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2360 : (graphEndpointDecision (level13.getD 2360 dflt) && connCheck (level13.getD 2360 dflt) &&
    !graphPlanarDecision (level13.getD 2360 dflt)) = true := by
  decide +kernel

theorem props13_2361 : (graphEndpointDecision (level13.getD 2361 dflt) && connCheck (level13.getD 2361 dflt) &&
    !graphPlanarDecision (level13.getD 2361 dflt)) = true := by
  decide +kernel

theorem props13_2362 : (graphEndpointDecision (level13.getD 2362 dflt) && connCheck (level13.getD 2362 dflt) &&
    !graphPlanarDecision (level13.getD 2362 dflt)) = true := by
  decide +kernel

theorem props13_2363 : (graphEndpointDecision (level13.getD 2363 dflt) && connCheck (level13.getD 2363 dflt) &&
    !graphPlanarDecision (level13.getD 2363 dflt)) = true := by
  decide +kernel

theorem props13_2364 : (graphEndpointDecision (level13.getD 2364 dflt) && connCheck (level13.getD 2364 dflt) &&
    !graphPlanarDecision (level13.getD 2364 dflt)) = true := by
  decide +kernel

theorem props13_2365 : (graphEndpointDecision (level13.getD 2365 dflt) && connCheck (level13.getD 2365 dflt) &&
    !graphPlanarDecision (level13.getD 2365 dflt)) = true := by
  decide +kernel

theorem props13_2366 : (graphEndpointDecision (level13.getD 2366 dflt) && connCheck (level13.getD 2366 dflt) &&
    !graphPlanarDecision (level13.getD 2366 dflt)) = true := by
  decide +kernel

theorem props13_2367 : (graphEndpointDecision (level13.getD 2367 dflt) && connCheck (level13.getD 2367 dflt) &&
    !graphPlanarDecision (level13.getD 2367 dflt)) = true := by
  decide +kernel

theorem props13_2368 : (graphEndpointDecision (level13.getD 2368 dflt) && connCheck (level13.getD 2368 dflt) &&
    !graphPlanarDecision (level13.getD 2368 dflt)) = true := by
  decide +kernel

theorem props13_2369 : (graphEndpointDecision (level13.getD 2369 dflt) && connCheck (level13.getD 2369 dflt) &&
    !graphPlanarDecision (level13.getD 2369 dflt)) = true := by
  decide +kernel

theorem props13_chunk236 : ∀ i ∈ List.range' 2360 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2360 ∨ i = 2361 ∨ i = 2362 ∨ i = 2363 ∨ i = 2364 ∨ i = 2365 ∨ i = 2366 ∨ i = 2367 ∨ i = 2368 ∨ i = 2369 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2360, props13_2361, props13_2362, props13_2363, props13_2364, props13_2365, props13_2366, props13_2367, props13_2368, props13_2369]

end SymPlGH.Paper.Census
