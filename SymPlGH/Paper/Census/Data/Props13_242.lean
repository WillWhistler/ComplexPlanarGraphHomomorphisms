module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2420 : (graphEndpointDecision (level13.getD 2420 dflt) && connCheck (level13.getD 2420 dflt) &&
    !graphPlanarDecision (level13.getD 2420 dflt)) = true := by
  decide +kernel

theorem props13_2421 : (graphEndpointDecision (level13.getD 2421 dflt) && connCheck (level13.getD 2421 dflt) &&
    !graphPlanarDecision (level13.getD 2421 dflt)) = true := by
  decide +kernel

theorem props13_2422 : (graphEndpointDecision (level13.getD 2422 dflt) && connCheck (level13.getD 2422 dflt) &&
    !graphPlanarDecision (level13.getD 2422 dflt)) = true := by
  decide +kernel

theorem props13_2423 : (graphEndpointDecision (level13.getD 2423 dflt) && connCheck (level13.getD 2423 dflt) &&
    !graphPlanarDecision (level13.getD 2423 dflt)) = true := by
  decide +kernel

theorem props13_2424 : (graphEndpointDecision (level13.getD 2424 dflt) && connCheck (level13.getD 2424 dflt) &&
    !graphPlanarDecision (level13.getD 2424 dflt)) = true := by
  decide +kernel

theorem props13_2425 : (graphEndpointDecision (level13.getD 2425 dflt) && connCheck (level13.getD 2425 dflt) &&
    !graphPlanarDecision (level13.getD 2425 dflt)) = true := by
  decide +kernel

theorem props13_2426 : (graphEndpointDecision (level13.getD 2426 dflt) && connCheck (level13.getD 2426 dflt) &&
    !graphPlanarDecision (level13.getD 2426 dflt)) = true := by
  decide +kernel

theorem props13_2427 : (graphEndpointDecision (level13.getD 2427 dflt) && connCheck (level13.getD 2427 dflt) &&
    !graphPlanarDecision (level13.getD 2427 dflt)) = true := by
  decide +kernel

theorem props13_2428 : (graphEndpointDecision (level13.getD 2428 dflt) && connCheck (level13.getD 2428 dflt) &&
    !graphPlanarDecision (level13.getD 2428 dflt)) = true := by
  decide +kernel

theorem props13_2429 : (graphEndpointDecision (level13.getD 2429 dflt) && connCheck (level13.getD 2429 dflt) &&
    !graphPlanarDecision (level13.getD 2429 dflt)) = true := by
  decide +kernel

theorem props13_chunk242 : ∀ i ∈ List.range' 2420 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2420 ∨ i = 2421 ∨ i = 2422 ∨ i = 2423 ∨ i = 2424 ∨ i = 2425 ∨ i = 2426 ∨ i = 2427 ∨ i = 2428 ∨ i = 2429 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2420, props13_2421, props13_2422, props13_2423, props13_2424, props13_2425, props13_2426, props13_2427, props13_2428, props13_2429]

end SymPlGH.Paper.Census
