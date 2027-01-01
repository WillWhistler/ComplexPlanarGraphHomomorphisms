module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2470 : (graphEndpointDecision (level13.getD 2470 dflt) && connCheck (level13.getD 2470 dflt) &&
    !graphPlanarDecision (level13.getD 2470 dflt)) = true := by
  decide +kernel

theorem props13_2471 : (graphEndpointDecision (level13.getD 2471 dflt) && connCheck (level13.getD 2471 dflt) &&
    !graphPlanarDecision (level13.getD 2471 dflt)) = true := by
  decide +kernel

theorem props13_2472 : (graphEndpointDecision (level13.getD 2472 dflt) && connCheck (level13.getD 2472 dflt) &&
    !graphPlanarDecision (level13.getD 2472 dflt)) = true := by
  decide +kernel

theorem props13_2473 : (graphEndpointDecision (level13.getD 2473 dflt) && connCheck (level13.getD 2473 dflt) &&
    !graphPlanarDecision (level13.getD 2473 dflt)) = true := by
  decide +kernel

theorem props13_2474 : (graphEndpointDecision (level13.getD 2474 dflt) && connCheck (level13.getD 2474 dflt) &&
    !graphPlanarDecision (level13.getD 2474 dflt)) = true := by
  decide +kernel

theorem props13_2475 : (graphEndpointDecision (level13.getD 2475 dflt) && connCheck (level13.getD 2475 dflt) &&
    !graphPlanarDecision (level13.getD 2475 dflt)) = true := by
  decide +kernel

theorem props13_2476 : (graphEndpointDecision (level13.getD 2476 dflt) && connCheck (level13.getD 2476 dflt) &&
    !graphPlanarDecision (level13.getD 2476 dflt)) = true := by
  decide +kernel

theorem props13_2477 : (graphEndpointDecision (level13.getD 2477 dflt) && connCheck (level13.getD 2477 dflt) &&
    !graphPlanarDecision (level13.getD 2477 dflt)) = true := by
  decide +kernel

theorem props13_2478 : (graphEndpointDecision (level13.getD 2478 dflt) && connCheck (level13.getD 2478 dflt) &&
    !graphPlanarDecision (level13.getD 2478 dflt)) = true := by
  decide +kernel

theorem props13_2479 : (graphEndpointDecision (level13.getD 2479 dflt) && connCheck (level13.getD 2479 dflt) &&
    !graphPlanarDecision (level13.getD 2479 dflt)) = true := by
  decide +kernel

theorem props13_chunk247 : ∀ i ∈ List.range' 2470 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2470 ∨ i = 2471 ∨ i = 2472 ∨ i = 2473 ∨ i = 2474 ∨ i = 2475 ∨ i = 2476 ∨ i = 2477 ∨ i = 2478 ∨ i = 2479 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2470, props13_2471, props13_2472, props13_2473, props13_2474, props13_2475, props13_2476, props13_2477, props13_2478, props13_2479]

end SymPlGH.Paper.Census
