module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2480 : (graphEndpointDecision (level13.getD 2480 dflt) && connCheck (level13.getD 2480 dflt) &&
    !graphPlanarDecision (level13.getD 2480 dflt)) = true := by
  decide +kernel

theorem props13_2481 : (graphEndpointDecision (level13.getD 2481 dflt) && connCheck (level13.getD 2481 dflt) &&
    !graphPlanarDecision (level13.getD 2481 dflt)) = true := by
  decide +kernel

theorem props13_2482 : (graphEndpointDecision (level13.getD 2482 dflt) && connCheck (level13.getD 2482 dflt) &&
    !graphPlanarDecision (level13.getD 2482 dflt)) = true := by
  decide +kernel

theorem props13_2483 : (graphEndpointDecision (level13.getD 2483 dflt) && connCheck (level13.getD 2483 dflt) &&
    !graphPlanarDecision (level13.getD 2483 dflt)) = true := by
  decide +kernel

theorem props13_2484 : (graphEndpointDecision (level13.getD 2484 dflt) && connCheck (level13.getD 2484 dflt) &&
    !graphPlanarDecision (level13.getD 2484 dflt)) = true := by
  decide +kernel

theorem props13_2485 : (graphEndpointDecision (level13.getD 2485 dflt) && connCheck (level13.getD 2485 dflt) &&
    !graphPlanarDecision (level13.getD 2485 dflt)) = true := by
  decide +kernel

theorem props13_2486 : (graphEndpointDecision (level13.getD 2486 dflt) && connCheck (level13.getD 2486 dflt) &&
    !graphPlanarDecision (level13.getD 2486 dflt)) = true := by
  decide +kernel

theorem props13_2487 : (graphEndpointDecision (level13.getD 2487 dflt) && connCheck (level13.getD 2487 dflt) &&
    !graphPlanarDecision (level13.getD 2487 dflt)) = true := by
  decide +kernel

theorem props13_2488 : (graphEndpointDecision (level13.getD 2488 dflt) && connCheck (level13.getD 2488 dflt) &&
    !graphPlanarDecision (level13.getD 2488 dflt)) = true := by
  decide +kernel

theorem props13_2489 : (graphEndpointDecision (level13.getD 2489 dflt) && connCheck (level13.getD 2489 dflt) &&
    !graphPlanarDecision (level13.getD 2489 dflt)) = true := by
  decide +kernel

theorem props13_chunk248 : ∀ i ∈ List.range' 2480 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2480 ∨ i = 2481 ∨ i = 2482 ∨ i = 2483 ∨ i = 2484 ∨ i = 2485 ∨ i = 2486 ∨ i = 2487 ∨ i = 2488 ∨ i = 2489 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2480, props13_2481, props13_2482, props13_2483, props13_2484, props13_2485, props13_2486, props13_2487, props13_2488, props13_2489]

end SymPlGH.Paper.Census
