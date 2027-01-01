module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2550 : (graphEndpointDecision (level13.getD 2550 dflt) && connCheck (level13.getD 2550 dflt) &&
    !graphPlanarDecision (level13.getD 2550 dflt)) = true := by
  decide +kernel

theorem props13_2551 : (graphEndpointDecision (level13.getD 2551 dflt) && connCheck (level13.getD 2551 dflt) &&
    !graphPlanarDecision (level13.getD 2551 dflt)) = true := by
  decide +kernel

theorem props13_2552 : (graphEndpointDecision (level13.getD 2552 dflt) && connCheck (level13.getD 2552 dflt) &&
    !graphPlanarDecision (level13.getD 2552 dflt)) = true := by
  decide +kernel

theorem props13_2553 : (graphEndpointDecision (level13.getD 2553 dflt) && connCheck (level13.getD 2553 dflt) &&
    !graphPlanarDecision (level13.getD 2553 dflt)) = true := by
  decide +kernel

theorem props13_2554 : (graphEndpointDecision (level13.getD 2554 dflt) && connCheck (level13.getD 2554 dflt) &&
    !graphPlanarDecision (level13.getD 2554 dflt)) = true := by
  decide +kernel

theorem props13_2555 : (graphEndpointDecision (level13.getD 2555 dflt) && connCheck (level13.getD 2555 dflt) &&
    !graphPlanarDecision (level13.getD 2555 dflt)) = true := by
  decide +kernel

theorem props13_2556 : (graphEndpointDecision (level13.getD 2556 dflt) && connCheck (level13.getD 2556 dflt) &&
    !graphPlanarDecision (level13.getD 2556 dflt)) = true := by
  decide +kernel

theorem props13_2557 : (graphEndpointDecision (level13.getD 2557 dflt) && connCheck (level13.getD 2557 dflt) &&
    !graphPlanarDecision (level13.getD 2557 dflt)) = true := by
  decide +kernel

theorem props13_2558 : (graphEndpointDecision (level13.getD 2558 dflt) && connCheck (level13.getD 2558 dflt) &&
    !graphPlanarDecision (level13.getD 2558 dflt)) = true := by
  decide +kernel

theorem props13_2559 : (graphEndpointDecision (level13.getD 2559 dflt) && connCheck (level13.getD 2559 dflt) &&
    !graphPlanarDecision (level13.getD 2559 dflt)) = true := by
  decide +kernel

theorem props13_chunk255 : ∀ i ∈ List.range' 2550 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2550 ∨ i = 2551 ∨ i = 2552 ∨ i = 2553 ∨ i = 2554 ∨ i = 2555 ∨ i = 2556 ∨ i = 2557 ∨ i = 2558 ∨ i = 2559 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2550, props13_2551, props13_2552, props13_2553, props13_2554, props13_2555, props13_2556, props13_2557, props13_2558, props13_2559]

end SymPlGH.Paper.Census
