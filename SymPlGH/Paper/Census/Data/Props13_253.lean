module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2530 : (graphEndpointDecision (level13.getD 2530 dflt) && connCheck (level13.getD 2530 dflt) &&
    !graphPlanarDecision (level13.getD 2530 dflt)) = true := by
  decide +kernel

theorem props13_2531 : (graphEndpointDecision (level13.getD 2531 dflt) && connCheck (level13.getD 2531 dflt) &&
    !graphPlanarDecision (level13.getD 2531 dflt)) = true := by
  decide +kernel

theorem props13_2532 : (graphEndpointDecision (level13.getD 2532 dflt) && connCheck (level13.getD 2532 dflt) &&
    !graphPlanarDecision (level13.getD 2532 dflt)) = true := by
  decide +kernel

theorem props13_2533 : (graphEndpointDecision (level13.getD 2533 dflt) && connCheck (level13.getD 2533 dflt) &&
    !graphPlanarDecision (level13.getD 2533 dflt)) = true := by
  decide +kernel

theorem props13_2534 : (graphEndpointDecision (level13.getD 2534 dflt) && connCheck (level13.getD 2534 dflt) &&
    !graphPlanarDecision (level13.getD 2534 dflt)) = true := by
  decide +kernel

theorem props13_2535 : (graphEndpointDecision (level13.getD 2535 dflt) && connCheck (level13.getD 2535 dflt) &&
    !graphPlanarDecision (level13.getD 2535 dflt)) = true := by
  decide +kernel

theorem props13_2536 : (graphEndpointDecision (level13.getD 2536 dflt) && connCheck (level13.getD 2536 dflt) &&
    !graphPlanarDecision (level13.getD 2536 dflt)) = true := by
  decide +kernel

theorem props13_2537 : (graphEndpointDecision (level13.getD 2537 dflt) && connCheck (level13.getD 2537 dflt) &&
    !graphPlanarDecision (level13.getD 2537 dflt)) = true := by
  decide +kernel

theorem props13_2538 : (graphEndpointDecision (level13.getD 2538 dflt) && connCheck (level13.getD 2538 dflt) &&
    !graphPlanarDecision (level13.getD 2538 dflt)) = true := by
  decide +kernel

theorem props13_2539 : (graphEndpointDecision (level13.getD 2539 dflt) && connCheck (level13.getD 2539 dflt) &&
    !graphPlanarDecision (level13.getD 2539 dflt)) = true := by
  decide +kernel

theorem props13_chunk253 : ∀ i ∈ List.range' 2530 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2530 ∨ i = 2531 ∨ i = 2532 ∨ i = 2533 ∨ i = 2534 ∨ i = 2535 ∨ i = 2536 ∨ i = 2537 ∨ i = 2538 ∨ i = 2539 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2530, props13_2531, props13_2532, props13_2533, props13_2534, props13_2535, props13_2536, props13_2537, props13_2538, props13_2539]

end SymPlGH.Paper.Census
