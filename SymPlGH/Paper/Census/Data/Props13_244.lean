module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2440 : (graphEndpointDecision (level13.getD 2440 dflt) && connCheck (level13.getD 2440 dflt) &&
    !graphPlanarDecision (level13.getD 2440 dflt)) = true := by
  decide +kernel

theorem props13_2441 : (graphEndpointDecision (level13.getD 2441 dflt) && connCheck (level13.getD 2441 dflt) &&
    !graphPlanarDecision (level13.getD 2441 dflt)) = true := by
  decide +kernel

theorem props13_2442 : (graphEndpointDecision (level13.getD 2442 dflt) && connCheck (level13.getD 2442 dflt) &&
    !graphPlanarDecision (level13.getD 2442 dflt)) = true := by
  decide +kernel

theorem props13_2443 : (graphEndpointDecision (level13.getD 2443 dflt) && connCheck (level13.getD 2443 dflt) &&
    !graphPlanarDecision (level13.getD 2443 dflt)) = true := by
  decide +kernel

theorem props13_2444 : (graphEndpointDecision (level13.getD 2444 dflt) && connCheck (level13.getD 2444 dflt) &&
    !graphPlanarDecision (level13.getD 2444 dflt)) = true := by
  decide +kernel

theorem props13_2445 : (graphEndpointDecision (level13.getD 2445 dflt) && connCheck (level13.getD 2445 dflt) &&
    !graphPlanarDecision (level13.getD 2445 dflt)) = true := by
  decide +kernel

theorem props13_2446 : (graphEndpointDecision (level13.getD 2446 dflt) && connCheck (level13.getD 2446 dflt) &&
    !graphPlanarDecision (level13.getD 2446 dflt)) = true := by
  decide +kernel

theorem props13_2447 : (graphEndpointDecision (level13.getD 2447 dflt) && connCheck (level13.getD 2447 dflt) &&
    !graphPlanarDecision (level13.getD 2447 dflt)) = true := by
  decide +kernel

theorem props13_2448 : (graphEndpointDecision (level13.getD 2448 dflt) && connCheck (level13.getD 2448 dflt) &&
    !graphPlanarDecision (level13.getD 2448 dflt)) = true := by
  decide +kernel

theorem props13_2449 : (graphEndpointDecision (level13.getD 2449 dflt) && connCheck (level13.getD 2449 dflt) &&
    !graphPlanarDecision (level13.getD 2449 dflt)) = true := by
  decide +kernel

theorem props13_chunk244 : ∀ i ∈ List.range' 2440 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2440 ∨ i = 2441 ∨ i = 2442 ∨ i = 2443 ∨ i = 2444 ∨ i = 2445 ∨ i = 2446 ∨ i = 2447 ∨ i = 2448 ∨ i = 2449 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2440, props13_2441, props13_2442, props13_2443, props13_2444, props13_2445, props13_2446, props13_2447, props13_2448, props13_2449]

end SymPlGH.Paper.Census
