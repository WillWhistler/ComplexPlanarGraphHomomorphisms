module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2510 : (graphEndpointDecision (level13.getD 2510 dflt) && connCheck (level13.getD 2510 dflt) &&
    !graphPlanarDecision (level13.getD 2510 dflt)) = true := by
  decide +kernel

theorem props13_2511 : (graphEndpointDecision (level13.getD 2511 dflt) && connCheck (level13.getD 2511 dflt) &&
    !graphPlanarDecision (level13.getD 2511 dflt)) = true := by
  decide +kernel

theorem props13_2512 : (graphEndpointDecision (level13.getD 2512 dflt) && connCheck (level13.getD 2512 dflt) &&
    !graphPlanarDecision (level13.getD 2512 dflt)) = true := by
  decide +kernel

theorem props13_2513 : (graphEndpointDecision (level13.getD 2513 dflt) && connCheck (level13.getD 2513 dflt) &&
    !graphPlanarDecision (level13.getD 2513 dflt)) = true := by
  decide +kernel

theorem props13_2514 : (graphEndpointDecision (level13.getD 2514 dflt) && connCheck (level13.getD 2514 dflt) &&
    !graphPlanarDecision (level13.getD 2514 dflt)) = true := by
  decide +kernel

theorem props13_2515 : (graphEndpointDecision (level13.getD 2515 dflt) && connCheck (level13.getD 2515 dflt) &&
    !graphPlanarDecision (level13.getD 2515 dflt)) = true := by
  decide +kernel

theorem props13_2516 : (graphEndpointDecision (level13.getD 2516 dflt) && connCheck (level13.getD 2516 dflt) &&
    !graphPlanarDecision (level13.getD 2516 dflt)) = true := by
  decide +kernel

theorem props13_2517 : (graphEndpointDecision (level13.getD 2517 dflt) && connCheck (level13.getD 2517 dflt) &&
    !graphPlanarDecision (level13.getD 2517 dflt)) = true := by
  decide +kernel

theorem props13_2518 : (graphEndpointDecision (level13.getD 2518 dflt) && connCheck (level13.getD 2518 dflt) &&
    !graphPlanarDecision (level13.getD 2518 dflt)) = true := by
  decide +kernel

theorem props13_2519 : (graphEndpointDecision (level13.getD 2519 dflt) && connCheck (level13.getD 2519 dflt) &&
    !graphPlanarDecision (level13.getD 2519 dflt)) = true := by
  decide +kernel

theorem props13_chunk251 : ∀ i ∈ List.range' 2510 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2510 ∨ i = 2511 ∨ i = 2512 ∨ i = 2513 ∨ i = 2514 ∨ i = 2515 ∨ i = 2516 ∨ i = 2517 ∨ i = 2518 ∨ i = 2519 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2510, props13_2511, props13_2512, props13_2513, props13_2514, props13_2515, props13_2516, props13_2517, props13_2518, props13_2519]

end SymPlGH.Paper.Census
