module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2560 : (graphEndpointDecision (level13.getD 2560 dflt) && connCheck (level13.getD 2560 dflt) &&
    !graphPlanarDecision (level13.getD 2560 dflt)) = true := by
  decide +kernel

theorem props13_2561 : (graphEndpointDecision (level13.getD 2561 dflt) && connCheck (level13.getD 2561 dflt) &&
    !graphPlanarDecision (level13.getD 2561 dflt)) = true := by
  decide +kernel

theorem props13_2562 : (graphEndpointDecision (level13.getD 2562 dflt) && connCheck (level13.getD 2562 dflt) &&
    !graphPlanarDecision (level13.getD 2562 dflt)) = true := by
  decide +kernel

theorem props13_2563 : (graphEndpointDecision (level13.getD 2563 dflt) && connCheck (level13.getD 2563 dflt) &&
    !graphPlanarDecision (level13.getD 2563 dflt)) = true := by
  decide +kernel

theorem props13_2564 : (graphEndpointDecision (level13.getD 2564 dflt) && connCheck (level13.getD 2564 dflt) &&
    !graphPlanarDecision (level13.getD 2564 dflt)) = true := by
  decide +kernel

theorem props13_2565 : (graphEndpointDecision (level13.getD 2565 dflt) && connCheck (level13.getD 2565 dflt) &&
    !graphPlanarDecision (level13.getD 2565 dflt)) = true := by
  decide +kernel

theorem props13_2566 : (graphEndpointDecision (level13.getD 2566 dflt) && connCheck (level13.getD 2566 dflt) &&
    !graphPlanarDecision (level13.getD 2566 dflt)) = true := by
  decide +kernel

theorem props13_2567 : (graphEndpointDecision (level13.getD 2567 dflt) && connCheck (level13.getD 2567 dflt) &&
    !graphPlanarDecision (level13.getD 2567 dflt)) = true := by
  decide +kernel

theorem props13_2568 : (graphEndpointDecision (level13.getD 2568 dflt) && connCheck (level13.getD 2568 dflt) &&
    !graphPlanarDecision (level13.getD 2568 dflt)) = true := by
  decide +kernel

theorem props13_2569 : (graphEndpointDecision (level13.getD 2569 dflt) && connCheck (level13.getD 2569 dflt) &&
    !graphPlanarDecision (level13.getD 2569 dflt)) = true := by
  decide +kernel

theorem props13_chunk256 : ∀ i ∈ List.range' 2560 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2560 ∨ i = 2561 ∨ i = 2562 ∨ i = 2563 ∨ i = 2564 ∨ i = 2565 ∨ i = 2566 ∨ i = 2567 ∨ i = 2568 ∨ i = 2569 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2560, props13_2561, props13_2562, props13_2563, props13_2564, props13_2565, props13_2566, props13_2567, props13_2568, props13_2569]

end SymPlGH.Paper.Census
