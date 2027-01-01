module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2640 : (graphEndpointDecision (level13.getD 2640 dflt) && connCheck (level13.getD 2640 dflt) &&
    !graphPlanarDecision (level13.getD 2640 dflt)) = true := by
  decide +kernel

theorem props13_2641 : (graphEndpointDecision (level13.getD 2641 dflt) && connCheck (level13.getD 2641 dflt) &&
    !graphPlanarDecision (level13.getD 2641 dflt)) = true := by
  decide +kernel

theorem props13_2642 : (graphEndpointDecision (level13.getD 2642 dflt) && connCheck (level13.getD 2642 dflt) &&
    !graphPlanarDecision (level13.getD 2642 dflt)) = true := by
  decide +kernel

theorem props13_2643 : (graphEndpointDecision (level13.getD 2643 dflt) && connCheck (level13.getD 2643 dflt) &&
    !graphPlanarDecision (level13.getD 2643 dflt)) = true := by
  decide +kernel

theorem props13_2644 : (graphEndpointDecision (level13.getD 2644 dflt) && connCheck (level13.getD 2644 dflt) &&
    !graphPlanarDecision (level13.getD 2644 dflt)) = true := by
  decide +kernel

theorem props13_2645 : (graphEndpointDecision (level13.getD 2645 dflt) && connCheck (level13.getD 2645 dflt) &&
    !graphPlanarDecision (level13.getD 2645 dflt)) = true := by
  decide +kernel

theorem props13_2646 : (graphEndpointDecision (level13.getD 2646 dflt) && connCheck (level13.getD 2646 dflt) &&
    !graphPlanarDecision (level13.getD 2646 dflt)) = true := by
  decide +kernel

theorem props13_2647 : (graphEndpointDecision (level13.getD 2647 dflt) && connCheck (level13.getD 2647 dflt) &&
    !graphPlanarDecision (level13.getD 2647 dflt)) = true := by
  decide +kernel

theorem props13_2648 : (graphEndpointDecision (level13.getD 2648 dflt) && connCheck (level13.getD 2648 dflt) &&
    !graphPlanarDecision (level13.getD 2648 dflt)) = true := by
  decide +kernel

theorem props13_2649 : (graphEndpointDecision (level13.getD 2649 dflt) && connCheck (level13.getD 2649 dflt) &&
    !graphPlanarDecision (level13.getD 2649 dflt)) = true := by
  decide +kernel

theorem props13_chunk264 : ∀ i ∈ List.range' 2640 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2640 ∨ i = 2641 ∨ i = 2642 ∨ i = 2643 ∨ i = 2644 ∨ i = 2645 ∨ i = 2646 ∨ i = 2647 ∨ i = 2648 ∨ i = 2649 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2640, props13_2641, props13_2642, props13_2643, props13_2644, props13_2645, props13_2646, props13_2647, props13_2648, props13_2649]

end SymPlGH.Paper.Census
