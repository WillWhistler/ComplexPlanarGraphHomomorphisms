module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_640 : (graphEndpointDecision (level13.getD 640 dflt) && connCheck (level13.getD 640 dflt) &&
    !graphPlanarDecision (level13.getD 640 dflt)) = true := by
  decide +kernel

theorem props13_641 : (graphEndpointDecision (level13.getD 641 dflt) && connCheck (level13.getD 641 dflt) &&
    !graphPlanarDecision (level13.getD 641 dflt)) = true := by
  decide +kernel

theorem props13_642 : (graphEndpointDecision (level13.getD 642 dflt) && connCheck (level13.getD 642 dflt) &&
    !graphPlanarDecision (level13.getD 642 dflt)) = true := by
  decide +kernel

theorem props13_643 : (graphEndpointDecision (level13.getD 643 dflt) && connCheck (level13.getD 643 dflt) &&
    !graphPlanarDecision (level13.getD 643 dflt)) = true := by
  decide +kernel

theorem props13_644 : (graphEndpointDecision (level13.getD 644 dflt) && connCheck (level13.getD 644 dflt) &&
    !graphPlanarDecision (level13.getD 644 dflt)) = true := by
  decide +kernel

theorem props13_645 : (graphEndpointDecision (level13.getD 645 dflt) && connCheck (level13.getD 645 dflt) &&
    !graphPlanarDecision (level13.getD 645 dflt)) = true := by
  decide +kernel

theorem props13_646 : (graphEndpointDecision (level13.getD 646 dflt) && connCheck (level13.getD 646 dflt) &&
    !graphPlanarDecision (level13.getD 646 dflt)) = true := by
  decide +kernel

theorem props13_647 : (graphEndpointDecision (level13.getD 647 dflt) && connCheck (level13.getD 647 dflt) &&
    !graphPlanarDecision (level13.getD 647 dflt)) = true := by
  decide +kernel

theorem props13_648 : (graphEndpointDecision (level13.getD 648 dflt) && connCheck (level13.getD 648 dflt) &&
    !graphPlanarDecision (level13.getD 648 dflt)) = true := by
  decide +kernel

theorem props13_649 : (graphEndpointDecision (level13.getD 649 dflt) && connCheck (level13.getD 649 dflt) &&
    !graphPlanarDecision (level13.getD 649 dflt)) = true := by
  decide +kernel

theorem props13_chunk64 : ∀ i ∈ List.range' 640 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 640 ∨ i = 641 ∨ i = 642 ∨ i = 643 ∨ i = 644 ∨ i = 645 ∨ i = 646 ∨ i = 647 ∨ i = 648 ∨ i = 649 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_640, props13_641, props13_642, props13_643, props13_644, props13_645, props13_646, props13_647, props13_648, props13_649]

end SymPlGH.Paper.Census
