module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2700 : (graphEndpointDecision (level13.getD 2700 dflt) && connCheck (level13.getD 2700 dflt) &&
    !graphPlanarDecision (level13.getD 2700 dflt)) = true := by
  decide +kernel

theorem props13_2701 : (graphEndpointDecision (level13.getD 2701 dflt) && connCheck (level13.getD 2701 dflt) &&
    !graphPlanarDecision (level13.getD 2701 dflt)) = true := by
  decide +kernel

theorem props13_2702 : (graphEndpointDecision (level13.getD 2702 dflt) && connCheck (level13.getD 2702 dflt) &&
    !graphPlanarDecision (level13.getD 2702 dflt)) = true := by
  decide +kernel

theorem props13_2703 : (graphEndpointDecision (level13.getD 2703 dflt) && connCheck (level13.getD 2703 dflt) &&
    !graphPlanarDecision (level13.getD 2703 dflt)) = true := by
  decide +kernel

theorem props13_2704 : (graphEndpointDecision (level13.getD 2704 dflt) && connCheck (level13.getD 2704 dflt) &&
    !graphPlanarDecision (level13.getD 2704 dflt)) = true := by
  decide +kernel

theorem props13_2705 : (graphEndpointDecision (level13.getD 2705 dflt) && connCheck (level13.getD 2705 dflt) &&
    !graphPlanarDecision (level13.getD 2705 dflt)) = true := by
  decide +kernel

theorem props13_2706 : (graphEndpointDecision (level13.getD 2706 dflt) && connCheck (level13.getD 2706 dflt) &&
    !graphPlanarDecision (level13.getD 2706 dflt)) = true := by
  decide +kernel

theorem props13_2707 : (graphEndpointDecision (level13.getD 2707 dflt) && connCheck (level13.getD 2707 dflt) &&
    !graphPlanarDecision (level13.getD 2707 dflt)) = true := by
  decide +kernel

theorem props13_2708 : (graphEndpointDecision (level13.getD 2708 dflt) && connCheck (level13.getD 2708 dflt) &&
    !graphPlanarDecision (level13.getD 2708 dflt)) = true := by
  decide +kernel

theorem props13_2709 : (graphEndpointDecision (level13.getD 2709 dflt) && connCheck (level13.getD 2709 dflt) &&
    !graphPlanarDecision (level13.getD 2709 dflt)) = true := by
  decide +kernel

theorem props13_chunk270 : ∀ i ∈ List.range' 2700 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2700 ∨ i = 2701 ∨ i = 2702 ∨ i = 2703 ∨ i = 2704 ∨ i = 2705 ∨ i = 2706 ∨ i = 2707 ∨ i = 2708 ∨ i = 2709 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2700, props13_2701, props13_2702, props13_2703, props13_2704, props13_2705, props13_2706, props13_2707, props13_2708, props13_2709]

end SymPlGH.Paper.Census
